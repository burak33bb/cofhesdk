// SPDX-License-Identifier: BSD-3-Clause-Clear
/* solhint-disable one-contract-per-file */
pragma solidity >=0.8.25 <0.9.0;

import { MockACL, Permission } from './MockACL.sol';
// import {PlaintextsStorage} from "./PlaintextsStorage.sol";
import { Strings } from '@openzeppelin/contracts/utils/Strings.sol';
import { ECDSA } from '@openzeppelin/contracts/utils/cryptography/ECDSA.sol';
import { MockCoFHE } from './MockCoFHE.sol';
import { ITaskManager, FunctionId, Utils, EncryptedInput } from '@fhenixprotocol/cofhe-contracts/ICofhe.sol';

error DecryptionResultNotReady(uint256 ctHash);
// Input validation errors
error InvalidInputsAmount(string operation, uint256 got, uint256 expected);
error InvalidOperationInputs(string operation);
error TooManyInputs(string operation, uint256 got, uint256 maxAllowed);
error InvalidBytesLength(uint256 got, uint256 expected);
// Type and security validation errors
error InvalidTypeOrSecurityZone(string operation);
error InvalidInputType(uint8 actual, uint8 expected);
error InvalidInputForFunction(string functionName, uint8 inputType);
error InvalidSecurityZone(int32 zone, int32 min, int32 max);
error InvalidSignature();
error InvalidSigner(address signer, address expectedSigner);
error UnsupportedType(uint256 t);
error LengthMismatch();

// Access control errors
error InvalidAddress();
error OnlyOwnerAllowed(address caller);
error OnlyAggregatorAllowed(address caller);
error CofheIsUnavailable();
error NotOnAccessList(address caller);

// Operation-specific errors
error RandomFunctionNotSupported();
error DecryptFunctionNotSupported();
error NotImplemented();

library TMCommon {
  uint256 private constant HASH_MASK_FOR_METADATA = type(uint256).max - type(uint16).max; // 2 bytes reserved for metadata
  uint256 private constant SECURITY_ZONE_MASK = type(uint8).max; // 0xff -  1 bytes reserved for security zone
  uint256 private constant UINT_TYPE_MASK = (type(uint8).max >> 1); // 0x7f - 7 bits reserved for uint type in the one before last byte
  uint256 private constant TRIVIALLY_ENCRYPTED_MASK = type(uint8).max - UINT_TYPE_MASK; //0x80  1 bit reserved for isTriviallyEncrypted
  uint256 private constant SHIFTED_TYPE_MASK = UINT_TYPE_MASK << 8; // 0x7f007 bits reserved for uint type in the one before last byte
  uint256 internal constant SHIFT_ENC_TYPE = 224;
  uint256 internal constant SHIFT_CHAIN_ID = 192;
  uint256 internal constant OFFSET_ENC_TYPE = 0x20;
  uint256 internal constant OFFSET_CHAIN_ID = 0x24;
  uint256 internal constant OFFSET_CT_HASH = 0x2c;
  uint256 internal constant MESSAGE_LENGTH = 0x4c;

  function uint256ToBytes32(uint256 value) internal pure returns (bytes memory) {
    bytes memory result = new bytes(32);
    assembly {
      mstore(add(result, 32), value)
    }
    return result;
  }

  function combineInputs(
    uint256[] memory encryptedHashes,
    uint256[] memory extraInputs
  ) internal pure returns (uint256[] memory) {
    uint256[] memory inputs = new uint256[](encryptedHashes.length + extraInputs.length);
    uint8 i = 0;
    for (; i < encryptedHashes.length; i++) {
      inputs[i] = encryptedHashes[i];
    }
    for (; i < encryptedHashes.length + extraInputs.length; i++) {
      inputs[i] = extraInputs[i - encryptedHashes.length];
    }

    return inputs;
  }

  function getReturnType(FunctionId functionId, uint8 ctType) internal pure returns (uint8) {
    if (
      functionId == FunctionId.lte ||
      functionId == FunctionId.lt ||
      functionId == FunctionId.gte ||
      functionId == FunctionId.gt ||
      functionId == FunctionId.eq ||
      functionId == FunctionId.ne
    ) {
      return Utils.EBOOL_TFHE;
    }

    return ctType;
  }

  /// @notice Calculates the temporary hash for async operations
  /// @dev Must result the same temp hash as calculated by warp-drive/fhe-driver/CalcBinaryPlaceholderValueHash
  /// @param functionId - The function id
  /// @return The calculated temporary key
  function calcPlaceholderKey(
    uint8 ctType,
    int32 securityZone,
    uint256[] memory inputs,
    FunctionId functionId
  ) internal pure returns (uint256) {
    bytes memory combined;
    bool isTriviallyEncrypted = (functionId == FunctionId.trivialEncrypt);
    for (uint8 i = 0; i < inputs.length; i++) {
      combined = bytes.concat(combined, uint256ToBytes32(inputs[i]));
    }

    // Square is doing mul behind the scene
    if (functionId == FunctionId.square) {
      functionId = FunctionId.mul;
      combined = bytes.concat(combined, uint256ToBytes32(inputs[0]));
    }

    bytes1 functionIdByte = bytes1(uint8(functionId));
    combined = bytes.concat(combined, functionIdByte);

    // Calculate Keccak256 hash
    bytes32 hash = keccak256(combined);

    uint256 ctHash = appendMetadata(
      uint256(hash),
      securityZone,
      getReturnType(functionId, ctType),
      isTriviallyEncrypted
    );

    return ctHash;
  }

  function getByteForTrivialAndType(bool isTrivial, uint8 uintType) internal pure returns (uint256) {
    /// @dev first bit for isTriviallyEncrypted
    /// @dev last 7 bits for uintType

    return uint256(((isTrivial ? TRIVIALLY_ENCRYPTED_MASK : 0x00) | (uintType & UINT_TYPE_MASK)));
  }

  /**
   *      Results format is: keccak256(operands_list, op)[0:29] || is_trivial (1 bit) & ct_type (7 bit) || securityZone || ct_version
   */
  function appendMetadata(
    uint256 preCtHash,
    int32 securityZone,
    uint8 uintType,
    bool isTrivial
  ) internal pure returns (uint256 result) {
    result = preCtHash & HASH_MASK_FOR_METADATA;
    uint256 metadata = (getByteForTrivialAndType(isTrivial, uintType) << 8) | (uint256(uint8(int8(securityZone)))); /// @dev 8 bits for type, 8 bits for securityZone
    result = result | metadata;
  }

  function getSecurityZoneFromHash(uint256 hash) internal pure returns (int32) {
    return int32(int8(uint8(hash & SECURITY_ZONE_MASK)));
  }

  function getUintTypeFromHash(uint256 hash) internal pure returns (uint8) {
    return uint8((hash & SHIFTED_TYPE_MASK) >> 8);
  }

  function getSecAndTypeFromHash(uint256 hash) internal pure returns (uint256) {
    return uint256((SHIFTED_TYPE_MASK | SECURITY_ZONE_MASK) & hash);
  }

  function computeDecryptResultHash(
    uint256 ctHash,
    uint256 result,
    uint64 chainId
  ) internal pure returns (bytes32 messageHash) {
    uint8 encryptionType = getUintTypeFromHash(ctHash);

    assembly {
      let ptr := mload(0x40)
      mstore(ptr, result)
      mstore(add(ptr, OFFSET_ENC_TYPE), shl(SHIFT_ENC_TYPE, encryptionType))
      mstore(add(ptr, OFFSET_CHAIN_ID), shl(SHIFT_CHAIN_ID, chainId))
      mstore(add(ptr, OFFSET_CT_HASH), ctHash)
      messageHash := keccak256(ptr, MESSAGE_LENGTH)
      mstore(0x40, add(ptr, MESSAGE_LENGTH))
    }
  }
}

contract MockTaskManager is ITaskManager, MockCoFHE {
  address owner;
  bool private initialized;

  // NOTE: MOCK PLAINTEXTS STORAGE
  mapping(uint256 ctHash => uint256) private _decryptResult;
  mapping(uint256 ctHash => bool) private _decryptResultReady;
  mapping(uint256 ctHash => uint64) private _decryptResultReadyTimestamp;

  /// @custom:oz-upgrades-unsafe-allow constructor
  constructor() {}

  /**
   * @notice              Initializes the contract.
   * @param initialOwner  Initial owner address.
   */
  function initialize(address initialOwner) public {
    owner = initialOwner;
    initialized = true;
    // NOTE: MOCK — production seeds these with address(1); the mock uses address(0) so that
    // signature verification is skipped until a plugin calls setVerifierSigner/setDecryptResultSigner.
    verifierSigner = address(0);
    decryptResultSigner = address(0);
    isEnabled = true;
  }

  modifier onlyOwner() {
    if (msg.sender != owner) revert OnlyOwnerAllowed(msg.sender);
    _;
  }

  function setSecurityZones(int32 minSZ, int32 maxSZ) external onlyOwner {
    securityZoneMin = minSZ;
    securityZoneMax = maxSZ;
  }

  function isInitialized() public view returns (bool) {
    return initialized;
  }

  // Errors
  // Returned when the handle is not allowed in the ACL for the account.
  error ACLNotAllowed(uint256 handle, address account);

  // Events
  event TaskCreated(uint256 ctHash, string operation, uint256 input1, uint256 input2, uint256 input3);
  event ProtocolNotification(uint256 ctHash, string operation, string errorMessage);
  event DecryptionResult(uint256 ctHash, uint256 result, address indexed requestor);
  event InputVerified(uint256 indexed ctHash, bytes32 commitment);
  event DecryptResultSignerChanged(address indexed oldSigner, address indexed newSigner);
  event VerifierSignerChanged(address indexed oldSigner, address indexed newSigner);
  event AccessListEnabledSet(bool enabled);
  event AccessGranted(address indexed account);
  event AccessRevoked(address indexed account);

  struct Task {
    address creator;
    uint256 createdAt;
    bool isResultReady;
  }

  // Supported Security Zones
  int32 private securityZoneMax;
  int32 private securityZoneMin;

  // Random counter
  uint256 private randomCounter;

  /// @dev MOCK: retained alongside the production `aggregators` mapping so existing deploy
  ///      scripts and tests that call `setAggregator` / read `aggregator()` keep working.
  address public aggregator;

  mapping(address aggregator => bool isActiveAggregator) public aggregators;

  // Access-Control contract
  MockACL public acl;

  address public verifierSigner;

  uint8 private version;

  // Signer address for decrypt result verification (threshold network's signing key)
  address public decryptResultSigner;

  /// @dev Master kill-switch for coprocessor intake. Production sets this in `initialize`
  ///      (it lives behind a proxy); the mock is deployed directly, so it is also defaulted
  ///      here so a mock that was never initialized does not revert every operation.
  bool public isEnabled = true;

  // Optional, owner-controlled access list, off by default (no behavior change until enabled).
  bool public accessListEnabled;
  mapping(address account => bool isAllowed) public accessList;

  // Storage contract for plaintext results of decrypt operations
  // PlaintextsStorage public plaintextsStorage;

  modifier onlyAggregator() {
    if (!aggregators[msg.sender]) {
      revert OnlyAggregatorAllowed(msg.sender);
    }
    _;
  }

  modifier onlyIfEnabled() {
    if (!isEnabled) {
      revert CofheIsUnavailable();
    }
    _;
  }

  // Gates task intake to allowlisted callers when the access list is enabled.
  // Short-circuits when disabled, so the mapping is only read while the list is active.
  modifier onlyAccessListed() {
    if (accessListEnabled && !accessList[msg.sender]) {
      revert NotOnAccessList(msg.sender);
    }
    _;
  }

  function exists() public pure returns (bool) {
    return true;
  }

  function getVersion() public view returns (uint8) {
    return version;
  }

  function incVersion() public onlyOwner {
    version++;
  }

  function enable() external onlyOwner {
    isEnabled = true;
  }

  function disable() external onlyOwner {
    isEnabled = false;
  }

  function enableAccessList() external onlyOwner {
    accessListEnabled = true;
    emit AccessListEnabledSet(true);
  }

  function disableAccessList() external onlyOwner {
    accessListEnabled = false;
    emit AccessListEnabledSet(false);
  }

  function addToAccessList(address[] calldata accounts) external onlyOwner {
    for (uint256 i = 0; i < accounts.length; i++) {
      if (accounts[i] == address(0)) {
        revert InvalidAddress();
      }
      accessList[accounts[i]] = true;
      emit AccessGranted(accounts[i]);
    }
  }

  function removeFromAccessList(address[] calldata accounts) external onlyOwner {
    for (uint256 i = 0; i < accounts.length; i++) {
      if (accounts[i] == address(0)) {
        revert InvalidAddress();
      }
      accessList[accounts[i]] = false;
      emit AccessRevoked(accounts[i]);
    }
  }

  function sendEventCreated(uint256 ctHash, string memory operation, uint256[] memory inputs) private onlyIfEnabled {
    if (inputs.length == 1 || opIs(operation, FunctionId.cast)) {
      emit TaskCreated(ctHash, operation, inputs[0], 0, 0);

      // NOTE: MOCK
      MOCK_unaryOperation(ctHash, operation, inputs[0]);
    } else if (inputs.length == 2) {
      emit TaskCreated(ctHash, operation, inputs[0], inputs[1], 0);

      // NOTE: MOCK
      MOCK_twoInputOperation(ctHash, operation, inputs[0], inputs[1]);
    } else {
      emit TaskCreated(ctHash, operation, inputs[0], inputs[1], inputs[2]);

      // NOTE: MOCK
      MOCK_threeInputOperation(ctHash, operation, inputs[0], inputs[1], inputs[2]);
    }
  }

  function createDecryptTask(uint256 ctHash, address /*requestor*/) public {
    checkAllowed(ctHash);

    // NOTE: MOCK COMMENTED
    // (uint256 result, bool hasResult) = plaintextsStorage.getResult(ctHash);
    // if (hasResult) {
    //     emit DecryptionResult(ctHash, result, requestor);
    // } else {
    //     uint256[] memory inputs = new uint256[](1);
    //     inputs[0] = uint256(uint160(requestor));
    //     sendEventCreated(
    //         ctHash,
    //         Utils.functionIdToString(FunctionId.decrypt),
    //         inputs
    //     );
    // }

    // NOTE: MOCK
    _decryptResultReady[ctHash] = true;
    _decryptResult[ctHash] = _get(ctHash);

    uint64 asyncOffset = uint64((block.timestamp % 10) + 1);
    _decryptResultReadyTimestamp[ctHash] = uint64(block.timestamp) + asyncOffset;
  }

  function getDecryptResult(uint256 ctHash) public view returns (uint256) {
    (uint256 result, bool decrypted) = getDecryptResultSafe(ctHash);
    if (!decrypted) revert DecryptionResultNotReady(ctHash);
    return result;
  }

  function getDecryptResultSafe(uint256 ctHash) public view returns (uint256 result, bool decrypted) {
    if (!_decryptResultReady[ctHash]) return (0, false);

    // NOTE: MOCK
    if (block.timestamp < _decryptResultReadyTimestamp[ctHash]) return (0, false);

    return (_decryptResult[ctHash], true);
  }

  function checkAllowed(uint256 ctHash) internal view {
    if (!acl.isAllowed(ctHash, msg.sender)) revert ACLNotAllowed(ctHash, msg.sender);
  }

  function isUnaryOperation(FunctionId funcId) internal pure returns (bool) {
    return funcId == FunctionId.not || funcId == FunctionId.square || funcId == FunctionId.cast;
  }

  function isPlaintextOperation(FunctionId funcId) internal pure returns (bool) {
    return funcId == FunctionId.random || funcId == FunctionId.trivialEncrypt;
  }

  function getSecurityZone(
    FunctionId functionId,
    uint256[] memory encryptedInputs,
    uint256[] memory plaintextInputs
  ) internal pure returns (int32) {
    if (isPlaintextOperation(functionId)) {
      // If inputs are plaintext (currently trivialEncrypt and random) the security zone will be the last input
      return int32(int256(plaintextInputs[plaintextInputs.length - 1]));
    }

    // First param of a function that receives some encrypted values will always be encrypted
    // Refer to: combineInput for more details
    return TMCommon.getSecurityZoneFromHash(encryptedInputs[0]);
  }

  function isValidSecurityZone(int32 _securityZone) internal view returns (bool) {
    return _securityZone >= securityZoneMin && _securityZone <= securityZoneMax;
  }

  function isValidSecurityZone(uint256 _securityZone) internal view returns (bool) {
    if (_securityZone > uint256(int256(type(int32).max))) {
      return false;
    }

    return isValidSecurityZone(int32(int256(_securityZone)));
  }

  function isValidType(uint8 t) internal pure returns (bool) {
    return
      t == Utils.EUINT8_TFHE ||
      t == Utils.EUINT16_TFHE ||
      t == Utils.EUINT32_TFHE ||
      t == Utils.EUINT64_TFHE ||
      t == Utils.EUINT128_TFHE ||
      t == Utils.EADDRESS_TFHE ||
      t == Utils.EBOOL_TFHE;
  }

  function isValidTypeUint256(uint256 t) internal pure returns (bool) {
    if (t > type(uint8).max) {
      return false;
    }

    return isValidType(uint8(t));
  }

  function validateTrivialEncryptInputs(uint256[] memory extraInputs) internal view {
    if (extraInputs[1] > type(uint8).max) {
      revert UnsupportedType(extraInputs[1]);
    }

    if (!isValidSecurityZone(extraInputs[2])) {
      revert InvalidSecurityZone(int32(int256(extraInputs[2])), securityZoneMin, securityZoneMax);
    }

    uint256 valueToEncrypt = extraInputs[0];
    uint8 toType = uint8(extraInputs[1]);

    if (toType == Utils.EUINT8_TFHE) {
      if (valueToEncrypt > type(uint8).max) {
        revert InvalidInputForFunction('trivialEncrypt', toType);
      }
    } else if (toType == Utils.EUINT16_TFHE) {
      if (valueToEncrypt > type(uint16).max) {
        revert InvalidInputForFunction('trivialEncrypt', toType);
      }
    } else if (toType == Utils.EUINT32_TFHE) {
      if (valueToEncrypt > type(uint32).max) {
        revert InvalidInputForFunction('trivialEncrypt', toType);
      }
    } else if (toType == Utils.EUINT64_TFHE) {
      if (valueToEncrypt > type(uint64).max) {
        revert InvalidInputForFunction('trivialEncrypt', toType);
      }
    } else if (toType == Utils.EUINT128_TFHE) {
      if (valueToEncrypt > type(uint128).max) {
        revert InvalidInputForFunction('trivialEncrypt', toType);
      }
    } else if (toType == Utils.EADDRESS_TFHE) {
      if (valueToEncrypt > type(uint160).max) {
        revert InvalidInputForFunction('trivialEncrypt', toType);
      }
    } else if (toType == Utils.EBOOL_TFHE) {
      if (valueToEncrypt > 1) {
        revert InvalidInputForFunction('trivialEncrypt', toType);
      }
    } else {
      revert UnsupportedType(toType);
    }
  }

  function validateExtraInputs(uint256[] memory extraInputs, FunctionId funcId) internal view {
    // The amount of inputs shouldn't be validated here
    // We validate that the amount of all the inputs (encrypted and plaintext) is not greater than 3
    // And then we validate that the amount of encrypted inputs is correct
    // The above forces the amount of extra inputs to be correct

    if (funcId == FunctionId.trivialEncrypt) {
      validateTrivialEncryptInputs(extraInputs);
    } else if (funcId == FunctionId.cast) {
      if (!isValidTypeUint256(extraInputs[0])) {
        revert UnsupportedType(extraInputs[0]);
      }
    } else {
      revert InvalidOperationInputs(Utils.functionIdToString(funcId));
    }
  }

  function validateEncryptedHashes(uint256[] memory encryptedHashes) internal view {
    for (uint8 i = 0; i < encryptedHashes.length; i++) {
      checkAllowed(encryptedHashes[i]);
    }
  }

  // Verifies if a function is a function that supports all types (including select for ifTrue, ifFalse)
  function isAllTypesFunction(FunctionId funcId) internal pure returns (bool) {
    return
      funcId == FunctionId.select || funcId == FunctionId.eq || funcId == FunctionId.ne || funcId == FunctionId.cast;
  }

  // Verifies if a function is receives ONLY boolean or numeral inputs
  function isBooleanAndNumeralFunction(FunctionId funcId) internal pure returns (bool) {
    return funcId == FunctionId.xor || funcId == FunctionId.and || funcId == FunctionId.or || funcId == FunctionId.not;
  }

  function validateFunctionInputTypes(
    FunctionId funcId,
    string memory functionName,
    uint256[] memory inputs
  ) internal pure {
    if (isAllTypesFunction(funcId)) {
      return;
    }

    if (isBooleanAndNumeralFunction(funcId)) {
      for (uint8 i = 0; i < inputs.length; i++) {
        uint8 inputType = TMCommon.getUintTypeFromHash(inputs[i]);
        if ((inputType ^ Utils.EADDRESS_TFHE) == 0) {
          revert InvalidInputForFunction(functionName, Utils.EADDRESS_TFHE);
        }
      }
    } else {
      // In this case we expect a function that only work with numbers
      for (uint8 i = 0; i < inputs.length; i++) {
        uint8 inputType = TMCommon.getUintTypeFromHash(inputs[i]);
        if ((inputType ^ Utils.EADDRESS_TFHE) == 0 || (inputType ^ Utils.EBOOL_TFHE) == 0) {
          revert InvalidInputForFunction(functionName, inputType);
        }
      }
    }
  }

  function validateInputs(uint256[] memory encryptedHashes, FunctionId funcId) internal view {
    string memory functionName = Utils.functionIdToString(funcId);

    if (encryptedHashes.length == 0) {
      if (!isPlaintextOperation(funcId)) {
        revert InvalidOperationInputs(functionName);
      }
      return;
    }

    if (funcId == FunctionId.select) {
      validateSelectInputs(encryptedHashes);
    } else if (isUnaryOperation(funcId)) {
      if (encryptedHashes.length != 1) {
        revert InvalidInputsAmount(functionName, encryptedHashes.length, 1);
      }
    } else {
      if (encryptedHashes.length != 2) {
        revert InvalidInputsAmount(functionName, encryptedHashes.length, 2);
      }
      if ((TMCommon.getSecAndTypeFromHash(encryptedHashes[0] ^ encryptedHashes[1])) != 0) {
        revert InvalidTypeOrSecurityZone(functionName);
      }
    }

    int32 securityZone = TMCommon.getSecurityZoneFromHash(encryptedHashes[0]);
    if (!isValidSecurityZone(securityZone)) {
      revert InvalidSecurityZone(securityZone, securityZoneMin, securityZoneMax);
    }
    validateEncryptedHashes(encryptedHashes);
    validateFunctionInputTypes(funcId, functionName, encryptedHashes);
  }

  function validateSelectInputs(uint256[] memory encryptedHashes) internal pure {
    if (encryptedHashes.length != 3) {
      revert InvalidInputsAmount('select', encryptedHashes.length, 3);
    }
    if ((TMCommon.getSecAndTypeFromHash(encryptedHashes[1] ^ encryptedHashes[2])) != 0) {
      revert InvalidTypeOrSecurityZone('select');
    }

    uint8 uintType = TMCommon.getUintTypeFromHash(encryptedHashes[0]);
    if ((uintType ^ Utils.EBOOL_TFHE) != 0) {
      revert InvalidInputType(uintType, Utils.EBOOL_TFHE);
    }
  }

  function createTask(
    uint8 returnType,
    FunctionId funcId,
    uint256[] memory encryptedHashes,
    uint256[] memory extraInputs
  ) external onlyAccessListed returns (uint256) {
    if (funcId == FunctionId.random) {
      revert RandomFunctionNotSupported();
    }

    if (funcId == FunctionId.decrypt) {
      revert DecryptFunctionNotSupported();
    }

    if (!isValidType(returnType)) {
      revert UnsupportedType(returnType);
    }

    uint256 inputsLength = encryptedHashes.length + extraInputs.length;
    if (inputsLength > 3) {
      revert TooManyInputs(Utils.functionIdToString(funcId), inputsLength, 3);
    }

    validateInputs(encryptedHashes, funcId);
    if (extraInputs.length > 0) {
      validateExtraInputs(extraInputs, funcId);
    }

    uint256[] memory inputs = TMCommon.combineInputs(encryptedHashes, extraInputs);

    int32 securityZone = getSecurityZone(funcId, encryptedHashes, extraInputs);
    uint256 ctHash = TMCommon.calcPlaceholderKey(returnType, securityZone, inputs, funcId);

    acl.allowTransient(ctHash, msg.sender, address(this));
    sendEventCreated(ctHash, Utils.functionIdToString(funcId), inputs);

    return ctHash;
  }

  function handleDecryptResult(
    uint256 ctHash,
    uint256 result,
    address[] calldata requestors
  ) external onlyAggregator {
    // NOTE: MOCK — production delegates storage to PlaintextsStorage.
    _decryptResultReady[ctHash] = true;
    _decryptResult[ctHash] = result;
    _decryptResultReadyTimestamp[ctHash] = uint64(block.timestamp);

    for (uint8 i = 0; i < requestors.length; i++) {
      emit DecryptionResult(ctHash, result, requestors[i]);
    }
  }

  function handleError(uint256 ctHash, string memory operation, string memory errorMessage) external onlyAggregator {
    emit ProtocolNotification(ctHash, operation, errorMessage);
  }

  /// @notice Publish a signed decrypt result to the chain
  /// @dev Anyone with a valid signature from the decrypt network can call this
  function publishDecryptResult(uint256 ctHash, uint256 result, bytes calldata signature) external onlyIfEnabled {
    _verifyDecryptResult(ctHash, result, signature, true);
    _decryptResultReady[ctHash] = true;
    _decryptResult[ctHash] = result;

    _decryptResultReadyTimestamp[ctHash] = uint64(block.timestamp);
    emit DecryptionResult(ctHash, result, msg.sender);
  }

  function publishDecryptResultBatch(
    uint256[] calldata ctHashes,
    uint256[] calldata results,
    bytes[] calldata signatures
  ) external onlyIfEnabled {
    uint256 length = ctHashes.length;
    if (results.length != length || signatures.length != length) revert LengthMismatch();

    // Mock implementation: process each result individually
    // Note: publishDecryptResult is defined later in the contract
    for (uint256 i = 0; i < length; i++) {
      // Call via external interface to avoid forward reference issue
      this.publishDecryptResult(ctHashes[i], results[i], signatures[i]);
    }
  }

  function verifyDecryptResult(uint256 ctHash, uint256 result, bytes calldata signature) external view returns (bool) {
    return _verifyDecryptResult(ctHash, result, signature, true);
  }

  function verifyDecryptResultSafe(
    uint256 ctHash,
    uint256 result,
    bytes calldata signature
  ) external view returns (bool) {
    return _verifyDecryptResult(ctHash, result, signature, false);
  }

  function _verifyDecryptResult(
    uint256 ctHash,
    uint256 result,
    bytes calldata signature,
    bool shouldRevert
  ) private view returns (bool) {
    if (decryptResultSigner == address(0)) {
      return true;
    }

    bytes32 messageHash = TMCommon.computeDecryptResultHash(ctHash, result, uint64(block.chainid));
    (address recovered, ECDSA.RecoverError err, ) = ECDSA.tryRecover(messageHash, signature);

    if (err != ECDSA.RecoverError.NoError || recovered == address(0)) {
      if (shouldRevert) revert InvalidSignature();
      return false;
    }
    if (recovered != decryptResultSigner) {
      if (shouldRevert) revert InvalidSigner(recovered, decryptResultSigner);
      return false;
    }
    return true;
  }

  function verifyType(uint8 ctType, uint8 desiredType) internal pure {
    if (ctType != desiredType) {
      revert InvalidInputType(ctType, desiredType);
    }
  }

  function verifyInput(EncryptedInput memory input, address sender) external onlyAccessListed returns (uint256) {
    int32 securityZone = int32(uint32(input.securityZone));

    // When signer is set to 0 address we skip this logic to be able to support debug use cases.
    // In debug use cases we assume that the verifier is not necessarily running.
    if (verifierSigner != address(0)) {
      if (!isValidSecurityZone(securityZone)) {
        revert InvalidSecurityZone(securityZone, securityZoneMin, securityZoneMax);
      }

      address signer = extractSigner(input, sender);
      if (signer != verifierSigner) {
        revert InvalidSigner(signer, verifierSigner);
      }
    }

    uint256 appendedHash = TMCommon.appendMetadata(input.ctHash, securityZone, input.utype, false);

    emit InputVerified(appendedHash, bytes32(input.ctHash));

    acl.allowTransient(appendedHash, msg.sender, address(this));
    return appendedHash;
  }

  function allow(uint256 ctHash, address account) external {
    acl.allow(ctHash, account, msg.sender);

    // NOTE: MOCK
    MOCK_logAllow(account == msg.sender ? 'FHE.allowThis' : 'FHE.allow', ctHash, account);
  }

  function allowGlobal(uint256 ctHash) external {
    acl.allowGlobal(ctHash, msg.sender);

    // NOTE: MOCK
    MOCK_logAllow('FHE.allowGlobal', ctHash, msg.sender);
  }

  function allowTransient(uint256 ctHash, address account) external {
    acl.allowTransient(ctHash, account, msg.sender);

    // NOTE: MOCK
    MOCK_logAllow('FHE.allowTransient', ctHash, account);
  }

  function allowForDecryption(uint256 ctHash) external {
    uint256[] memory hashes = new uint256[](1);
    hashes[0] = ctHash;
    acl.allowForDecryption(hashes, msg.sender);

    // NOTE: MOCK
    MOCK_logAllow('FHE.allowForDecryption', ctHash, msg.sender);
  }

  function isAllowed(uint256 ctHash, address account) external view returns (bool) {
    return acl.isAllowed(ctHash, account);
  }

  function shareCtHash(uint256 ctHash, address receiver) external {
    acl.shareCtHash(ctHash, msg.sender, receiver);

    // NOTE: MOCK
    MOCK_logAllow('FHE.share', ctHash, receiver);
  }

  function receiveCtHash(uint256 ctHash, address expectedSharer) external {
    acl.receiveCtHash(ctHash, expectedSharer, msg.sender);

    // NOTE: MOCK
    MOCK_logAllow('FHE.receive', ctHash, expectedSharer);
  }

  function extractSigner(EncryptedInput memory input, address sender) private view returns (address) {
    bytes memory combined = abi.encodePacked(input.ctHash, input.utype, input.securityZone, sender, block.chainid);
    bytes32 expectedHash = keccak256(combined);

    address signer = ECDSA.recover(expectedHash, input.signature);

    if (signer == address(0)) {
      revert InvalidSignature();
    }

    return signer;
  }

  function setVerifierSigner(address signer) external onlyOwner {
    address oldSigner = verifierSigner;
    verifierSigner = signer;
    emit VerifierSignerChanged(oldSigner, signer);
  }

  /// @notice Set the authorized signer for decrypt results
  /// @param signer The new signer address (address(0) disables verification)
  function setDecryptResultSigner(address signer) external onlyOwner {
    address oldSigner = decryptResultSigner;
    decryptResultSigner = signer;
    emit DecryptResultSignerChanged(oldSigner, signer);
  }

  function setSecurityZoneMax(int32 securityZone) external onlyOwner {
    if (securityZone < securityZoneMin) {
      revert InvalidSecurityZone(securityZone, securityZoneMin, securityZoneMax);
    }
    securityZoneMax = securityZone;
  }

  function setSecurityZoneMin(int32 securityZone) external onlyOwner {
    if (securityZone > securityZoneMax) {
      revert InvalidSecurityZone(securityZone, securityZoneMin, securityZoneMax);
    }
    securityZoneMin = securityZone;
  }

  function setACLContract(address _aclAddress) external onlyOwner {
    if (_aclAddress == address(0)) {
      revert InvalidAddress();
    }
    acl = MockACL(_aclAddress);
  }

  // function setPlaintextsStorage(
  //     address _plaintextsStorageAddress
  // ) external onlyOwner {
  //     if (_plaintextsStorageAddress == address(0)) {
  //         revert InvalidAddress();
  //     }
  //     plaintextsStorage = PlaintextsStorage(_plaintextsStorageAddress);
  // }

  function addAggregator(address _aggregatorAddress) external onlyOwner {
    if (_aggregatorAddress == address(0)) {
      revert InvalidAddress();
    }

    aggregators[_aggregatorAddress] = true;
  }

  function removeAggregator(address _aggregatorAddress) external onlyOwner {
    if (_aggregatorAddress == address(0)) {
      revert InvalidAddress();
    }
    aggregators[_aggregatorAddress] = false;
  }

  /// @dev MOCK: single-aggregator convenience retained for existing deploy scripts. Keeps the
  ///      production `aggregators` mapping in sync so `onlyAggregator` behaves identically.
  function setAggregator(address _aggregatorAddress) external onlyOwner {
    if (_aggregatorAddress == address(0)) {
      revert InvalidAddress();
    }
    if (aggregator != address(0)) {
      aggregators[aggregator] = false;
    }
    aggregator = _aggregatorAddress;
    aggregators[_aggregatorAddress] = true;
  }

  function isAllowedWithPermission(Permission memory permission, uint256 handle) public view returns (bool) {
    return acl.isAllowedWithPermission(permission, handle);
  }

  function createRandomTask(
    uint8 returnType,
    uint256 seed,
    int32 securityZone
  ) external onlyIfEnabled onlyAccessListed returns (uint256) {
    if (!isValidType(returnType)) {
      revert UnsupportedType(returnType);
    }

    if (!isValidSecurityZone(securityZone)) {
      revert InvalidSecurityZone(securityZone, securityZoneMin, securityZoneMax);
    }

    if (seed == 0) {
      seed = _generateSeed(securityZone);
    }

    /// @dev msg.sender is part of the preimage so the same seed from different
    /// callers yields different handles.
    uint256[] memory inputs = new uint256[](2);
    inputs[0] = seed;
    inputs[1] = uint256(uint160(msg.sender));

    uint256 ctHash = TMCommon.calcPlaceholderKey(returnType, securityZone, inputs, FunctionId.random);
    acl.allowTransient(ctHash, msg.sender, address(this));
    emit TaskCreated(ctHash, Utils.functionIdToString(FunctionId.random), seed, uint256(uint32(securityZone)), inputs[1]);

    // NOTE: MOCK — the real coprocessor generates the ciphertext offchain. Derive a
    // deterministic plaintext from the same preimage so downstream mock ops resolve.
    // _set masks the value to the handle's type width.
    _set(ctHash, uint256(keccak256(abi.encodePacked(seed, msg.sender, ctHash))));

    return ctHash;
  }

  function _generateSeed(int32 securityZone) internal returns (uint256 seed) {
    seed = uint256(
      keccak256(abi.encodePacked(blockhash(block.number - 1), block.timestamp, randomCounter, block.chainid, securityZone))
    );
    unchecked {
      // Unchecked increment; overflow is non-concerning and saves gas
      randomCounter++;
    }
  }

  function isPubliclyAllowed(uint256 ctHash) external view returns (bool) {
    return acl.globalAllowed(ctHash);
  }

  function verifyDecryptResultBatch(
    uint256[] calldata ctHashes,
    uint256[] calldata results,
    bytes[] calldata signatures
  ) external view returns (bool) {
    uint256 length = ctHashes.length;
    if (results.length != length || signatures.length != length) revert LengthMismatch();

    for (uint256 i = 0; i < length; i++) {
      _verifyDecryptResult(ctHashes[i], results[i], signatures[i], true);
    }
    return true;
  }

  function verifyDecryptResultBatchSafe(
    uint256[] calldata ctHashes,
    uint256[] calldata results,
    bytes[] calldata signatures
  ) external view returns (bool[] memory) {
    uint256 length = ctHashes.length;
    if (results.length != length || signatures.length != length) revert LengthMismatch();

    bool[] memory validResults = new bool[](length);
    for (uint256 i = 0; i < length; i++) {
      validResults[i] = _verifyDecryptResult(ctHashes[i], results[i], signatures[i], false);
    }
    return validResults;
  }
}
