// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

interface Vm {
    function etch(address target, bytes calldata code) external;
    function prank(address sender) external;
    function store(address target, bytes32 slot, bytes32 value) external;
}

/// Stands in for the task board at its mainnet address: records the last setPaused value.
contract BoardStub {
    bool public paused;

    function setPaused(bool paused_) external {
        paused = paused_;
    }
}

/// The deployed GuardianGate runtime (BrainChain mainnet, 0x3e5e…550C) against the mutant the Lean
/// control uses (byte 0x239 changed from ISZERO to NOT): the deployed bytes refuse an unpause by
/// anyone but the Safe; the mutant lets a stranger unpause.
contract GateControlsTest {
    Vm constant vm = Vm(0x7109709ECfa91a80626fF3989D68f67F5b1DD12D);
    address constant BOARD = 0xf72857aABB25Fe1393b57d2356A090A7000ED13e;
    address constant SAFE = 0xdFeFbdBF680568e8DC44abbbd657c0701964cC8c;
    address constant GATE = address(0x6a7e);
    address constant WATCHER = address(0xbeef);
    address constant STRANGER = address(0xcafe);

    bytes constant DEPLOYED = hex"608060405234801561000f575f80fd5b506004361061007a575f3560e01c80637cd3229a116100585780637cd3229a146100e9578063b918068214610110578063c34c08e514610123578063d6b748651461014a575f80fd5b8063186f03541461007e57806324f48bc5146100c15780635b95e0a6146100d6575b5f80fd5b6100a57f000000000000000000000000dfefbdbf680568e8dc44abbbd657c0701964cc8c81565b6040516001600160a01b03909116815260200160405180910390f35b6100d46100cf366004610435565b61015c565b005b6100d46100e43660046104a7565b6101ec565b6100a57f000000000000000000000000f72857aabb25fe1393b57d2356a090a7000ed13e81565b6100d461011e3660046104fc565b610316565b6100a57f0000000000000000000000000edd6c7dc362bc8ee4601a09d72eb7c651fcd88f81565b5f546100a5906001600160a01b031681565b336001600160a01b037f000000000000000000000000dfefbdbf680568e8dc44abbbd657c0701964cc8c16146101a557604051634ee2123760e11b815260040160405180910390fd5b5f80546001600160a01b0319166001600160a01b038316908117825560405190917f5dc1eddba5752096c0f81105282c5a26e250265edbce89cd9d79180d81035b1f91a250565b336001600160a01b037f000000000000000000000000dfefbdbf680568e8dc44abbbd657c0701964cc8c1614801590610238575082801561023657505f546001600160a01b031633145b155b1561025657604051631eb49d6d60e11b815260040160405180910390fd5b6040516305b0e2cf60e21b815283151560048201527f000000000000000000000000f72857aabb25fe1393b57d2356a090a7000ed13e6001600160a01b0316906316c38b3c906024015f604051808303815f87803b1580156102b6575f80fd5b505af11580156102c8573d5f803e3d5ffd5b50505050336001600160a01b03167f76aa8ce57a9850e1231f0a13f359d4c46b673e823936c4e8e07dbc42f8d4e17484848460405161030993929190610553565b60405180910390a2505050565b336001600160a01b037f000000000000000000000000dfefbdbf680568e8dc44abbbd657c0701964cc8c161480159061035957505f546001600160a01b03163314155b1561037757604051631eb49d6d60e11b815260040160405180910390fd5b604051631d28dec760e01b8152600481018490527f0000000000000000000000000edd6c7dc362bc8ee4601a09d72eb7c651fcd88f6001600160a01b031690631d28dec7906024015f604051808303815f87803b1580156103d6575f80fd5b505af11580156103e8573d5f803e3d5ffd5b50505050336001600160a01b0316837f550336c0d1c7209aa0e3b0542c8def57921ff3cb1af620b2e35be064619434ea8484604051610428929190610577565b60405180910390a3505050565b5f60208284031215610445575f80fd5b81356001600160a01b038116811461045b575f80fd5b9392505050565b5f8083601f840112610472575f80fd5b50813567ffffffffffffffff811115610489575f80fd5b6020830191508360208285010111156104a0575f80fd5b9250929050565b5f805f604084860312156104b9575f80fd5b833580151581146104c8575f80fd5b9250602084013567ffffffffffffffff8111156104e3575f80fd5b6104ef86828701610462565b9497909650939450505050565b5f805f6040848603121561050e575f80fd5b83359250602084013567ffffffffffffffff8111156104e3575f80fd5b81835281816020850137505f828201602090810191909152601f909101601f19169091010190565b8315158152604060208201525f61056e60408301848661052b565b95945050505050565b602081525f61058a60208301848661052b565b94935050505056fea2646970667358221220464aa09c4cc66b55d329a3b382c250e5ac3411205f696f909a93f9164d025eb764736f6c63430008180033";

    function _gate(bytes memory code) internal {
        vm.etch(BOARD, type(BoardStub).runtimeCode);
        vm.store(BOARD, bytes32(0), bytes32(uint256(1)));
        vm.etch(GATE, code);
        vm.store(GATE, bytes32(0), bytes32(uint256(uint160(WATCHER))));
    }

    function _mutant() internal pure returns (bytes memory code) {
        code = DEPLOYED;
        require(code[0x238] == 0x5b && code[0x239] == 0x15, "unexpected bytes");
        code[0x239] = 0x19;
    }

    function _unpause(address caller) internal returns (bool ok) {
        vm.prank(caller);
        (ok,) = GATE.call(abi.encodeWithSignature("setPaused(bool,string)", false, "control"));
    }

    function test_deployed_refusesStrangerUnpause() public {
        _gate(DEPLOYED);
        require(!_unpause(STRANGER), "a stranger unpaused the deployed gate");
        require(BoardStub(BOARD).paused(), "board unpaused");
    }

    function test_deployed_refusesWatcherUnpause() public {
        _gate(DEPLOYED);
        require(!_unpause(WATCHER), "the watcher unpaused the deployed gate");
    }

    function test_deployed_safeUnpauses() public {
        _gate(DEPLOYED);
        require(_unpause(SAFE), "the Safe could not unpause");
        require(!BoardStub(BOARD).paused(), "board still paused");
    }

    function test_mutant_strangerUnpauses() public {
        _gate(_mutant());
        require(_unpause(STRANGER), "the mutant refused a stranger");
        require(!BoardStub(BOARD).paused(), "board still paused");
    }
}
