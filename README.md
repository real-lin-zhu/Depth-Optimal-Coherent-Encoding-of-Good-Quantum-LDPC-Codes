# Exact encoding for good quantum LDPC codes

This Lean 4 project formalizes **Exact encoding on the code block**, the main
theorem of *Logarithmic-depth coherent encoding and thermal-state preparation of
good quantum LDPC codes*.

For every fixed target rate `0 < R < 1`, the theorem constructs an unbounded
family of binary CSS codes with `k ≥ Rn`, distance proportional to `n`, and
bounded check weight and combined qubit degree. The exact, measurement-free
encoder uses only the `n` code qubits, with `k` arbitrary inputs and `n − k`
qubits initialized to `|0⟩`. It uses `O(n log n)` Hadamard and CNOT gates in
`O(log n)` depth with unrestricted pair connectivity.

One choice of fixed local data works at every congruence level. The compiler
emits the original X and Z check supports, the Hadamard sites, and the CNOT
layers of that encoder. Lean verifies the binary output and bounds the listing
by `O(n (log n)^8)` counted bit operations, including preparation of the
level-dependent data.

## Lean theorem

```lean
import QLDPCEncoding.CongruenceCertifiedListing

#check QLDPCEncoding.CongruenceSeed.SLThreeAddress.exists_countedCompiledNativeFamily
```

The theorem packages the code family, exact circuit, resource bounds, and
counted listing for the same fixed data.
[CongruenceCertifiedListing.lean](QLDPCEncoding/CongruenceCertifiedListing.lean)

- The rate, distance, check bounds, and on-block encoder use the literal native
  CSS checks. [GoodNativeLogarithmicCode.lean](QLDPCEncoding/GoodNativeLogarithmicCode.lean) ·
  [NativeLogarithmicEncoding.lean](QLDPCEncoding/NativeLogarithmicEncoding.lean)
- The compiled gate lists encode into the same signed code space and meet the
  uniform gate and depth bounds. [CompiledCongruenceNativeFamily.lean](QLDPCEncoding/CompiledCongruenceNativeFamily.lean) ·
  [CongruenceCompilerResources.lean](QLDPCEncoding/CongruenceCompilerResources.lean)
- The counted compiler produces a binary listing of those checks and layers.
  [CongruenceIndexedListingWork.lean](QLDPCEncoding/CongruenceIndexedListingWork.lean)

## Build and verify

Install Elan and run these commands from the repository root.
[Elan](https://github.com/leanprover/elan)

```sh
lake exe cache get
lake build
lake env lean Checks.lean
```

The toolchain and dependency revisions are pinned. The checks confirm the
main theorem is available, evaluate the one-bit inverse circuit, and audit
project declarations for axioms beyond Lean's standard three.
[Toolchain](lean-toolchain) · [Dependency lock](lake-manifest.json) ·
[GitHub Actions](.github/workflows/lean.yml)

## Manuscript and dependencies

The formalization follows the revised manuscript `main.tex` with SHA-256
`907a2f3e86934dd26d17feda77b3d61ca86a25a2b8fb5da3406d2d5d37e29d28`.
The proof index also records the supplementary developments.
[Proof index](COVERAGE.md)

Lean-QECert provides the binary code, stabilizer, and quantum state
foundations. Cite Keming He, Jiahan Chen, Enji Xiong, Zhongyi Ni, Lei Zhang,
and Xin Wang, *QECert: Formal Foundations for Quantum Error-Correction Theory
in Lean*. [Lean-QECert 0.1.0](https://github.com/QudeLeap/Lean-QECert/tree/e95846eab535f43a0454451d63516646bf5e462b) ·
[QECert paper](https://arxiv.org/abs/2611.05047)

The CNOT address comparison uses `QuantumAlg.Core.Base.WireAddress`.
[Lean-QuantumAlg, pinned revision](https://github.com/QudeLeap/Lean-QuantumAlg/tree/971dc8be8a153a116b6d7cd748f984d545861b00)

The trace-distance development draws on Lean-QIT's variational treatment.
[Lean-QIT 0.2.0](https://github.com/QuAIR/Lean-QIT/tree/a081b343123a6262b0fa4371d3fec7386757ff88)
