# Depth-Optimal Coherent Encoding of Good Quantum LDPC Codes

Lean 4 formalisation of arXiv:2612.26879v1. [Coverage](COVERAGE.md) maps the 21 numbered results before the appendices to Lean declarations and their hypotheses.

This formalisation builds on [Lean-QECert](https://github.com/QudeLeap/Lean-QECert) by QudeLeap. We use its Lean definitions and theorems for CSS codes, syndrome measurements, Gibbs states and quantum Tanner codes. The project pins Lean-QECert to [commit `e95846e`](https://github.com/QudeLeap/Lean-QECert/commit/e95846eab535f43a0454451d63516646bf5e462b).

## What is proved

* [ExtensionTower.lean](QLDPCEncoding/ExtensionTower.lean) proves `ExpandingTowerLevel.freeFamily` for the manuscript’s truncated free-algebra seed. Given an inverse-paired generator list with the stated uniform displacement estimate, the construction gives unbounded block lengths at any fixed positive extension height and target rate strictly between zero and one. The family includes code parameters, exact encoding, noisy-syndrome recovery, exact Gibbs preparation and low-temperature depth lower bounds.
* [FreeSeed.lean](QLDPCEncoding/FreeSeed.lean) proves the size and period estimates. [QuotientPeriod.lean](QLDPCEncoding/QuotientPeriod.lean) transports the seed period to the quotient action used by the first inversion branch.
* [FieldCircuit.lean](QLDPCEncoding/FieldCircuit.lean) gives a physical in-place additive FFT with its inverse for arbitrary batches of polynomials. [RowGroup.lean](QLDPCEncoding/RowGroup.lean) verifies the shared and residual additions for one group of rows. [RestrictedProduct.lean](QLDPCEncoding/RestrictedProduct.lean) relates the group-algebra inverse to ranked convolution and compiles the composition of extraction, compressed multiplication and expansion.
* [FastKernel.lean](QLDPCEncoding/FastKernel.lean) constructs both reversible line circuits, including the low and high restricted solves. `encoderFromLineCosts` turns inverse adders that fit on the other lines into a code-block schedule. `nativeFromFastLines` includes the signed CSS range and the Hadamard count. `scheduledGibbsFromWriter` accounts for the remaining preparation stages given a schedule and syndrome writer.

The revised **N (log N)^(1/2+o(1))** estimate is expressed in [NativeCodeFamily.lean](QLDPCEncoding/NativeCodeFamily.lean) in two forms. For every ε > 0 the exponent 1/2 + ε suffices on all sufficiently large blocks. `scheduleBounds` also supplies a single positive correction e(t) tending to zero for the two schedules at block t. [StageEncoder.lean](QLDPCEncoding/StageEncoder.lean) and [StageGibbs.lean](QLDPCEncoding/StageGibbs.lean) count the physical schedules. The encoder uses the data block itself. The thermal circuit uses at most (11 + 4Δ)N additional wires.

[SchreierGap.lean](QLDPCEncoding/SchreierGap.lean) proves `FreeSeed.mainFamily` assuming the finite permutation action consequence of the property (T) input cited in Appendix B.1. The proof constructs one inverse-paired list for all truncations. [KazhdanSeed.lean](QLDPCEncoding/KazhdanSeed.lean) reduces that assumption to the finite-dimensional orthogonal representation inequality in `OrthogonalGap`. The family also carries a fixed [address program](QLDPCEncoding/AddressRecipe.lean) and [binary check streams](QLDPCEncoding/CheckStreams.lean) for both sectors. [JointStreams.lean](QLDPCEncoding/JointStreams.lean) gives a single level-indexed procedure for the two streams with a near-linear operation count when indexed reads and coordinate conversions are primitive. [IntervalListing.lean](QLDPCEncoding/IntervalListing.lean) verifies the gate address pass on packed intervals supplied with integer job records. The cited property (T) input is an explicit hypothesis. [EncoderStream.lean](QLDPCEncoding/EncoderStream.lean) generates one binary listing for both check tables, the Hadamard sites and the CNOT layers. Lean bounds serialization with supplied wire numbers by O(N (1 + log N)²). [DigitOutput.lean](QLDPCEncoding/DigitOutput.lean) includes the binary conversion of every face address and proves an O(N (1 + log N)³) bound for the writing pass. [Coverage](COVERAGE.md) specifies which parts of the generation argument are verified.

Proposition 2.1 gives the density lower bound for every syndrome right inverse. Proposition 5.2 gives worst-case syndrome queries and bounded-fan-in decoding depth. Proposition 6.2 gives a uniform preparation-depth lower bound for general CSS Hamiltonians with equal gaps per check.

## Verification

Use the toolchain in `lean-toolchain` and dependencies pinned in `lake-manifest.json`. From this directory run

```sh
lake build
lake env lean Checks.lean
```

[QLDPCEncoding.lean](QLDPCEncoding.lean) is the library entry point. [Checks.lean](Checks.lean) tests small circuits, checks that key declarations are present and audits every imported declaration in the project namespace. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. This audit detects proof placeholders. The mathematical hypotheses of each result are part of its Lean type.
