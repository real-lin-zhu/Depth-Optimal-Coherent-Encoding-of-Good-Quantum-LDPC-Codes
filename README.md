# Logarithmic-depth coherent encoding of quantum LDPC codes

Lean 4 formalization of the endpoint and borrowed-work construction in
*Logarithmic-depth coherent encoding and thermal-state preparation of good
quantum LDPC codes*. The source revision is the manuscript's `main.tex`
with SHA-256
`647480e3520ad51ae61406b8a0790dc25f8fe33f2dea8258817231796ea37e0c`.
The original research notes were used to cross-check the Fibonacci readout
and the treatment of occupied work wires.

## Build and verify

Install [Elan](https://github.com/leanprover/elan) and run these commands
from the repository root. Elan selects the Lean version in
[`lean-toolchain`](lean-toolchain), and Lake reads the dependency revisions
from [`lake-manifest.json`](lake-manifest.json).

```sh
lake exe cache get
lake build
lake env lean Checks.lean
```

The first build compiles the imported Lean-QECert modules. The Mathlib cache
avoids rebuilding their Mathlib dependencies. [`Checks.lean`](Checks.lean)
evaluates the inverse circuit on every one-bit input, target and work state,
and audits exported declarations for dependencies on axioms beyond Lean's
standard three. The [GitHub Actions workflow](.github/workflows/lean.yml)
runs the same checks.

```lean
import QLDPCEncoding

#check QLDPCEncoding.CNOTProgram.run_inverseAdder_exact
#check QLDPCEncoding.paired_inverse_addition
#check QLDPCEncoding.SeparatedEndpoints.encode_range
#check QLDPCEncoding.gibbs_syndrome_bernoulli
```

## Manuscript coverage

| Manuscript result | Lean declarations and scope |
| --- | --- |
| Labelled faces and endpoint normalization (`sec:end`, `prop:rank`) | [`LabelledFaces.lean`](QLDPCEncoding/LabelledFaces.lean) defines the four views, inverse labels and regular line endpoint maps. [`Endpoints.lean`](QLDPCEncoding/Endpoints.lean) derives the systematic shear, endpoint surjectivity and free-coordinate completion from a normalized pivot. |
| Endpoint factorization (`prop:grid`) | [`Lines.lean`](QLDPCEncoding/Lines.lean) proves opposite lifts commute when their address blocks commute. [`Factorization.lean`](QLDPCEncoding/Factorization.lean) transports each check term through the shared-address change of basis. [`GridCode.lean`](QLDPCEncoding/GridCode.lean) obtains the signed Lean-QECert CSS code normal form from separated endpoints and cross-commutation. [`Coordinates.lean`](QLDPCEncoding/Coordinates.lean) counts the free sites. [`Encoder.lean`](QLDPCEncoding/Encoder.lean) composes the initialization isometry with the inverse change of basis and proves that its image is the entire signed code space. |
| Dyadic period (`thm:inverse`) | [`Period.lean`](QLDPCEncoding/Period.lean) proves the twice-the-matrix-size nilpotence bound from nilpotence after augmentation in an elementary-abelian group algebra. The matrix representing the subgroup action is supplied as input. |
| Inverse addition and circuit counts (`thm:inverse`, `sec:circuit-counts`) | [`BorrowedInverse.lean`](QLDPCEncoding/BorrowedInverse.lean) proves the dyadic lower-left block identity and the two-pass cancellation. [`CompileInverse.lean`](QLDPCEncoding/CompileInverse.lean) generates CNOT matchings, proves their exact action and counts gates and layers from the supplied sparse matchings. [`PairedLines.lean`](QLDPCEncoding/PairedLines.lean) embeds borrowed wires into the other physical line and proves the two-batch update. [`CoherentInverse.lean`](QLDPCEncoding/CoherentInverse.lean) proves equality to the ideal shear on a joint Hilbert space with arbitrary reference inputs. |
| Support growth (Introduction) | [`LightCone.lean`](QLDPCEncoding/LightCone.lean) proves the doubling bound for a partner-per-layer light cone and the resulting `Nat.clog 2 d` bound when the output support has size at least `d`. |
| Distance and recovery (`lem:incidence`, `eq:dist`, `eq:residual`) | [`Incidence.lean`](QLDPCEncoding/Incidence.lean) derives the charged global estimate from the two walk-mixing bounds. It proves the stated relative-distance coefficient from a minimum-line witness and the sequential stopped-decoder residual bound from its budget and readout inequalities. [`Distance.lean`](QLDPCEncoding/Distance.lean) combines the two sector witnesses using Lean-QECert's semantic stabilizer distance. |
| Thermal syndrome weights (`thm:thermal`) | [`Thermal.lean`](QLDPCEncoding/Thermal.lean) derives independent Bernoulli weights for the actual Lean-QECert Gibbs syndrome projectors when the two literal check maps are surjective. For a check with violation energy `c`, the bit parameter is `β * c`. The Lean-QECert Hamiltonian assigns gap `2` to each row. |

The formalization is a verified development of the finite construction and
its algebraic estimates. The full existence theorem at arbitrary target
rate requires the explicit expanding family, the augmentation-to-native-pivot
construction, and the product-expansion and geometric hypotheses of the
distance proof. The uniform gate-listing algorithm and full circuit assembly,
the decoder algorithms, the native thermal circuit and its depth guarantees,
passive thermalization, and the inverse-width and recursion obstructions
remain outside the checked development. The manuscript's family has an
`O(n log n)` gate bound, and the linear-size question remains open.

## Dependency and citation

This project imports [Lean-QECert 0.1.0](https://github.com/QudeLeap/Lean-QECert/tree/e95846eab535f43a0454451d63516646bf5e462b).
For the library foundations, cite Keming He, Jiahan Chen, Enji Xiong, Zhongyi Ni,
Lei Zhang, and Xin Wang, [*QECert: Formal Foundations for Quantum
Error-Correction Theory in Lean*](https://arxiv.org/abs/2611.05047).
