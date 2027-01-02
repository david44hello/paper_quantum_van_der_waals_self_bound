<!-- LIVE-LINKS-START -->
**Lean 4 checked all proofs. Comparator matched all 3 compared declarations to their standalone Lean statements. nanoda checked the exported proof terms.**

**Full four-theorem formalization (Theorems 1.1–1.4).** Theorem numbers match version 3 of *Bosons and Fermions with a Weak Attraction of Long but Finite Range Can Jump in Density and, at Temperature Zero, Hold Themselves Together* (DOI `10.5281/zenodo.25701117`; concept DOI `10.5281/zenodo.25657238`; theorem numbers unchanged from version 1). At zero temperature (`g.T = 0`), Theorems 1.1, 1.2(a)–(b), and 1.3 are proved with **zero external inputs** (`QuantumVDW.zero_temp_unconditional`), and Theorem 1.4 uses only local Rellich–Kondrachov compactness (`QuantumVDW.zero_temp_drop`). For arbitrary temperatures `0 ≤ g.T`, `QuantumVDW.all_targets` proves Theorems 1.1–1.4 from five explicit named `Prop` hypotheses (`Published.ThermalLimit`, `Published.ThermalReference`, `Published.FockEntropy`, `Published.FockSSA`, and `Published.Rellich`), with zero custom Lean `axiom` declarations and zero `sorry` in any proof module.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean verified all 3 compared proofs and supporting modules. | Passed |
| Comparator | All 3 compared theorems match their standalone Lean statements. | Passed |
| nanoda | Independent kernel checked the exported proof terms. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_quantum_van_der_waals_self_bound/
<!-- LIVE-LINKS-END -->

# Quantum van der Waals Phase Transition and Ground-State Self-Binding

Dave Goel · [Bosons and Fermions with a Weak Attraction of Long but Finite Range Can Jump in Density and, at Temperature Zero, Hold Themselves Together](https://doi.org/10.5281/zenodo.25701117)

Theorem numbers as in version 3 of the paper (identical to version 1).

## Compared theorems (3 entry points covering Theorems 1.1–1.4)

| Claim | Compared declaration | Explicit hypotheses |
| --- | --- | --- |
| Theorems 1.1, 1.2(a)–(b), and 1.3 at `T = 0` (`DensityJump`, `TypicalStrengths ∧ UniformRange`, `SelfBinding`) | `QuantumVDW.zero_temp_unconditional` | None (zero external inputs) |
| Theorem 1.4 at `T = 0` (`Drop`) | `QuantumVDW.zero_temp_drop` | `Published.Rellich` (local Rellich–Kondrachov compactness on bounded cubes for bound-cluster attainment) |
| Theorems 1.1, 1.2(a)–(b), 1.3, and 1.4 for all `0 ≤ T` | `QuantumVDW.all_targets` | `Published.ThermalLimit`, `Published.ThermalReference`, `Published.FockEntropy`, `Published.FockSSA` (all guarded by `0 < g.T → ...`), and `Published.Rellich` |

The [standalone statements](RegistryChallenge.lean) give the exact compared definitions and theorem types. The [audit](AUDIT.md) lists the kernel axioms used by each compared proof (`Classical.choice`, `Quot.sound`, `propext` only). Companion library declarations such as `QuantumVDW.forbidden_slopes` (Proposition 6.1) and `QuantumVDW.zero_temp_targets` remain proved in the library and are not separate compared targets.

## Scope notes and conventions

The core model, published-input, and target definitions live in [RegistryDefs.lean](QuantumVDW/RegistryDefs.lean) (re-exported by [Forces](QuantumVDW/Forces.lean), [Scalar](QuantumVDW/Scalar.lean), [Model](QuantumVDW/Model.lean), [Relative](QuantumVDW/Relative.lean), [Targets](QuantumVDW/Targets.lean), [Published](QuantumVDW/Inputs/Published.lean), [Modes](QuantumVDW/Inputs/Modes.lean), and [FockSSA](QuantumVDW/Inputs/FockSSA.lean)) and are mirrored verbatim in [RegistryChallenge.lean](RegistryChallenge.lean).

- The finite-volume pressure is a Dirichlet variational pressure over finite-rank mixtures of normalized, orthogonal trial vectors; zero extension imposes the boundary condition and the hard core.
- The internal ground state in Theorem 1.4 is expressed as a normalized minimizer of the relative quadratic form (`Gas.boundCluster`); spectral identification with a self-adjoint Hamiltonian eigenvector is outside the formal proof.
- In `UniformRange` (Theorem 1.2(b)), the quantifier order allows the comparison kink point for each `α` to depend on `γ`, matching the literal statement of Theorem 1.2(b).
- The dilute hard-disk / hard-ball remark in the abstract and Section 1.1 (citing Dyson and Lieb–Yngvason) is not one of the four numbered theorems and is outside this entry.

## Explicit published hypotheses (`0 < g.T` and Theorem 1.4)

No Lean `axiom` declarations are used. Five explicit `Prop` hypotheses are defined in [Published](QuantumVDW/Inputs/Published.lean), [Modes](QuantumVDW/Inputs/Modes.lean), and [FockSSA](QuantumVDW/Inputs/FockSSA.lean):

- `Published.ThermalLimit` and `Published.ThermalReference` (guarded by `0 < g.T → ...`): Ruelle (1969), existence of the thermodynamic pressure limit and admissibility of the reference free energy in the finite-rank Dirichlet variational convention.
- `Published.FockEntropy` (guarded by `0 < g.T → ...`): Lieb–Ruskai (1973) and Hainzl–Lewin–Solovej (2009, Proposition 14), finite-cube Fock-space entropy subadditivity with spectral partial-trace expectation identities (`Modes.Reductions`).
- `Published.FockSSA` (guarded by `0 < g.T → ...`): Section 2.1 block partial-trace strong subadditivity (`eq:SSA`, Lieb–Ruskai 1973; HLS 2009 Prop. 14), together with `Fock.CorridorReduction` on disjoint small cubes `box δ₀ c ⊆ D` (`δ₀ ∈ [1, 2]`): spectral partial-trace expectation identities for the kept marginal, second-quantized spatial-mask entropy subadditivity (`subadd`, Lemma 2.1 / HLS 2009 Prop. 14 & Appendix A), and the single-cube free-particle Neumann entropy–kinetic bound (`cube_svsT`, Section 2.1 `eq:SvsT`, Ruelle 1969). Identifying these spectral and partial-trace conventions with the operator-theoretic Fock-space formulation remains outside the formal proof. From these primitives, Lean proves the multi-cube union bound (`eq:SvsT`), Lemma 2.1(b), Proposition 4.2(a), Lemma 2.2(a), and Proposition 5.2 corridor gluing. At `g.T = 0`, all four thermal hypotheses are discharged vacuously.
- `Published.Rellich`: local Rellich–Kondrachov compactness on bounded cubes (Reed–Simon Vol. IV), used only for the final bound-cluster existence clause of Theorem 1.4.

## What to read

- [WHAT_TO_READ.md](WHAT_TO_READ.md): module map, proof architecture, and scope guide.
- [RegistryTargets.lean](QuantumVDW/RegistryTargets.lean) and [AllTargets.lean](QuantumVDW/AllTargets.lean): the three compared entry-point theorems.
- [OccupationProof.lean](QuantumVDW/OccupationProof.lean): self-binding (Theorem 1.3) and droplet surface-energy / bound-cluster proof (Theorem 1.4).
- [TorusZeroSystem.lean](QuantumVDW/TorusZeroSystem.lean), [TorusThermalSystem.lean](QuantumVDW/TorusThermalSystem.lean), and [TorusMeasureState.lean](QuantumVDW/TorusMeasureState.lean): two-phase torus Peierls comparison (Proposition 6.1, Theorems 1.1 and 1.2).

## Reproduce the checks

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

## Rights

Copyright (C) Dave Goel 2026–now. [CC-BY-NC-SA-4.0](../LICENSE) (third-party and earlier adapted files retain their Apache-2.0 terms; see [NOTICE](../NOTICE) and [licenses/Apache-2.0.txt](../licenses/Apache-2.0.txt)).
