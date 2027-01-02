# What to Read — Lean 4 Guide

Dave Goel · [Bosons and Fermions with a Weak Attraction of Long but Finite Range Can Jump in Density and, at Temperature Zero, Hold Themselves Together](https://doi.org/10.5281/zenodo.25701117) (version 3; concept DOI `10.5281/zenodo.25657238`)

Theorem numbers match version 3 of the paper (identical to version 1).

## Scope

This snapshot formalizes **all four numbered main theorems (Theorems 1.1, 1.2(a)–(b), 1.3, and 1.4)** of the paper via three compared declarations:

1. **`QuantumVDW.zero_temp_unconditional`** — Theorems 1.1 (`DensityJump`), 1.2(a)–(b) (`TypicalStrengths ∧ UniformRange`), and 1.3 (`SelfBinding`) at zero temperature (`g.T = 0`), proved with **zero external inputs** from Lean's three standard axioms.
2. **`QuantumVDW.zero_temp_drop`** — Theorem 1.4 (`Drop`) at zero temperature (`g.T = 0`), taking only **`Published.Rellich`** (local Rellich–Kondrachov compactness on bounded cubes for bound-cluster existence).
3. **`QuantumVDW.all_targets`** — Theorems 1.1, 1.2(a)–(b), 1.3, and 1.4 for all temperatures `0 ≤ g.T`, taking the five explicit named `Prop` hypotheses (`Published.ThermalLimit`, `Published.ThermalReference`, `Published.FockEntropy`, `Published.FockSSA`, and `Published.Rellich`). The four thermal hypotheses are guarded by `0 < g.T → ...` and drop out vacuously at `g.T = 0`.

Non-theorem remarks on dilute hard-disk/hard-ball asymptotics (citing Dyson and Lieb–Yngvason) are outside this entry.

## Module architecture

1. **Core definitions (`QuantumVDW/RegistryDefs.lean`, re-exported by `Forces.lean`, `Scalar.lean`, `Model.lean`, `Relative.lean`, `Targets.lean`, `Inputs/Published.lean`, `Inputs/Modes.lean`, `Inputs/FockSSA.lean`):** Short- and long-range potentials (`IsShortForce`, `IsLongForce`), van der Waals pressure and nondegenerate kinks (`pv`, `Wv`, `KinkWith`, `NondegKink`, `alphaCv`, `Admissible`), bosonic/fermionic `Wave` Sobolev space with weak derivatives, Dirichlet finite-rank grand-canonical pressure (`Mixture`, `Gas.boxPressure`, `Gas.pressure`), relative center-of-mass coordinates (`Internal`, `Gas.boundCluster`), explicit published input interfaces, and target statements (`DensityJump`, `TypicalStrengths`, `UniformRange`, `SelfBinding`, `Drop`).
2. **Scalar and pressure reductions (`QuantumVDW/Results.lean`, `PressureLimit.lean`, `Reductions.lean`):** Lebowitz–Penrose–Lieb pressure approximation (Lemma 2.2(c), `pressure_approximation`), typical nondegenerate kinks and uniform intervals (`gas_transition`), and self-binding/droplet reductions.
3. **Self-binding and droplet surface law (`QuantumVDW/OccupationProof.lean`, `UpperSurface.lean`, `Drop.lean`, `Spectral.lean`):** Zero-temperature asymmetric two-label measurement, bounded-degree cluster-graph false-label control (Lemma 7.7), relative-to-dense gluing, Loomis–Whitney isoperimetry (`QuantumVDW/Support/OAI/.../FiniteLatticeLoomis.lean`) for the lower surface bound, corridor cube-cutting for the upper surface bound, strict subadditivity, and hard-core HVZ ground-state attainment using `Published.Rellich`.
4. **Two-phase torus Peierls comparison (`QuantumVDW/TorusWalls.lean`, `TorusMeasure.lean`, `TorusMeasureState.lean`, `TorusSplit*.lean`, `TorusGlue.lean`, `TorusZeroSystem.lean`, `TorusThermalSystem.lean`, `TorusGap.lean`):** Smooth coarse densities, randomized 3-state labels, wall-proportional Fisher measurement kinetic bound (Proposition 4.2(a) proved unconditionally in `TorusMeasureState.lean` via Hermitian Gram-matrix spectral diagonalization and concavity of `Real.negMulLog`), adaptive visible-wall unicoherence hulls, cheap-cut splitting (Proposition 5.1), independent-copy Shearer gluing (Proposition 5.2), unconditional zero-temperature `torMeasuredSystem_zero`, and positive-temperature `torMeasuredSystem_thermal` deriving multi-cube `eq:SvsT`, Lemma 2.1(b), Lemma 2.2(a), and Proposition 5.2 from `Published.FockSSA` and `Published.ThermalLimit`.
5. **Entry points (`QuantumVDW/AllTargets.lean`, `QuantumVDW/RegistryTargets.lean`, `RegistryChallenge.lean`, `RegistrySolution.lean`):** Assembles `zero_temp_unconditional`, `zero_temp_drop`, and `all_targets` and matches them against the standalone pure-Mathlib statement file `RegistryChallenge.lean`.

## Explicit inputs and scope notes

- `Published.ThermalLimit`, `Published.ThermalReference` (`Inputs/Published.lean`): Ruelle (1969) thermodynamic limit and reference free-energy admissibility at `0 < g.T` in the finite-rank Dirichlet variational convention.
- `Published.FockEntropy` (`Inputs/Published.lean`, `Inputs/Modes.lean`): Lieb–Ruskai (1973) and Hainzl–Lewin–Solovej (2009, Proposition 14) finite-cube Fock entropy subadditivity at `0 < g.T`.
- `Published.FockSSA` (`Inputs/FockSSA.lean`): Section 2.1 block SSA (`eq:SSA`) and `Fock.CorridorReduction` on disjoint small cubes `box δ₀ c ⊆ D` (`δ₀ ∈ [1, 2]`), encoding kept spectral partial-trace expectations, spatial-mask entropy subadditivity (`subadd`, Lemma 2.1 / HLS 2009 Prop. 14 & App. A), and single-cube Neumann Gibbs bound (`cube_svsT`, `eq:SvsT`, Ruelle 1969) at `0 < g.T`. Identifying these spectral partial-trace conventions with operator-theoretic Fock-space partial traces is outside the formal proof.
- `Published.Rellich` (`Inputs/Published.lean`): local Rellich–Kondrachov $H^1 \hookrightarrow L^2_{\mathrm{loc}}$ compactness on bounded cubes (Reed–Simon Vol. IV), used only for `Gas.boundCluster` in Theorem 1.4.
- `Gas.boundCluster` expresses an internal ground state variationally as a normalized minimizer of the relative quadratic form; spectral identification with a self-adjoint operator eigenvector is outside the formal proof.

## Library comments

Comments inside supporting library files are brief signposts and may omit routine hypotheses. What is proved is the Lean statement itself; for the exact compared theorems and all hypotheses, read `RegistryChallenge.lean` and the entry-point modules `QuantumVDW/AllTargets.lean` and `QuantumVDW/RegistryTargets.lean`.

## Rights

Copyright (C) Dave Goel 2026–now. [CC-BY-NC-SA-4.0](../LICENSE) (third-party and earlier adapted files retain their Apache-2.0 terms; see [NOTICE](../NOTICE) and [licenses/Apache-2.0.txt](../licenses/Apache-2.0.txt)).
