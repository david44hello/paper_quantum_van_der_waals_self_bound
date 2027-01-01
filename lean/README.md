<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron.**

All four main theorems (and Proposition 6.1) are proved, given five cited results from the literature as explicit hypotheses at positive temperature (at zero temperature, Theorems 1.1–1.3 need no external inputs and Theorem 1.4 uses only local Rellich–Kondrachov compactness; inputs listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_quantum_van_der_waals_self_bound/
<!-- LIVE-LINKS-END -->

# What is proved

Theorem numbers follow version 1.00 of *Bosons and Fermions with a Weak Attraction of Long but Finite Range Can Jump in Density and, at Temperature Zero, Hold Themselves Together* (DOI `10.5281/zenodo.25657239`). All four main theorems (Theorems 1.1, 1.2, 1.3, and 1.4) are formalized in Lean.

- At zero temperature (`g.T = 0`), `QuantumVDW.zero_temp_targets` proves Theorems 1.1, 1.2, and 1.3 with **zero external inputs**, and Theorem 1.4 using only local Rellich–Kondrachov compactness (`Published.Rellich`).
- At positive temperature (`0 < g.T`), `QuantumVDW.all_targets` and `QuantumVDW.forbidden_slopes` prove Proposition 4.2(a), multi-cube `eq:SvsT`, Lemma 2.1(b), Lemma 2.2(a), and Proposition 5.2 corridor gluing in Lean, taking five explicit hypotheses: `Published.ThermalLimit`, `Published.ThermalReference`, `Published.FockEntropy`, `Published.FockSSA` (which includes block strong subadditivity together with the second-quantized spatial-mask entropy subadditivity from the proof of Lemma 2.1 and the single-cube Neumann free-particle entropy–kinetic bound from Section 2.1 `eq:SvsT`), and `Published.Rellich`.

The combined entry points in [AllTargets](QuantumVDW/AllTargets.lean) are:

- `QuantumVDW.all_targets`: proves `DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧ SelfBinding g ∧ Drop g` for any `g : Gas d` (`0 ≤ g.T`), taking the five hypotheses above.
- `QuantumVDW.zero_temp_targets`: proves all four theorems at zero temperature (`g.T = 0`) using no thermodynamic or Fock-space hypotheses (only `Published.Rellich` for ground-state attainment in Theorem 1.4).
- `QuantumVDW.forbidden_slopes`: proves Proposition 6.1 (`ForbiddenSlopes g.reference g.p`) unconditionally at `g.T = 0` via `TwoPhase.torMeasuredSystem_zero` and for `0 < g.T` via `TwoPhase.torMeasuredSystem_thermal`.

| Claim | Result in Lean | Explicit hypotheses |
|---|---|---|
| 1.1 (`DensityJump`) | `all_targets` / `zero_temp_targets` | None at `T = 0`; `ThermalLimit`, `ThermalReference`, `FockEntropy`, `FockSSA` at `T > 0` |
| 1.2 (`TypicalStrengths ∧ UniformRange`) | `all_targets` / `zero_temp_targets` (`theorem_1_2a_ground`, `theorem_1_2a` for 1.2(a)) | None at `T = 0`; `ThermalReference` for 1.2(a), plus `ThermalLimit`, `FockEntropy`, `FockSSA` for 1.2(b) at `T > 0` |
| 1.3 (`SelfBinding`) | `Walls.ground_results` / `all_targets` / `zero_temp_targets` | None |
| 1.4 (`Drop`) | `Walls.ground_results` / `all_targets` / `zero_temp_targets` | `Rellich` (local Rellich–Kondrachov compactness for ground-state attainment) |

## Scope notes and conventions

The definitions are in [Model](QuantumVDW/Model.lean), [Relative](QuantumVDW/Relative.lean), [Scalar](QuantumVDW/Scalar.lean), and [Targets](QuantumVDW/Targets.lean).

- The finite-volume pressure is a Dirichlet variational pressure over finite-rank mixtures of normalized, orthogonal trial vectors; zero extension imposes the boundary condition and the hard core.
- The internal ground state in Theorem 1.4 is expressed as a normalized minimizer of the relative quadratic form; spectral identification with a Hamiltonian eigenvector is outside the formal proof.
- In `UniformRange` (Theorem 1.2(b)), the quantifier order allows the comparison kink point for each `α'` to depend on `γ`, matching the literal statement of Theorem 1.2(b).
- The dilute hard-disk / hard-ball remark in the abstract and Section 1.1 (citing Dyson and Lieb–Yngvason) is not one of the four numbered theorems and is not formalized here.

## Reading the proof

The main proof components are:

- **Scalar and pressure reductions:** [Results](QuantumVDW/Results.lean), [PressureLimit](QuantumVDW/PressureLimit.lean) (`pressure_approximation`, Lemma 2.2(c)), and [Reductions](QuantumVDW/Reductions.lean) (`gas_transition`, `gas_binding`).
- **Self-binding and droplet surface law (Theorems 1.3 and 1.4):** [OccupationProof](QuantumVDW/OccupationProof.lean) (`Walls.occupation_problem`, `Walls.ground_results`, `main_targets`).
- **Two-phase torus Peierls argument (Proposition 6.1, Theorems 1.1 and 1.2):**
  - Wrapped Kac interaction and near-optimal canonical states: [WrappedKac](QuantumVDW/WrappedKac.lean).
  - Torus walls, isoperimetry, and lattice-animal entropy: [TorusWalls](QuantumVDW/TorusWalls.lean), [TorusEntropy](QuantumVDW/TorusEntropy.lean), [TorusTail](QuantumVDW/TorusTail.lean).
  - Smooth density readout, Fisher measurement cost, and wall payment: [TorusMeasure](QuantumVDW/TorusMeasure.lean), [TorusCharge](QuantumVDW/TorusCharge.lean), [TorusPay](QuantumVDW/TorusPay.lean).
  - Explicit measured canonical states and **Proposition 4.2(a)** (via Gram-matrix spectral diagonalization and concavity of `Real.negMulLog`): [TorusMeasureState](QuantumVDW/TorusMeasureState.lean).
  - Torus block approximation, splitting (Proposition 5.1), and gluing (Proposition 5.2): [TorusSystem](QuantumVDW/TorusSystem.lean), [TorusBlockApprox](QuantumVDW/TorusBlockApprox.lean), [TorusSplit](QuantumVDW/TorusSplit.lean), [TorusSplitMain](QuantumVDW/TorusSplitMain.lean), [TorusSplitFinal](QuantumVDW/TorusSplitFinal.lean), [TorusGlue](QuantumVDW/TorusGlue.lean).
  - Unconditional zero-temperature `TorMeasuredSystem`: [TorusZeroSystem](QuantumVDW/TorusZeroSystem.lean) (`torMeasuredSystem_zero`).
  - Positive-temperature `TorMeasuredSystem` (proving multi-cube `eq:SvsT`, Lemma 2.1(b), Lemma 2.2(a) `single_block`, and Proposition 5.2 `glue_pieces` in Lean from `Published.FockSSA` and `Published.ThermalLimit`): [TorusThermalSystem](QuantumVDW/TorusThermalSystem.lean) (`torMeasuredSystem_thermal`).
  - Forbidden slopes (Proposition 6.1) and final assembly: [TorusGap](QuantumVDW/TorusGap.lean) (`forbidden_slopes_of_system`), [AllTargets](QuantumVDW/AllTargets.lean) (`forbidden_slopes`, `all_targets`, `zero_temp_targets`).

## Assumptions and checks

[Published](QuantumVDW/Inputs/Published.lean), [Modes](QuantumVDW/Inputs/Modes.lean), and [FockSSA](QuantumVDW/Inputs/FockSSA.lean) state the five hypotheses explicitly as `Prop` / `structure` arguments rather than Lean `axiom` declarations:

- `Published.ThermalLimit` and `Published.ThermalReference` (guarded by `0 < g.T → ...`): Ruelle (1969), thermodynamic limit and reference free-energy admissibility in the finite-rank Dirichlet variational convention.
- `Published.FockEntropy` (guarded by `0 < g.T → ...`): Lieb–Ruskai (1973) and Hainzl–Lewin–Solovej (2009, Proposition 14), entropy subadditivity in Fock space with spectral partial-trace expectation identities (`Modes.Reductions`).
- `Published.FockSSA` (guarded by `0 < g.T → ...`): Section 2.1 block partial-trace strong subadditivity (`eq:SSA`, Lieb–Ruskai 1973; HLS Prop. 14), together with `Fock.CorridorReduction` on disjoint small cubes `box δ₀ c ⊆ D` (`δ₀ ∈ [1, 2]`): spectral partial-trace expectation identities for the kept marginal, the second-quantized spatial-mask entropy subadditivity inequality (`subadd`, from the proof of Lemma 2.1 / HLS Prop. 14 & Appendix A), and the single-cube free-particle Neumann entropy–kinetic bound (`cube_svsT`, from Section 2.1 `eq:SvsT`, Ruelle 1969). Identifying these spectral and partial-trace conventions with the operator-theoretic Fock-space formulation remains outside the formal proof. From these primitives, Lean proves the multi-cube union bound (`eq:SvsT`), Lemma 2.1(b), Proposition 4.2(a), Lemma 2.2(a), and Proposition 5.2 corridor gluing. At `g.T = 0`, all four thermal hypotheses are discharged vacuously.
- `Published.Rellich`: local Rellich–Kondrachov compactness on bounded cubes for Theorem 1.4.

From this folder, run `lake build QuantumVDW` and then `lake env lean Audit.lean`. The audit checks all key declarations including `exists_measured_canonical`, `torMeasuredSystem_zero`, `torMeasuredSystem_thermal`, `forbidden_slopes_of_system`, `forbidden_slopes`, `all_targets`, and `zero_temp_targets`, confirming they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
