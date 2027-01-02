module

public import QuantumVDW.TorusGap
public import QuantumVDW.TorusZeroSystem
public import QuantumVDW.TorusThermalSystem

/-!
# All Four Main Theorems
## version 0.30 — 20261227. Combines `forbidden_slopes_of_system` (Proposition 6.1), `torMeasuredSystem_zero` (zero temperature), `torMeasuredSystem_thermal` (positive temperature, proved from `Published.FockSSA` and `Published.ThermalLimit`), `pressure_approximation` (Lemma 2.2(c)), `gas_transition` (Theorems 1.1 & 1.2), and `Walls.ground_results` (Theorems 1.3 & 1.4).

At zero temperature (`g.T = 0`), `zero_temp_targets` proves Theorems 1.1, 1.2, and 1.3
with zero external inputs and Theorem 1.4 using only `Published.Rellich`.
At positive temperature (`0 < g.T`), `forbidden_slopes` and `all_targets` take five
explicit hypotheses: `Published.ThermalLimit`, `Published.ThermalReference`,
`Published.FockEntropy`, `Published.FockSSA` (which bundles block SSA together with the
Section 2.1 second-quantized spatial-mask entropy subadditivity of Lemma 2.1 and the
single-cube Neumann free-particle entropy–kinetic bound of `eq:SvsT`), and `Published.Rellich`.
-/

@[expose] public section
open Set Filter Topology
noncomputable section

namespace QuantumVDW

variable {d : ℕ}

/-- **Proposition 6.1 (Forbidden Slopes)** for any `Gas d` (`0 ≤ g.T`): proved unconditionally
at `g.T = 0` via `TwoPhase.torMeasuredSystem_zero`, and for `0 < g.T` via
`TwoPhase.torMeasuredSystem_thermal` (which derives Proposition 4.2(a), multi-cube `eq:SvsT`,
Lemma 2.1(b), Lemma 2.2(a), and Proposition 5.2 corridor gluing in Lean from the Section 2.1
`Published.FockSSA` interface — block SSA, masked entropy subadditivity, and the single-cube
Neumann entropy–kinetic bound). -/
theorem forbidden_slopes (g : Gas d)
    (thermal : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (fock : Published.FockSSA g) :
    ForbiddenSlopes g.reference g.p := by
  refine TwoPhase.forbidden_slopes_of_system g thermal ref
    (pressure_approximation thermal ref ssa) fun M_bnd hM => ?_
  rcases g.temp_nonneg.eq_or_lt with hT0 | hTpos
  · exact TwoPhase.torMeasuredSystem_zero g hT0.symm hM
  · exact TwoPhase.torMeasuredSystem_thermal g hTpos thermal fock hM

/-- **All four main theorems** (`DensityJump` = Theorem 1.1,
`TypicalStrengths ∧ UniformRange` = Theorem 1.2, `SelfBinding` = Theorem 1.3,
`Drop` = Theorem 1.4) for any `g : Gas d` (`0 ≤ g.T`), taking the five explicit hypotheses
`ThermalLimit`, `ThermalReference`, `FockEntropy`, `FockSSA` (block SSA plus the Section 2.1
masked entropy subadditivity of Lemma 2.1 and single-cube Neumann bound of `eq:SvsT` when
`0 < g.T`), and `Rellich`. -/
theorem all_targets (g : Gas d)
    (thermal : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (fock : Published.FockSSA g)
    (rellich : Published.Rellich) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g ∧ Drop g := by
  have htr := gas_transition (strict_trials g) ref thermal
    (pressure_approximation thermal ref ssa) (forbidden_slopes g thermal ref ssa fock)
  have hgr := Walls.ground_results g rellich
  exact ⟨htr.1, ⟨htr.2.1, htr.2.2⟩, hgr.1, hgr.2⟩

/-- **Zero-temperature main theorems** (`g.T = 0`):
Theorems 1.1, 1.2, and 1.3 with **zero external inputs**, and Theorem 1.4 using only
`Published.Rellich` for ground-state attainment. -/
theorem zero_temp_targets (g : Gas d) (hT : g.T = 0) (rellich : Published.Rellich) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g ∧ Drop g :=
  all_targets g
    (fun h => False.elim (hT.not_gt h))
    (fun h => False.elim (hT.not_gt h))
    (fun h => False.elim (hT.not_gt h))
    (fun h => False.elim (hT.not_gt h))
    rellich

end QuantumVDW
