-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import QuantumVDW.AllTargets

/-!
# Palomar Registry Entry-Point Targets

Separates the zero-temperature main results (`g.T = 0`) into:
- `QuantumVDW.zero_temp_unconditional`: Theorems 1.1, 1.2(a)-(b), and 1.3 with **zero external inputs**.
- `QuantumVDW.zero_temp_drop`: Theorem 1.4 using only `Published.Rellich` (local Rellich-Kondrachov compactness).

Together with `QuantumVDW.all_targets` (Theorems 1.1-1.4 for all `0 ≤ g.T` given the five
explicit published inputs), these form the three compared targets for the Palomar entry.
-/

@[expose] public section

namespace QuantumVDW

variable {d : ℕ}

/-- **Theorems 1.1, 1.2(a)-(b), and 1.3 at zero temperature (`g.T = 0`)**, proved with
**zero external hypotheses** (depending only on Lean's three standard axioms). -/
theorem zero_temp_unconditional (g : Gas d) (hT : g.T = 0) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g := by
  have htr := gas_transition (strict_trials g)
    (fun h => False.elim (hT.not_gt h)) (fun h => False.elim (hT.not_gt h))
    (pressure_approximation (fun h => False.elim (hT.not_gt h)) (fun h => False.elim (hT.not_gt h))
      (fun h => False.elim (hT.not_gt h)))
    (forbidden_slopes g (fun h => False.elim (hT.not_gt h)) (fun h => False.elim (hT.not_gt h))
      (fun h => False.elim (hT.not_gt h)) (fun h => False.elim (hT.not_gt h)))
  have hsb : SelfBinding g := fun α μ r data =>
    Domains.binding_at data (Glue.joint_of_split data (Corridor.split_of_selection data
      (Walls.Field.selection_of_spatial (Walls.spatial_of_occupation data (Walls.occupation_problem data)))))
  exact ⟨htr.1, ⟨htr.2.1, htr.2.2⟩, hsb⟩

/-- **Theorem 1.4 (`Drop`) at zero temperature (`g.T = 0`)**, taking only
`Published.Rellich` (local Rellich-Kondrachov compactness on bounded cubes for
bound-cluster ground-state attainment). -/
theorem zero_temp_drop (g : Gas d) (hT : g.T = 0) (rellich : Published.Rellich) :
    Drop g :=
  (zero_temp_targets g hT rellich).2.2.2

end QuantumVDW
