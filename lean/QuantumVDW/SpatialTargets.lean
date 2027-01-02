module

public import QuantumVDW.SpatialReduction

/-!
# Spatial estimates still required by the four main results
## version 0.10 — 20261226. These are reductions. Both the two-phase comparison and the finite spatial selection are internal proof obligations.
-/

@[expose] public section
namespace QuantumVDW

variable {d : ℕ}

/-- The two remaining hypotheses on this route are the general two-phase
comparison and a spatial construction for the repulsive reference gas at zero
temperature. The latter is a common step for the two ground-state results. -/
theorem spatial_targets (g : Gas d)
    (thermal : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (rellich : Published.Rellich)
    (phases : PhaseComparisons g)
    (spatial : ∀ α μ r, SelfBoundData g α μ r → Walls.Field.Spatial g α μ r) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g ∧ Drop g := by
  obtain ⟨hj,ha,hb⟩ := first_two_of_comparisons g thermal ref
    (pointwise_limit thermal ref ssa) phases
  exact ⟨hj,⟨ha,hb⟩,Walls.Field.ground_of_spatial g rellich spatial⟩

end QuantumVDW
