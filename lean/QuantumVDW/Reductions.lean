module

public import QuantumVDW.UpperSurface
public import QuantumVDW.Spectral
public import QuantumVDW.PressureLimit
public import QuantumVDW.GrowingCluster

/-!
# Remaining estimates

Each implication here is a reduction. The comparisons and
lower surface estimate in the hypotheses remain to be proved.
-/

@[expose] public section

namespace QuantumVDW

variable {d : ℕ}

/-- The ground-state implications need no positive-temperature hypotheses. -/
theorem drop_of_large_cubes (g : Gas d)
    (compare : DenseComparisons g)
    (lower : ∀ α μ r, SelfBoundData g α μ r → TailSurface g α)
    (rellich : Published.Rellich) :
    SelfBinding g ∧ Drop g := by
  have binding : SelfBinding g := fun α μ r data =>
    self_binding_of_comparisons g (ground_pointwise data.temp) compare α μ r data
  refine ⟨binding, drop_of_estimates binding
    (fun α _ _ hγ => subadditive_energy g α hγ) ?_ ?_ (fun α _ _ _ => spectral_binding g α rellich)⟩
  · exact fun α μ r h => lower_of_large binding h (large_of_tail h (lower α μ r h))
  · exact fun α μ r h => good_of_bulk h (bulk_of_cut binding h (GridCut.cube_cut g h.strength h.repulsive))

/-- Dependency statement for all four targets. The three thermal inputs
apply only at positive temperature. Rellich is used for the internal ground
state. The three remaining estimates are internal proof obligations. -/
theorem remaining_estimates (g : Gas d)
    (thermal : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (ssa : Published.FockEntropy g) (phases : PhaseComparisons g) (dense : DenseComparisons g)
    (lower : ∀ α μ r, SelfBoundData g α μ r → TailSurface g α)
    (rellich : Published.Rellich) :
    DensityJump g ∧ (TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p) ∧
    SelfBinding g ∧ Drop g := by
  have lp := pointwise_limit thermal ref ssa
  obtain ⟨hj, ha, hb⟩ := first_two_of_comparisons g thermal ref lp phases
  exact ⟨hj, ⟨ha,hb⟩, drop_of_large_cubes g dense lower rellich⟩

end QuantumVDW
