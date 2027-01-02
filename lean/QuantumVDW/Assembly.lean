module

public import QuantumVDW.Potentials
public import QuantumVDW.Tensor
public import QuantumVDW.Truncate
public import QuantumVDW.Transition
public import QuantumVDW.VacuumJump

/-! # Application to the actual gas -/

@[expose] public section

open Set Filter Topology
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {v : Pt d → ℝ} {R : ℝ}

/-- Tensor products on separated regions, with the chosen spin and statistics. -/
theorem join_waves (g : Gas d) (hv : IsShortForce v R) : SeparatedProduct g v R :=
  fun _ _ _ _ _ _ hsep _ _ hψ hχ => Tensor.exists_product hv hsep hψ hχ

theorem bounded_approximation (g : Gas d) (hv : IsShortForce v R) : BoundedApproximation g v := by
  obtain ⟨B, hB⟩ := hv.finiteRange
  exact fun _ => Truncate.exists_bounded_wave g hB

theorem actual_ground_limit (hT : g.T = 0) (hv : IsShortForce v R) :
    BoxRegular g v ∧ ∀ μ : ℝ, g.pressure v μ = sSup (separatedDensities (g.tot v μ) d R) := by
  obtain ⟨B, hB⟩ := hv.finiteRange
  have hr := zero_le_one.trans hv.one_le
  exact ground_regular hT hr (stable_cubes hB hv.one_le g)
    (Tiling.cube_copies hr (join_waves g hv))

theorem gas_pressures (h : Published.ThermalLimit g) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    BoxRegular g (g.potential α γ) := by
  obtain ⟨R, hv⟩ := g.finite_potential α hγ
  exact regular_of_join h hv (join_waves g hv)

theorem gas_subadditive (ht : StrictTrials g) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    Subadditive (g.E α γ) := by
  obtain ⟨R, hv⟩ := g.finite_potential α hγ
  obtain ⟨B, hB⟩ := hv.finiteRange
  exact subadditive_bottom hB (join_waves g hv) (cube_core ht (bounded_approximation g hv))

theorem vacuum_edge (ht : StrictTrials g) (hT : g.T = 0) (α : ℝ) {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    g.p α γ x = 0 ↔ ∀ n : ℕ, x * n ≤ g.E α γ n := by
  obtain ⟨R, hv⟩ := g.finite_potential α hγ
  obtain ⟨B, hB⟩ := hv.finiteRange
  exact (edge_law hB hv.one_le hT ht (join_waves g hv) (bounded_approximation g hv)).2 x

theorem reference_domain (ht : StrictTrials g) (th : Published.ThermalReference g) :
    Admissible g.reference (closePacking d) :=
  admissible_of_join th (join_waves g g.short) ht

theorem typical_positive (hT : 0 < g.T) (th : Published.ThermalReference g) :
    TypicalStrengths g.reference (closePacking d) :=
  typical_strengths (th hT)

/-- For the first two theorems it remains to establish the two estimates
of Lemma 2.2(c) and Proposition 6.1. -/
theorem gas_transition (ht : StrictTrials g) (th : Published.ThermalReference g)
    (lim : Published.ThermalLimit g)
    (approximation : LocalApproximation g.reference g.p) (gap : ForbiddenSlopes g.reference g.p) :
    DensityJump g ∧ TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p :=
  transition_of_gap g (reference_domain ht th)
    (fun α _ _ hγ => (gas_pressures lim α hγ).convex) approximation gap

/-- Ground-state reduction, with no positive-temperature input. -/
theorem gas_binding (ht : StrictTrials g)
    (approximation : LocalApproximation g.reference g.p)
    (dense : ∀ α μ r, SelfBoundData g α μ r → DensePhase (g.p α) μ r) :
    SelfBinding g := by
  intro α μ r data
  have th : Published.ThermalReference g := fun h => False.elim (data.temp.not_gt h)
  have lim : Published.ThermalLimit g := fun h => False.elim (data.temp.not_gt h)
  have had := reference_domain ht th
  have hj := jump_of_dense had data.nondegenerate
    (fun _ hγ => (gas_pressures lim α hγ).convex) (fun _ hγ => (gas_pressures lim α hγ).nonneg)
    (fun δ hδ => by
      obtain ⟨γ₀,hγ₀,H⟩ := approximation α data.strength μ δ hδ
      exact ⟨γ₀,hγ₀,fun γ hγ hγ' => H γ hγ hγ' α data.strength (by simp)⟩)
    (dense α μ r data)
  exact binding_of_dense data had hj (dense α μ r data)
    (fun _ hγ => (gas_pressures lim α hγ).convex)
    (fun _ hγ => (gas_pressures lim α hγ).mono)
    (fun _ hγ => (gas_pressures lim α hγ).nonneg)
    (fun _ hγ => vacuum_edge ht data.temp α hγ)
    (fun _ hγ => gas_subadditive ht α hγ)

end QuantumVDW
