module

public import QuantumVDW.GapComparison
public import QuantumVDW.LocalUniform

/-! # From finite boxes to the limiting pressure -/

@[expose] public section
open Set Filter Topology

namespace QuantumVDW

variable {d : ℕ} {g : Gas d}

/-- The outstanding construction for the positive-density comparison. The scale
is fixed before passing to the thermodynamic limit. There is no assumption
on differentiability, the pressure gap or the density at the chosen point. -/
def PhaseComparisons (g : Gas d) : Prop :=
  ∀ α > 0, ∀ μ l r, NondegKink g.reference α μ l r →
    ∀ ε > 0, ∃ τ > 0, ∃ s > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ β : ℝ, 0 < β → |β - α| ≤ s → ∀ x : ℝ, |x - μ| ≤ τ →
        ∃ w : DensityLaw (g.p β γ) g.T x, ∀ᶠ i in atTop,
          Comparison.TwoPhase (w.law i) (w.X i) l r ε (-w.volume i * w.pressure i x)

theorem no_intermediate_density (had : Admissible g.reference (closePacking d))
    (compare : PhaseComparisons g) : ForbiddenSlopes g.reference g.p := by
  intro α hα μ l r hk ε hε
  obtain ⟨hl,hr,-,-⟩ := scalarBasic _ _ had _ _ _ _ hk.toKinkWith
  obtain ⟨τ,hτ,s,hs,γ₀,hγ₀,h⟩ := compare α hα μ l r hk ε hε
  refine ⟨τ,hτ,min s (α/2),by positivity,γ₀,hγ₀,?_⟩
  intro γ hγ hγ' β hβ x hx m hm
  obtain ⟨h1,h2⟩ := le_min_iff.mp hβ
  have hb : 0 < β := by linarith [(abs_le.mp h2).1]
  obtain ⟨w,hw⟩ := h γ hγ hγ' β hb h1 x hx
  exact Comparison.gap_of_comparison w g.temp_nonneg hl hr hε hm hw

/-- In the zero-temperature comparison, the free energy per volume is minus
the finite-box pressure. The two comparisons use the same domain energy G. -/
def DenseComparisons (g : Gas d) : Prop :=
  ∀ α μ r, SelfBoundData g α μ r →
    ∀ ε > 0, ∃ τ > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ x : ℝ, |x - μ| ≤ τ → 0 < g.p α γ x →
        ∃ (w : DensityLaw (g.p α γ) 0 x) (θ err : ℕ → ℝ),
          Tendsto err atTop (𝓝 0) ∧
          ∀ᶠ i in atTop, θ i ≤ 1 ∧ θ i * (r - ε) ≤ (w.law i).mean (w.X i) ∧
            ∃ G W c e : ℝ, 0 ≤ W ∧ 0 < c ∧ e ≤ c/4 ∧
              G + c/2 * W - err i ≤ -w.pressure i x ∧
              -θ i * w.pressure i x ≤ G + e * W

theorem dense_limit (compare : DenseComparisons g)
    (α μ r : ℝ) (data : SelfBoundData g α μ r) : DensePhase (g.p α) μ r := by
  intro ε hε
  obtain ⟨τ,hτ,γ₀,hγ₀,h⟩ := compare α μ r data ε hε
  refine ⟨τ,hτ,γ₀,hγ₀,?_⟩
  intro γ hγ hγ' x hx hpos m hm
  obtain ⟨w,θ,err,herr,hw⟩ := h γ hγ hγ' x hx hpos
  refine Comparison.dense_of_comparison w hm hpos θ err herr ?_
    (hw.mono fun _ hi => hi.1) (hw.mono fun _ hi => hi.2.1)
  filter_upwards [hw] with i hi
  obtain ⟨-, -, G, W, c, e, hw, hc, he, hs, hg⟩ := hi
  have hcomp := Comparison.ground_comparison hw he hs hg
  nlinarith

/-- The remaining steps are named mathematical estimates in the paper.
None is included in a published-input definition. -/
theorem first_two_of_comparisons (g : Gas d)
    (thermal : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (lp : PointwiseLP g) (compare : PhaseComparisons g) :
    DensityJump g ∧ TypicalStrengths g.reference (closePacking d) ∧ UniformRange g.reference g.p :=
  gas_transition (strict_trials g) ref thermal (local_approximation ref thermal lp)
    (no_intermediate_density (reference_domain (strict_trials g) ref) compare)

theorem self_binding_of_comparisons (g : Gas d) (lp : PointwiseLP g)
    (compare : DenseComparisons g) : SelfBinding g := by
  intro α μ r data
  have th : Published.ThermalReference g := fun h => False.elim (data.temp.not_gt h)
  have lim : Published.ThermalLimit g := fun h => False.elim (data.temp.not_gt h)
  exact gas_binding (strict_trials g) (local_approximation th lim lp)
    (dense_limit compare) α μ r data

end QuantumVDW
