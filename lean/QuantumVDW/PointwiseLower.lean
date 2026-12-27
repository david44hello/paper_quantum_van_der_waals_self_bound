module

public import QuantumVDW.CanonicalNear
public import QuantumVDW.LowerLimit
public import QuantumVDW.LocalUniform

/-!
# Lower half of the pressure limit
## version 0.10 — 20261226. A tangent to the attractive quadratic selects a reference chemical potential, with no uniqueness assumption.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {α : ℝ}

/-- Lower bound in Lemma 2.2(c) for the full range of temperatures and both statistics. -/
theorem pointwise_lower (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (hα : 0 ≤ α) (μ : ℝ) {e : ℝ} (he : e < pv g.reference α μ) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), e < g.p α γ μ := by
  have had := reference_domain (strict_trials g) ref
  obtain ⟨ρ,hρ⟩ := had.exists_mx α μ
  have hb : e + α / 2 * ρ ^ 2 < g.pressure g.φ (μ + α * ρ) := by
    have hh : (((μ + α * ρ) * ρ - g.pressure g.φ (μ + α * ρ) : ℝ) : EReal) ≤
        g.reference ρ := le_dual _ _ _
    rw [← had.coe_toReal hρ.1,EReal.coe_le_coe_iff] at hh
    rw [had.pv_eq hρ] at he
    linarith
  obtain ⟨L,hL,n,w,hw⟩ := Canonical.sufficiently_good lim _ hb
  rw [Canonical.change_mu,add_div,mul_div_assoc] at hw
  refine Kac.trial_eventually lim hα hL w μ ?_
  linarith [mul_nonneg hα (sq_nonneg (ρ - (n:ℝ) / (L+g.r)^d))]

def PointwiseUpper (g : Gas d) : Prop :=
  ∀ α > 0, ∀ μ e : ℝ, pv g.reference α μ < e → ∀ᶠ γ in 𝓝[>] (0:ℝ), g.p α γ μ < e

theorem pointwise_of_upper (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (h : PointwiseUpper g) : PointwiseLP g :=
  fun α hα μ => tendsto_order.mpr
    ⟨fun _ he => pointwise_lower lim ref hα.le μ he, h α hα μ⟩

end QuantumVDW
