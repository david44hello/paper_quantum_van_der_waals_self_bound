module

public import QuantumVDW.Results

/-! # Dense finite-volume trial vectors at the vacuum edge -/

@[expose] public section

open MeasureTheory Filter Set Topology
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {v : Pt d → ℝ} {L μ z r δ : ℝ}

lemma pure_near_sup (hT : g.T = 0) {b : ℝ} (hb : b < g.tot v μ L) :
    ∃ n : ℕ, ∃ ψ : Sector g n, g.normalized (cube d L) ψ ∧ b < μ * n - g.energy v ψ := by
  by_contra! h
  refine hb.not_ge (csSup_le ⟨0, zero_mem_payoffs g v μ L⟩ ?_)
  rintro _ ⟨w,rfl⟩
  exact w.payoff_le_of_pure hT h

/-- Above the edge the right derivative is a lower bound for each secant.
For large cubes this gives a single pure vector with both the desired
particle number and the desired energy per particle. -/
theorem dense_trials (hT : g.T = 0) (reg : BoxRegular g v)
    (hE : ∀ n : ℕ, z * n ≤ g.bottom v n) {R B : ℝ} (hv : Packing.FiniteRange v B R)
    (hz : g.pressure v z = 0) (hr : HasDerivWithinAt (g.pressure v) r (Ioi z) z)
    {a : ℝ} (ha : 0 < a) (har : a < r) (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∃ n : ℕ, ∃ ψ : Sector g n, g.normalized (cube d L) ψ ∧
      a * L ^ d < n ∧ g.energy v ψ - z * n < δ * n := by
  have hs := Pressure.rs reg.convex (show z < z+δ by linarith)
  have hder : rightSlope (g.pressure v) z = r := hr.derivWithin (uniqueDiffWithinAt_Ioi z)
  rw [hder, slope_def_field, hz, sub_zero, add_sub_cancel_left, le_div_iff₀ hδ] at hs
  have hgt : a * δ < g.pressure v (z+δ) := (mul_lt_mul_of_pos_right har hδ).trans_le hs
  filter_upwards [(reg.2 (z+δ)).eventually_const_lt hgt, eventually_gt_atTop (0 : ℝ)] with L h hL
  change a * δ < g.tot v (z+δ) L / L ^ d at h
  obtain ⟨n,ψ,hψ,hψ'⟩ := pure_near_sup hT ((lt_div_iff₀ (by positivity : 0 < L^d)).mp h)
  have hlo := (hE n).trans (bottom_le_energy hv hψ)
  refine ⟨n,ψ,hψ,?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ hδ.le
    linarith
  · linarith [show 0 < a * δ * L^d by positivity]

theorem bulk_at_binding {α γ μ r : ℝ} (data : SelfBoundData g α μ r)
    (hγ : 0 < γ) (bound : BindingAt (g.p α γ) (g.E α γ) z r (r/4)) (hr : 0 < r)
    (hδ : 0 < δ) :
    ∀ᶠ L : ℝ in atTop, ∃ n : ℕ, ∃ ψ : Sector g n, g.normalized (cube d L) ψ ∧
      (r/2) * L^d < n ∧ g.energy (g.potential α γ) ψ - z * n < δ * n := by
  obtain ⟨-,hp,⟨u,hu,hu'⟩,-,hlo,-⟩ := bound
  obtain ⟨B,R,hv⟩ := Packing.finiteRange_potential g α hγ
  exact dense_trials data.temp (ground_pressure_limit g data.temp α hγ) hlo hv
    (hp z le_rfl) hu (by positivity) (by linarith [(abs_le.mp hu').1]) hδ

end QuantumVDW
