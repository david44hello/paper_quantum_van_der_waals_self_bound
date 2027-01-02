module

public import QuantumVDW.FiniteGain

/-!
# Density penalty at a nondegenerate contact
## version 0.10 — 20261226. The cell estimate uses the true canonical free energy. At a vacuum contact the penalty can be made linear near zero.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW
variable {d n : ℕ} {g : Gas d} {L α μ l r h c : ℝ}

namespace Canonical

theorem dual_bound (lim : Published.ThermalLimit g) (hL : 0 < L)
    (w : Canonical g (cube d L) n) :
    g.reference (n / (L+g.r)^d) ≤ ((-w.payoff g.φ 0 / (L+g.r)^d : ℝ) : EReal) := by
  have hr := zero_le_one.trans g.short.one_le
  have hp : 0 < (L+g.r)^d := by positivity
  refine iSup_le fun x => ?_
  rw [EReal.coe_le_coe_iff]
  have hb := Kac.reference_bound lim hL w x
  have he := w.change_mu g.φ 0 x
  rw [zero_add] at he
  rw [← mul_div_assoc,div_sub' hp.ne',div_le_div_iff_of_pos_right hp]
  linarith

/-- The full quadratic term in Lemma 2.2(a) for a Dirichlet cell.
The density uses the cell and its surrounding corridor. -/
theorem quadratic (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (hL : 0 < L) (w : Canonical g (cube d L) n)
    (hq : ∀ ρ, ((c * min (|ρ-l|^2) (|ρ-r|^2) : ℝ) : EReal) ≤ Wv g.reference α μ ρ) :
    let V := (L + g.r)^d
    let ρ := (n:ℝ)/V
    μ * n + α / (2 * V) * (n:ℝ)^2 +
      V * (c * min ((ρ-l)^2) ((ρ-r)^2) - pv g.reference α μ) ≤ -w.payoff g.φ 0 := by
  let V := (L+g.r)^d
  let ρ := (n:ℝ) / V
  have hr := zero_le_one.trans g.short.one_le
  have hp : 0 < V := by unfold V; positivity
  have had := reference_domain (strict_trials g) ref
  have hb : g.reference ρ ≤ ((-w.payoff g.φ 0 / V : ℝ) : EReal) := dual_bound lim hL w
  have hs : g.reference ρ < ⊤ := hb.trans_lt (EReal.coe_lt_top _)
  rw [← had.coe_toReal hs,EReal.coe_le_coe_iff] at hb
  have hw := hq ρ
  rw [had.Wv_coe _ _ hs,EReal.coe_le_coe_iff,sq_abs,sq_abs] at hw
  have hd : μ * ρ + α/2 * ρ^2 +
      (c * min ((ρ-l)^2) ((ρ-r)^2) - pv g.reference α μ) ≤ -w.payoff g.φ 0 / V := by
    linarith
  refine le_trans (le_of_eq ?_) ((le_div_iff₀' hp).mp hd)
  dsimp only [ρ,V]
  field_simp

end Canonical
namespace Wide

def pay (r ρ : ℝ) := min ρ ((ρ-r)^2)

lemma pay_nn {ρ : ℝ} (hρ : 0 ≤ ρ) (r : ℝ) : 0 ≤ pay r ρ := le_min hρ (sq_nonneg _)

lemma penalty_scalar {ρ e : ℝ} (hα : 0 < α) (hμ : μ < 0)
    (hρ : 0 ≤ ρ) (he : 0 ≤ e) (hc : 0 < c)
    (h : μ*ρ + α/2 * ρ^2 + c * min (ρ^2) ((ρ-r)^2) ≤ e) :
    μ*ρ + α/2 * ρ^2 + min (-μ/2) (c * min 1 (-μ/α)) * pay r ρ ≤ e := by
  let a := min 1 (-μ/α)
  have ha : 0 < a := lt_min one_pos (div_pos (neg_pos.mpr hμ) hα)
  have hp := pay_nn hρ r
  rcases le_total ρ a with hsmall|hlarge
  · have h1 : α * ρ ≤ -μ := (le_div_iff₀' hα).mp (hsmall.trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_right (min_le_left (-μ/2) (c*a)) hp
    have h3 := mul_le_mul_of_nonneg_left (show pay r ρ ≤ ρ from min_le_left _ _)
      (show 0 ≤ -μ/2 by linarith)
    change μ*ρ + α/2 * ρ^2 + min (-μ/2) (c*a) * pay r ρ ≤ e
    linarith [mul_le_mul_of_nonneg_right h1 hρ]
  · have hl : a * pay r ρ ≤ min (ρ^2) ((ρ-r)^2) := by
      refine le_min ?_ ?_
      · rw [sq]
        exact mul_le_mul hlarge (min_le_left _ _) hp hρ
      · exact (mul_le_of_le_one_left hp (show a ≤ 1 from min_le_left _ _)).trans (min_le_right _ _)
    refine le_trans ?_ h
    refine add_le_add le_rfl ?_
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hl hc.le)

end Wide
end QuantumVDW
