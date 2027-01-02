module

public import QuantumVDW.SectorEntropy
public import QuantumVDW.Assembly

/-!
# Approximating the reference pressure with fixed particle numbers
## version 0.10 — 20261226. Both the corridor and the entropy of the particle count have negligible cost per unit volume.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Canonical

variable {d n : ℕ} {g : Gas d} {D : Set (Pt d)}

def scale (d : ℕ) := ((d:ℝ)+3)^d + 1

lemma scale_pos (d : ℕ) : 0 < scale d := by unfold scale; positivity

lemma sectors_le {L : ℝ} (hL : 1 ≤ L) :
    (packingCount d L : ℝ) + 1 ≤ scale d * L^d := by
  unfold scale
  rw [add_mul,one_mul]
  exact add_le_add (Packing.packingCount_le hL) (one_le_pow₀ hL)

lemma entropy_per_volume (hd : 0 < d) :
    Tendsto (fun L : ℝ => Real.log (scale d * L^d) / L^d) atTop (𝓝 0) := by
  have ht : Tendsto (fun L : ℝ => scale d * L^d) atTop atTop :=
    (tendsto_pow_atTop hd.ne').const_mul_atTop (scale_pos d)
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).mul_const (scale d)
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  have := scale_pos d
  simp only [Function.comp_apply,id]
  field_simp

lemma corridor_ratio (d : ℕ) (R : ℝ) :
    Tendsto (fun L : ℝ => (L+R)^d / L^d) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => 1 + R/L) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  have ht := h.pow d
  rw [add_zero,one_pow] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [← div_pow,add_div,div_self hL.ne']

theorem sufficiently_good (lim : Published.ThermalLimit g) (μ : ℝ) {e : ℝ}
    (he : e < g.pressure g.φ μ) :
    ∃ L > 0, ∃ n, ∃ w : Canonical g (cube d L) n, e < w.payoff g.φ μ / (L+g.r)^d := by
  have reg := regular_of_join lim g.short (join_waves g g.short)
  have hlim : Tendsto (fun L : ℝ => e * ((L+g.r)^d / L^d) +
      g.T * (Real.log (scale d * L^d) / L^d)) atTop (𝓝 e) := by
    have hd : 0 < d := lt_of_lt_of_le (by decide) g.dim
    simpa using ((corridor_ratio d g.r).const_mul e).add ((entropy_per_volume hd).const_mul g.T)
  by_contra! h
  apply he.not_ge
  refine le_of_tendsto_of_tendsto (reg.2 μ) hlim ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with L hL
  have hp := zero_lt_one.trans_le hL
  have hr := zero_le_one.trans g.short.one_le
  have hb (n) (w : Canonical g (cube d L) n) : w.payoff g.φ μ ≤ e * (L+g.r)^d :=
    (div_le_iff₀ (by positivity)).mp (h L hp n w)
  rw [Gas.boxPressure,← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right (csSup_le
    (show (payoffs g g.φ μ L).Nonempty from ⟨0,zero_mem_payoffs g g.φ μ L⟩) ?_) (by positivity)
  rintro _ ⟨w,rfl⟩
  exact w.grand_upper _ _ _ hb (sectors_le hL)

lemma change_mu (w : Canonical g D n) (v : Pt d → ℝ) (μ ν : ℝ) :
    w.payoff v (μ+ν) = w.payoff v μ + ν*n := by
  have he : ν*n = ∑ i, w.p i * (ν*n) := by rw [← Finset.sum_mul,w.trace,one_mul]
  rw [he,payoff,payoff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end QuantumVDW.Canonical
