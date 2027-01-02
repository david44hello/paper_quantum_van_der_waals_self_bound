module

public import QuantumVDW.LowerTrial

/-!
# Two limits for a canonical trial
## version 0.10 — 20261226. First the large box fills space. Only afterwards does the interaction range grow at fixed cell size.
-/

@[expose] public section
open MeasureTheory Filter Set Topology
noncomputable section
namespace QuantumVDW.Kac

variable {d n m k : ℕ} {g : Gas d} {α γ L h : ℝ}

lemma bulk_fraction (m d : ℕ) :
    Tendsto (fun k : ℕ => ((k:ℝ) / (↑(k+2*m) : ℝ)) ^ d) atTop (𝓝 1) := by
  have ht : Tendsto (fun k : ℕ => (1:ℝ) + ((2*m : ℕ):ℝ) / k) atTop (𝓝 (1+0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hu := (ht.inv₀ (by norm_num)).pow d
  rw [add_zero,inv_one,one_pow] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  congr 1
  rw [Nat.cast_add]
  field_simp

def gain (d n : ℕ) (J : Pt d → ℝ) (α γ h t : ℝ) :=
  α / 2 * (t * total false J (γ*h) * ((n:ℝ) / h^d)^2 - (n:ℝ) / h^d * (γ^d * J 0))

theorem pressure_lower (lim : Published.ThermalLimit g) (hα : 0 ≤ α) (hg : 0 < γ)
    (hL : 0 < L) (h1 : γ * (L + g.r) ≤ 1)
    (w : Canonical g (cube d L) n) (μ : ℝ) :
    w.payoff g.φ μ / (L + g.r)^d + gain d n g.J α γ (L+g.r) 1 ≤ g.p α γ μ := by
  let H := L + g.r
  have hH : 0 < H := (zero_lt_one.trans_le g.short.one_le).trans_le (le_add_of_nonneg_left hL.le)
  obtain ⟨m,hm⟩ := exists_nat_ge (4 / (γ*H) + 1)
  let t := fun k : ℕ => (↑(k+2*m) : ℝ)
  have ht : Tendsto t atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (2*m))
  have hb := ((gas_pressures lim α hg).2 μ).comp (ht.atTop_mul_const hH)
  have hc : Continuous (fun u => w.payoff g.φ μ / H^d + gain d n g.J α γ H u) := by
    unfold gain
    fun_prop
  refine le_of_tendsto_of_tendsto (hc.continuousAt.tendsto.comp (bulk_fraction m d)) hb ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have htk : 0 < t k := by unfold t; positivity
  change w.payoff g.φ μ / H^d + gain d n g.J α γ H ((k / t k)^d) ≤
    g.tot (g.potential α γ) μ (t k * H) / (t k * H)^d
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (lower_grid lim hα hg hL h1 hm w μ hk)
  unfold rebate gain
  change _ = (t k)^d * w.payoff g.φ μ + α *
    (((k:ℝ)^d * total false g.J (γ * H) * (n:ℝ)^2 / H^d -
      (t k)^d * n * (γ^d * g.J 0)) / 2)
  rw [div_pow (k:ℝ) (t k), mul_pow (t k) H]
  field_simp

lemma gain_limit (g : Gas d) (α : ℝ) (n : ℕ) (hh : 0 < h) :
    Tendsto (fun γ => gain d n g.J α γ h 1) (𝓝[>] (0:ℝ))
      (𝓝 (α / 2 * ((n:ℝ) / h^d)^2)) := by
  have ht : Tendsto (fun γ : ℝ => γ*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (show Tendsto (fun γ : ℝ => γ*h) (𝓝 0) (𝓝 (0*h)) from tendsto_id.mul_const h))
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact mul_pos hγ hh
  have hj : Tendsto (fun γ => total false g.J (γ*h)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa only [g.unit_mass,Function.comp_def,total] using (step_limit g.long false).comp ht
  have hz := ((show Tendsto (fun γ : ℝ => γ) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds).pow d).mul_const (g.J 0)
  have hd : d ≠ 0 := by have := g.dim; omega
  simpa only [gain,one_mul,zero_pow hd,zero_mul,mul_zero,sub_zero] using
    (((hj.mul_const (((n:ℝ)/h^d)^2)).sub (hz.const_mul ((n:ℝ)/h^d))).const_mul (α/2))

theorem trial_eventually (lim : Published.ThermalLimit g) (hα : 0 ≤ α) (hL : 0 < L)
    (w : Canonical g (cube d L) n) (μ : ℝ) {e : ℝ}
    (he : e < w.payoff g.φ μ / (L+g.r)^d + α / 2 * ((n:ℝ) / (L+g.r)^d)^2) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), e < g.p α γ μ := by
  have hh : 0 < L+g.r := (zero_lt_one.trans_le g.short.one_le).trans_le (le_add_of_nonneg_left hL.le)
  have h := (gain_limit g α n hh).const_add (w.payoff g.φ μ / (L+g.r)^d)
  filter_upwards [h.eventually_const_lt he,Ioo_mem_nhdsGT (one_div_pos.mpr hh)] with γ hγ hg
  exact hγ.trans_le (pressure_lower lim hα hg.1 hL ((lt_div_iff₀ hh).mp hg.2).le w μ)

end QuantumVDW.Kac
