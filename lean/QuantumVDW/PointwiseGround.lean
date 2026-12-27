module

public import QuantumVDW.UpperGrid

/-!
# The pressure limit from the grid estimate
## version 0.10 — 20261226. The grid argument gives the upper bound unconditionally at zero temperature.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {α γ h : ℝ}

lemma Admissible.strength_le {a : ℝ → EReal} {R : ℝ} (ha : Admissible a R) (μ α β : ℝ) :
    pv a β μ - pv a α μ ≤ |β-α| / 2 * R^2 := by
  obtain ⟨ρ,hρ⟩ := ha.exists_mx β μ
  have hi := ha.mem_Icc hρ.1
  have he := ha.le_pv α μ hρ.1
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi.1 hi.2 2) (abs_nonneg (β-α))
  have hc := mul_le_mul_of_nonneg_right (le_abs_self (β-α)) (sq_nonneg ρ)
  rw [ha.pv_eq hρ]
  linarith

lemma Admissible.continuous_strength {a : ℝ → EReal} {R : ℝ}
    (ha : Admissible a R) (μ : ℝ) : Continuous (fun β => pv a β μ) := by
  rw [continuous_iff_continuousAt]
  intro α
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun β => |β-α| / 2 * R^2) (𝓝 α) (𝓝 0) := by
    simpa using (((show Tendsto (fun β : ℝ => β) (𝓝 α) (𝓝 α) from tendsto_id).sub_const α).abs.div_const 2).mul_const (R^2)
  refine squeeze_zero (fun _ => dist_nonneg) (fun β => ?_) h
  rw [Real.dist_eq,abs_le]
  have hh := ha.strength_le μ β α
  rw [abs_sub_comm] at hh
  exact ⟨by linarith,ha.strength_le μ α β⟩

namespace Kac

lemma total_limit (g : Gas d) (hh : 0 < h) :
    Tendsto (fun γ => total true g.J (γ*h)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have ht : Tendsto (fun γ : ℝ => γ*h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
        (show Tendsto (fun γ : ℝ => γ*h) (𝓝 0) (𝓝 (0*h)) from tendsto_id.mul_const h))
    · filter_upwards [self_mem_nhdsWithin] with γ hγ
      exact mul_pos hγ hh
  simpa only [g.unit_mass,Function.comp_def,total] using (step_limit g.long true).comp ht

theorem upper_of_grid (ref : Published.ThermalReference g) (grid : UpperGrid g) :
    PointwiseUpper g := by
  intro α hα μ e he
  obtain ⟨E,hE,hp⟩ := grid
  let A := fun h => room d g.r h / h^d
  have hA : Tendsto A atTop (𝓝 1) := by
    simpa only [A,room,add_assoc] using Canonical.corridor_ratio d (3+g.r)
  have hc := (reference_domain (strict_trials g) ref).continuous_strength μ
  have hv : Tendsto (fun h => pv g.reference (α * A h) μ * A h + E h) atTop
      (𝓝 (pv g.reference α μ)) := by
    have hα' := hA.const_mul α
    rw [mul_one] at hα'
    simpa only [Function.comp_def,mul_one,add_zero] using
      (((hc.continuousAt.tendsto.comp hα').mul hA).add hE)
  obtain ⟨h,h1,hh⟩ := ((hv.eventually_lt_const he).and (eventually_ge_atTop g.r)).exists
  have h0 := (zero_lt_one.trans_le g.short.one_le).trans_le hh
  have ht : Tendsto (fun γ => adjusted g α γ h) (𝓝[>] (0:ℝ)) (𝓝 (α*A h)) := by
    simpa only [adjusted,mul_one,A] using ((total_limit g h0).const_mul α).mul_const (A h)
  have hu : Tendsto (fun γ => upperValue g α γ h μ + E h) (𝓝[>] (0:ℝ))
      (𝓝 (pv g.reference (α * A h) μ * A h + E h)) :=
    ((hc.continuousAt.tendsto.comp ht).mul_const (A h)).add_const (E h)
  filter_upwards [hu.eventually_lt_const h1, Ioo_mem_nhdsGT (one_div_pos.mpr h0)] with γ hγ hg
  exact lt_of_le_of_lt (hp h hh α hα γ hg.1 ((lt_div_iff₀ h0).mp hg.2).le μ) hγ

end Kac

theorem ground_pointwise (hT : g.T = 0) : PointwiseLP g := by
  have ref : Published.ThermalReference g := fun h => False.elim (hT.not_gt h)
  have lim : Published.ThermalLimit g := fun h => False.elim (hT.not_gt h)
  exact pointwise_of_upper lim ref (Kac.upper_of_grid ref (Kac.ground_grid hT))

theorem ground_local_uniform (hT : g.T = 0) : LocalApproximation g.reference g.p :=
  local_approximation (fun h => False.elim (hT.not_gt h)) (fun h => False.elim (hT.not_gt h))
    (ground_pointwise hT)

end QuantumVDW
