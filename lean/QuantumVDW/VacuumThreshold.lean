module

public import QuantumVDW.WideEnergy
public import QuantumVDW.PointwiseGround

/-!
# The vacuum threshold and the limiting energy per particle
## version 0.10 — 20261226. A relative error is uniform in particle number even when the volume of the ambient cube tends to infinity.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW
variable {d : ℕ} {g : Gas d} {α γ μ r h : ℝ}

namespace Wide

def ratio (g : Gas d) (h : ℝ) := vol g h / (h*h)^d

lemma ratio_limit (g : Gas d) : Tendsto (ratio g) atTop (𝓝 1) := by
  have h1 : Tendsto (fun h : ℝ => (1:ℝ)/h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h2 : Tendsto (fun h : ℝ => (2+g.r)/h^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have ht := ((h1.const_add 1).add h2).pow d
  rw [add_zero,add_zero,one_pow] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with h hh
  rw [ratio,vol,← div_pow,side]
  congr 1
  field_simp
  ring

def limitingError (g : Gas d) (α B h : ℝ) :=
  α / 2 * |ratio g h - 1| * closePacking d + g.K * (d * (3 * B ^ 2) / h^2)

lemma small_error (g : Gas d) (α B : ℝ) :
    Tendsto (limitingError g α B) atTop (𝓝 0) := by
  have h1 := ((((ratio_limit g).sub_const 1).abs).const_mul (α/2)).mul_const (closePacking d)
  have h2 : Tendsto (fun h : ℝ => d * (3 * B^2) / h^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  unfold limitingError
  simpa only [sub_self,abs_zero,mul_zero,zero_mul,add_zero] using
    h1.add (h2.const_mul g.K)

lemma error_limit (g : Gas d) (α B : ℝ) (hh : 0 < h) :
    Tendsto (error g α B h) (𝓝[>] (0:ℝ)) (𝓝 (limitingError g α B h)) := by
  have h1 := Kac.total_limit g (mul_pos hh hh)
  have ht := (((((h1.mul_const (ratio g h)).sub_const 1).abs).const_mul (α/2)).mul_const
    (closePacking d)).add_const (g.K * (d * (3 * B^2) / h^2))
  unfold error
  simpa only [limitingError,loss,factor,ratio,one_mul,mul_assoc] using ht

theorem simultaneous_lower (data : SelfBoundData g α μ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ n : ℕ, (μ - ε) * n ≤ g.E α γ n := by
  obtain ⟨B,hB,hb⟩ := GridCut.exists_window_bound
  obtain ⟨h,he,hh⟩ := (((small_error g α B).eventually_lt_const hε).and
    (eventually_ge_atTop 1)).exists
  have hh0 := zero_lt_one.trans_le hh
  have hc := (error_limit g α B hh0).eventually_lt_const he
  filter_upwards [hc,Ioo_mem_nhdsGT (one_div_pos.mpr (mul_pos hh0 hh0))] with γ hγ hg n
  have h1 : γ*h*h ≤ 1 := by rw [mul_assoc]; exact ((lt_div_iff₀ (by positivity)).mp hg.2).le
  exact (mul_le_mul_of_nonneg_right (sub_le_sub_left hγ.le μ) (Nat.cast_nonneg n)).trans
    (bottom_energy data hg.1 hh h1 hB (fun t => hb t h) n)

end Wide

theorem vacuum_right_positive (data : SelfBoundData g α μ r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ γ in 𝓝[>] (0:ℝ), 0 < g.p α γ (μ+ε) := by
  have had := ground_reference g data.temp
  have hk := data.nondegenerate.toKinkWith
  have hr := (scalarBasic _ _ had _ _ _ _ hk).2.1
  have h0 := ratio_pressure_zero had (show MinimumRatio g.reference α μ from data.minimum)
  have hb := Endpoints.pv_shift_ge had (Endpoints.mx_of_kink had hk).2 ε
  have hpos : 0 < pv g.reference α (μ+ε) := by linarith [mul_pos hε hr]
  exact (ground_pointwise data.temp α data.strength _).eventually_const_lt hpos

/-- Theorem 1.3(c), including the location and sign of the chemical potential
and the exact zero-pressure interval of part (a). -/
theorem theorem_1_3c (data : SelfBoundData g α μ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ z : ℝ, |z - μ| ≤ ε ∧ z < 0 ∧
        (∀ x : ℝ, g.p α γ x = 0 ↔ x ≤ z) ∧
        (∀ n : ℕ, z * n ≤ g.E α γ n) ∧
        Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) := by
  let η := min ε (-μ/2)
  have hη : 0 < η := lt_min hε (by linarith [data.negative])
  have he := (Wide.simultaneous_lower data hε).and (vacuum_right_positive data hη)
  obtain ⟨t,ht,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < t at ht
  refine ⟨t/2,by positivity,fun γ hγ hg => ?_⟩
  obtain ⟨hl,hu⟩ := hsub (show γ ∈ Ioo 0 t from ⟨hγ,by linarith⟩)
  obtain ⟨z,hb,ht,heq⟩ := ground_threshold g data.temp α hγ
  have h1 : μ - ε ≤ z := (heq _).mp ((vacuum_edge (strict_trials g) data.temp α hγ _).mpr hl)
  have h2 : z < μ + η := lt_of_not_ge fun h => hu.ne' ((heq _).mpr h)
  have h3 : η ≤ ε := min_le_left _ _
  have h4 : η ≤ -μ/2 := min_le_right _ _
  exact ⟨z,abs_le.mpr ⟨by linarith,by linarith⟩,by linarith [data.negative],heq,hb,ht⟩

end QuantumVDW
