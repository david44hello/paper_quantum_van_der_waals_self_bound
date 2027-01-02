module

public import QuantumVDW.FiniteEnergy
public import QuantumVDW.LargeClusters

/-!
# The lower surface estimate at any bounded scaled mass
## version 0.10 — 20261226. Fix an arbitrary upper bound b on γᵈN before choosing the constants and the inverse range.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {α μ r : ℝ}

theorem finite_mass_gap (data : SelfBoundData g α μ r) {b : ℝ} (hb : 0 < b) :
    ∃ c > 0, ∀ᶠ γ in 𝓝[>] (0:ℝ), ∀ n : ℕ, γ^d * n ≤ b → (μ + c) * n ≤ g.E α γ n := by
  obtain ⟨τ,hτ,hu,ha⟩ := Wide.gain_exists data hb
  let c := τ * (-μ) / 4
  have hc : 0 < c := div_pos (mul_pos hτ (neg_pos.mpr data.negative)) (by norm_num)
  obtain ⟨B,hB,hder⟩ := GridCut.exists_window_bound
  obtain ⟨h,he,hh⟩ := (((Wide.small_error g α B).eventually_lt_const hc).and
    (eventually_ge_atTop 1)).exists
  have h0 := zero_lt_one.trans_le hh
  have hc' := (Wide.error_limit g α B h0).eventually_lt_const he
  refine ⟨c,hc,?_⟩
  filter_upwards [hc',ha h h0,self_mem_nhdsWithin] with γ hh' hg hγ n hn
  have h := Wide.finite_bottom data hγ hh hτ.le hu (hg n hn) hB (fun t => hder t h)
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_right (by unfold c at *; linarith) (Nat.cast_nonneg _)

theorem finite_mass_surface (data : SelfBoundData g α μ r) {b : ℝ} (hb : 0 < b) :
    ∃ c > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ z : ℝ, Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) →
        ∀ n : ℕ, γ^d * n ≤ b →
          c * n ≤ g.E α γ n - z * n ∧ c * surfaceScale d γ n ≤ g.E α γ n - z * n := by
  obtain ⟨c,hc,h⟩ := finite_mass_gap data hb
  obtain ⟨t,ht,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < t at ht
  have hc' := half_pos hc
  obtain ⟨γ₁,hγ₁,h1⟩ := theorem_1_3c data _ hc'
  refine ⟨c/2,hc',min (t/2) γ₁,lt_min (by positivity) hγ₁,fun γ hγ hg z hz n hn => ?_⟩
  obtain ⟨h2,h3⟩ := le_min_iff.mp hg
  have he := hsub (show γ ∈ Ioo 0 t from ⟨hγ,by linarith⟩) n hn
  obtain ⟨z',hz',-,-,-,hl⟩ := h1 γ hγ h3
  have hzz := tendsto_nhds_unique hz hl
  have hv : z ≤ μ + c/2 := by linarith [(abs_le.mp hz').2]
  have hs : c/2 * n ≤ g.E α γ n - z * n := by
    linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact ⟨hs, (mul_le_mul_of_nonneg_left (min_le_left _ _) hc'.le).trans hs⟩

/-- It remains to obtain one constant on the tail of unbounded scaled masses. -/
def TailSurface (g : Gas d) (α : ℝ) : Prop :=
  ∃ b > 0, ∃ c > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ z : ℝ, Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) →
      ∀ n : ℕ, 1 ≤ n → b ≤ γ^d * n → c * surfaceScale d γ n ≤ g.E α γ n - z * n

theorem large_of_tail (data : SelfBoundData g α μ r) (tail : TailSurface g α) :
    LargeSurface g α := by
  obtain ⟨b,hb,c,hc,γ₁,hγ₁,h1⟩ := tail
  obtain ⟨c',hc',γ₂,hγ₂,h2⟩ := finite_mass_surface data hb
  intro _ _
  refine ⟨min c c',lt_min hc hc',min γ₁ γ₂,lt_min hγ₁ hγ₂,fun γ hγ hg z hz n hn _ => ?_⟩
  have hs : 0 ≤ surfaceScale d γ n := by unfold surfaceScale; positivity
  rcases le_total b (γ^d * n) with hl|hl
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans
      (h1 γ hγ (le_min_iff.mp hg).1 z hz n hn hl)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs).trans
      (h2 γ hγ (le_min_iff.mp hg).2 z hz n hl).2

end QuantumVDW
