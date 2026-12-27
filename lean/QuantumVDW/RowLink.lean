module

public import QuantumVDW.CellLinks

/-!
# Cell-pair estimate after averaging in a wave
## version 0.10 — 20261226. The quadratic difference remains inside the expectation. This retains the cost even when the occupations are correlated.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Kac Slice Glue Packing
variable {d n : ℕ} {g : Gas d} {ψ : Sector g n} {U : Set (Pt d)}
  {α γ h : ℝ} {v : Pt d → ℝ} {R : ℝ}

lemma int_sub {f g : Position d n → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x - g x) := hf.sub hg

lemma row_link (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h) (hp : g.normalized U ψ) (b c : Site d) :
    two ψ (g.potential α γ) h b c ≤ (if b = c then two ψ g.φ h b b else 0) +
      linkFactor g α γ h (c-b)/2 * (second ψ h b + second ψ h c - diff ψ h b c) +
      spread g α γ h (c-b) * cellCount d h * population ψ h b := by
  let a := linkFactor g α γ h (c-b)/2
  let f := spread g α γ h (c-b)*cellCount d h
  have hc : Core ψ := fun σ => (hp.2.1 σ).mono fun _ hx hn => (hx hn).1
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  have he σ :
      (∫ x, links (g.potential α γ) h b c x * ‖ψ.val σ x‖^2) -
      (∫ x, links g.φ h b c x * ‖ψ.val σ x‖^2) ≤
      a * (((∫ x, number h b x ^ 2 * ‖ψ.val σ x‖^2) +
        (∫ x, number h c x ^ 2 * ‖ψ.val σ x‖^2)) -
        (∫ x, (number h b x - number h c x)^2 * ‖ψ.val σ x‖^2)) +
      f * ∫ x, number h b x * ‖ψ.val σ x‖^2 := by
    have h1 := links_int hv hc h b c σ
    have h2 := links_int g.short hc h b c σ
    have h3 := second_int ψ h b σ
    have h4 := second_int ψ h c σ
    have h5 := diff_int ψ h b c σ
    have h6 := Tensor.integrable_bm ψ (number_bm h b) σ
    have h7 := (int_sub (int_add h3 h4) h5).const_mul a
    have h8 := h6.const_mul f
    rw [← integral_sub h1 h2, ← integral_add h3 h4,← integral_sub (int_add h3 h4) h5,
      ← integral_const_mul,← integral_const_mul,← integral_add h7 h8]
    refine integral_mono_ae (h1.sub h2) (h7.add h8) ?_
    filter_upwards [hc σ] with x hx
    by_cases h0 : ψ.val σ x = 0
    · simp [h0]
    dsimp only [a,f]
    linarith [mul_le_mul_of_nonneg_right (row_point (g := g) ha hg hh (hx h0) b c) (sq_nonneg ‖ψ.val σ x‖)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun σ _ => he σ
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hs
  have hu := short_diagonal hr hp h b c
  unfold a f at hs
  simp only [two,second,variance,diff,meanPotential,sub_zero,population] at hu ⊢
  linarith

lemma sharp_disjoint (hh : 0 < h) (hv : IsShortForce v R) (hp : Core ψ)
    (x : ℝ) {D T : Finset (Site d)} (hd : Disjoint D T) :
    sharp g v x ψ (region h (D ∪ T)) = sharp g v x ψ (region h D) +
      (∑ b ∈ T, one g x h ψ b) + (∑ b ∈ T, ∑ c ∈ T, two ψ v h b c) / 2 +
      ∑ b ∈ T, ∑ c ∈ D, two ψ v h b c := by
  have he : (∑ b ∈ D, ∑ c ∈ T, two ψ v h b c) = ∑ b ∈ T, ∑ c ∈ D, two ψ v h b c := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      two_symm hv.even _ _ _ _
  rw [sharp_eq hh hv hp,sharp_eq hh hv hp]
  simp only [Finset.sum_union hd,Finset.sum_add_distrib,he]
  ring

end QuantumVDW.Corridor
