module

public import QuantumVDW.SharpMoments

/-!
# Local interaction rows at a sharp cut
## version 0.10 — 20261226. The interaction oscillation is charged to the occupancy of the outer cell. The exact short force remains in the diagonal term.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Kac Slice Glue Packing

variable {d n : ℕ} {g : Gas d} {ψ : Sector g n} {U : Set (Pt d)}
  {α γ h : ℝ} {v : Pt d → ℝ}

lemma two_symm (he : ∀ y, v (-y) = v y) (ψ : Sector g n) (h : ℝ) (b c : Site d) :
    two ψ v h b c = two ψ v h c b := by
  have he' (x : Position d n) : links v h b c x = links v h c b x := by
    unfold links
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have h1 : v (x j - x i) = v (x i - x j) := by rw [← neg_sub,he]
    simp only [pairValue,h1,ne_comm (a := j)]
  unfold two
  rw [funext he']

lemma short_nonpos (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    {x : Position d n} (hx : separated x) (h : ℝ) (b c : Site d) :
    links g.φ h b c x ≤ 0 := by
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  unfold pairValue
  split
  next hij => exact neg_nonpos.mpr (hr _ (hx i j hij))
  next => exact le_rfl

lemma short_diagonal (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    (hp : g.normalized U ψ) (h : ℝ) (b c : Site d) :
    two ψ g.φ h b c ≤ if b = c then two ψ g.φ h b b else 0 := by
  by_cases hb : b = c
  · simp [hb]
  rw [ite_eq_right hb]
  unfold two meanPotential
  refine Finset.sum_nonpos fun σ _ => integral_nonpos_of_ae ?_
  filter_upwards [hp.2.1 σ] with x hx
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  exact mul_nonpos_of_nonpos_of_nonneg (short_nonpos hr (hx h0).1 _ _ _) (sq_nonneg _)

lemma links_short (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h)
    (x : Position d n) (b k : Site d) :
    links (g.potential α γ) h b (b+k) x - links g.φ h b (b+k) x ≤
      highFactor g α γ h k * (number h b x * number h (b+k) x) := by
  unfold links
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ _i ∈ occupants h b x, ∑ _j ∈ occupants h (b+k) x, highFactor g α γ h k := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun j hj => ?_
          unfold pairValue
          split
          next =>
            have hband : γ • (x i - x j) ∈ band (γ*h) (-k) := by
              intro l
              obtain ⟨hl,hu⟩ := mem_selected.mp hi l (mem_univ _)
              have hc := mem_selected.mp hj l (mem_univ _)
              simp only [Pi.add_apply,Int.cast_add,mem_Ico] at hc
              simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.neg_apply,Int.cast_neg]
              have he : |x i l - x j l - h*(-(k l:ℝ))| ≤ 2*h :=
                abs_le.mpr ⟨by linarith [hc.2],by linarith [hc.1]⟩
              rw [mul_assoc,← mul_sub,abs_mul,abs_of_pos hg]
              exact (mul_le_mul_of_nonneg_left he hg.le).trans_eq (by ring)
            have he := mul_le_mul_of_nonneg_left (edge_compare g.long hband).2
              (by positivity : 0 ≤ α*γ^d)
            have hw : highFactor g α γ h k = α * γ^d * edge true g.J (γ*h) (-k) := by
              rw [highFactor,weight,mul_pow]
              field_simp
            rw [hw,Gas.potential]
            linarith
          next =>
            rw [sub_self]
            exact (factors g ha hg hh k).1.trans (factors g ha hg hh k).2
    _ = _ := by simp only [number,Finset.sum_const,nsmul_eq_mul]; ring

lemma row_point (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h)
    {x : Position d n} (hx : separated x) (b c : Site d) :
    links (g.potential α γ) h b c x - links g.φ h b c x ≤
      linkFactor g α γ h (c-b)/2 * (number h b x ^ 2 + number h c x ^ 2 -
        (number h b x - number h c x)^2) +
        spread g α γ h (c-b) * cellCount d h * number h b x := by
  have hu := links_short (g := g) ha hg hh x b (c-b)
  rw [add_sub_cancel] at hu
  refine hu.trans ?_
  have hf := (factors g ha hg hh (c-b)).2
  have hs := mul_le_mul_of_nonneg_left (number_cap hh c hx)
    (mul_nonneg (sub_nonneg.mpr hf) (show 0 ≤ number h b x from Nat.cast_nonneg _))
  unfold spread
  linarith

end QuantumVDW.Corridor
