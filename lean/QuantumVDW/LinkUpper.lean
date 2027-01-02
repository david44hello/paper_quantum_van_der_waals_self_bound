module

public import QuantumVDW.CellMoments

/-!
# Same-copy attraction in the repulsive reference gas
## version 0.10 — 20261226. The exact pair term is bounded from above by the lower block envelope plus the oscillation of the kernel and the occupation variances.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Kac Corridor Packing Slice
variable {d n : ℕ} {g : Gas d} {h γ α : ℝ} {ψ : Sector g n} {D : Set (Pt d)}

def highFactor (g : Gas d) (α γ h : ℝ) (k : Site d) :=
  α * (weight true g.J (γ*h) (-k) / h^d)

def spread (g : Gas d) (α γ h : ℝ) (k : Site d) :=
  highFactor g α γ h k - linkFactor g α γ h k

lemma factors (g : Gas d) (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h) (k : Site d) :
    0 ≤ linkFactor g α γ h k ∧ linkFactor g α γ h k ≤ highFactor g α γ h k := by
  have hd := mul_pos hg hh
  obtain ⟨x,hx⟩ := band_nonempty hd (-k)
  have hj := edge_compare g.long hx
  refine ⟨mul_nonneg ha.le (div_nonneg (weight_nonneg g.long hd _ _) (by positivity)),?_⟩
  unfold linkFactor highFactor weight
  gcongr
  exact hj.1.trans hj.2

lemma point_pair (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h) {x : Position d n} (hx : separated x)
    (b k : Site d) {i j : Fin n} (hi : i ∈ occupants h b x) (hj : j ∈ occupants h (b+k) x) :
    pairValue (g.potential α γ) x i j ≤ highFactor g α γ h k := by
  have hf := factors g ha hg hh k
  rw [pairValue]
  split
  next hn =>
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
    linarith [hr _ (hx i j hn)]
  next => exact hf.1.trans hf.2

lemma links_upper (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h) {x : Position d n} (hx : separated x)
    (b k : Site d) :
    links (g.potential α γ) h b (b+k) x ≤
      highFactor g α γ h k * (number h b x * number h (b+k) x) := by
  calc _ ≤ ∑ _i ∈ occupants h b x, ∑ _j ∈ occupants h (b+k) x, highFactor g α γ h k :=
        Finset.sum_le_sum fun _ hi => Finset.sum_le_sum fun _ hj => point_pair hr ha hg hh hx b k hi hj
    _ = _ := by simp only [number,Finset.sum_const,nsmul_eq_mul]; ring

lemma quadratic_link {a A x y M ρ : ℝ} (ha : 0 ≤ a) (hA : a ≤ A)
    (hx : x ∈ Icc 0 M) (hy : y ∈ Icc 0 M) :
    A * (x*y) ≤ (a*ρ*x + a*ρ*y + (a/2*(x-ρ)^2 + a/2*(y-ρ)^2)) +
      ((A-a)*M^2 - a*ρ^2) := by
  have h := mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hA),
    mul_nonneg ha (sq_nonneg (x-y))]

lemma two_upper (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h) (hp : g.normalized D ψ)
    (ρ : ℝ) (b k : Site d) :
    two ψ (g.potential α γ) h b (b+k) ≤
      linkFactor g α γ h k * (ρ * (population ψ h b + population ψ h (b+k)) - ρ^2) +
      linkFactor g α γ h k / 2 * (variance ψ h ρ b + variance ψ h ρ (b+k)) +
      spread g α γ h k * cellCount d h ^ 2 := by
  let a := linkFactor g α γ h k
  let A := highFactor g α γ h k
  let M := cellCount d h
  let L := (A-a)*M^2 - a*ρ^2
  have hn : Core ψ := fun σ => (hp.2.1 σ).mono fun _ hx hy => (hx hy).1
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  have hz (σ) (c : Site d) : Integrable (fun x => number h c x * ‖ψ.val σ x‖^2) :=
    Tensor.integrable_bm ψ (number_bm _ _) σ
  have hq (σ) (c : Site d) := var_int ψ h ρ c σ
  let n1 := fun c σ x => a*ρ * (number h c x * ‖ψ.val σ x‖^2)
  let n2 := fun c σ x => a/2 * ((number h c x - ρ)^2 * ‖ψ.val σ x‖^2)
  have hn1 σ c : Integrable (n1 c σ) := (hz σ c).const_mul _
  have hn2 σ c : Integrable (n2 c σ) := (hq σ c).const_mul _
  have he (σ) :
      (∫ x, links (g.potential α γ) h b (b+k) x * ‖ψ.val σ x‖^2) ≤
      ((∫ x, n1 b σ x) + (∫ x, n1 (b+k) σ x) +
       ((∫ x, n2 b σ x) + (∫ x, n2 (b+k) σ x))) + L * ∫ x, ‖ψ.val σ x‖^2 := by
    have h1 : Integrable fun x => n1 b σ x + n1 (b+k) σ x :=
      (hn1 σ _).add (hn1 σ _)
    have h2 : Integrable fun x => n2 b σ x + n2 (b+k) σ x :=
      (hn2 σ _).add (hn2 σ _)
    have h3 : Integrable fun x => n1 b σ x + n1 (b+k) σ x + (n2 b σ x + n2 (b+k) σ x) :=
      h1.add h2
    have h4 := (integrable_norm_sq ψ σ).const_mul L
    rw [← integral_add (hn1 σ _) (hn1 σ _),← integral_add (hn2 σ _) (hn2 σ _),
      ← integral_add h1 h2,← integral_const_mul,← integral_add h3 h4]
    refine integral_mono_ae (links_int hv hn _ _ _ σ) (h3.add h4) ?_
    filter_upwards [hn σ] with x hx
    by_cases h0 : ψ.val σ x = 0
    · simp [n1,n2,h0]
    obtain ⟨hf,hl⟩ := factors g ha hg hh k
    have hc c : number h c x ∈ Icc 0 M := ⟨Nat.cast_nonneg _,number_cap hh c (hx h0)⟩
    have hi := (links_upper hr ha hg hh (hx h0) b k).trans
      (quadratic_link (ρ := ρ) hf hl (hc b) (hc (b+k)))
    dsimp only [n1,n2,L,M,a,A]
    linarith [mul_le_mul_of_nonneg_right hi (sq_nonneg ‖ψ.val σ x‖)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => he σ)
  simp only [n1,n2,integral_const_mul,Finset.sum_add_distrib,← Finset.mul_sum,
    show (∑ σ, ∫ x, ‖ψ.val σ x‖^2) = 1 from hp.1,mul_one] at hs
  unfold two population variance meanPotential spread
  unfold L A a M at hs
  linarith

end QuantumVDW.Glue
