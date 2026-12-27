module

public import QuantumVDW.GridEnergy
public import QuantumVDW.KacBounds

/-!
# Cost of cutting the reference interaction
## version 0.10 — 20261226. The force may have either sign beyond the hard core. Only particles near a cut can contribute.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Kac
open GridCut Packing Slice

variable {d t n : ℕ} {B R h : ℝ} {v : Pt d → ℝ} {g : Gas d}

lemma short_near (hv : FiniteRange v B R) (hR : 1 ≤ R) (hh : R ≤ h)
    {a : Fin n → Cell d t} {x : Position d n} (ha : ∀ i, Fits h (a i) (x i))
    {i j : Fin n} (hne : a i ≠ a j) (hij : v (x i - x j) ≠ 0) :
    i ∈ boundary t h R⁻¹ x := by
  have hh0 := (zero_lt_one.trans_le hR).le.trans hh
  have hx : eucl (x i - x j) < R := lt_of_not_ge fun he => hij (hv.range _ he)
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  have hxy : |x i k - x j k| < R := (abs_le_eucl (x i - x j) k).trans_lt hx
  obtain ⟨h1,h2⟩ := abs_lt.mp hxy
  obtain ⟨hi,hi'⟩ := ha i k
  obtain ⟨hj,hj'⟩ := ha j k
  rcases lt_or_gt_of_ne hk with hlt|hlt
  · have he : ((a i k).val : ℝ) + 1 ≤ (a j k).val := by
      exact_mod_cast (show (a i k).val + 1 ≤ (a j k).val from hlt)
    apply mem_boundary k (a j k)
    rw [div_inv_eq_mul,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right he hh0]
  · have he : ((a j k).val : ℝ) + 1 ≤ (a i k).val := by
      exact_mod_cast (show (a j k).val + 1 ≤ (a i k).val from hlt)
    apply mem_boundary k (a i k)
    rw [div_inv_eq_mul,abs_le]
    constructor <;> linarith [mul_le_mul_of_nonneg_right he hh0]

lemma short_cut (hv : FiniteRange v B R) (hR : 1 ≤ R) (hh : R ≤ h)
    (ht : 1 ≤ t) {x : Position d n} (hx : separated x) (hc : ∀ i, x i ∈ cube d (t*h))
    {a : Fin n → Cell d t} (ha : ∀ i, Fits h (a i) (x i)) :
    -cutPairs v a x ≤ sizeCost d t h R⁻¹ * siteBound d B R := by
  have hR0 := zero_lt_one.trans_le hR
  have hb := card_boundary hx ht hc (inv_pos.mpr hR0) (inv_le_one_of_one_le₀ hR)
    (by simpa using hh : (R⁻¹)⁻¹ ≤ h)
  have hr (i : Fin n) : -(∑ j : Fin n, if i < j ∧ a i ≠ a j then v (x i - x j) else 0) ≤
      if i ∈ boundary t h R⁻¹ x then siteBound d B R else 0 := by
    rw [← Finset.sum_neg_distrib]
    by_cases h : i ∈ boundary t h R⁻¹ x
    · rw [ite_eq_left h]
      refine le_trans ?_ (site_sum_le hv hx i)
      exact Finset.sum_le_sum fun j _ => by
        by_cases hj : i < j ∧ a i ≠ a j
        · rw [ite_eq_left hj,ite_eq_left hj.1]; exact neg_le_abs _
        · rw [ite_eq_right hj,neg_zero]; exact abs_nonneg _
    · rw [ite_eq_right h]
      refine Finset.sum_nonpos fun j _ => ?_
      split_ifs with hj
      · have hz : v (x i - x j) = 0 :=
          Classical.byContradiction fun he => h (short_near hv hR hh ha hj.2 he)
        simp [hz]
      · simp
  unfold cutPairs
  rw [← Finset.sum_neg_distrib]
  refine (Finset.sum_le_sum fun i _ => hr i).trans ?_
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hb (siteBound_nonneg _ _ _)

lemma force_cut (hv : FiniteRange g.φ B g.r) (hh : g.r ≤ h) (ht : 1 ≤ t)
    {α γ : ℝ} (hα : 0 ≤ α) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    {x : Position d n} (hx : separated x) (hc : ∀ i, x i ∈ cube d (t*h))
    {a : Fin n → Cell d t} (ha : ∀ i, Fits h (a i) (x i)) :
    sameBox g.φ a x - interaction (g.potential α γ) x ≤
      sizeCost d t h g.r⁻¹ * siteBound d B g.r +
        α * (total true g.J (γ*h) / (2*h^d) * ∑ b, count a b ^ 2) := by
  have he : g.potential α γ = fun y => g.φ y - α * scaled g.J γ y := by
    ext y; simp only [Gas.potential,scaled,mul_assoc]
  rw [he,interaction_sub_mul,← same_add_cut g.φ a x]
  have h := short_cut hv g.short.one_le hh ht hx hc ha
  linarith [mul_le_mul_of_nonneg_left (upper g.long hg (g.short.one_le.trans hh) h1 ha) hα]

end QuantumVDW.Kac
