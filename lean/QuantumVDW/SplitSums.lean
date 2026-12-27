module

public import Mathlib

/-!
# The row cancellation in the splitting estimate
## version 0.10 — 20261226. The outside cells pay their full local penalty and every quadratic difference inside the outside region. Only a one-sided second moment remains across the cut.
-/

@[expose] public section
noncomputable section
namespace QuantumVDW.Corridor

variable {I : Type*} [DecidableEq I] {D T : Finset I} {a e F V : I → I → ℝ}
  {m u H p z : I → ℝ} {β ε κ : ℝ}

def remainder (H : I → ℝ) (F : I → I → ℝ) (b c : I) :=
  F b c - if b = c then H b else 0

lemma on_diagonal (H : I → ℝ) (F : I → I → ℝ) (T : Finset I) :
    (∑ b ∈ T, ∑ c ∈ T, F b c) =
      (∑ b ∈ T, ∑ c ∈ T, remainder H F b c) + ∑ b ∈ T, H b := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp [remainder,Finset.sum_sub_distrib,hb]

omit [DecidableEq I] in
lemma in_same (ha : ∀ b c, a b c = a c b) (he : ∀ b c, 0 ≤ e b c)
    (hu : ∀ b, 0 ≤ u b)
    (hf : ∀ b c, F b c ≤ a b c / 2 * (m b + m c - V b c) + e b c * u b)
    (T : Finset I) :
    (∑ b ∈ T, ∑ c ∈ T, F b c)/2 + (∑ b ∈ T, ∑ c ∈ T, a b c / 4 * V b c) ≤
      ∑ b ∈ T, ∑ c ∈ T, (a b c / 2 * m b + e b c * u b) := by
  have ht : (∑ b ∈ T, ∑ c ∈ T, a b c / 4 * m c) =
      ∑ b ∈ T, ∑ c ∈ T, a b c / 4 * m b := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [ha c b]
  have hi : (∑ b ∈ T, ∑ c ∈ T, F b c)/2 + (∑ b ∈ T, ∑ c ∈ T, a b c / 4 * V b c) ≤
      (∑ b ∈ T, ∑ c ∈ T, (a b c / 4 * m b + e b c * u b)) +
      ∑ b ∈ T, ∑ c ∈ T, a b c / 4 * m c := by
    simp only [Finset.sum_div,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
      linarith [hf b c,mul_nonneg (he b c) (hu b)]
  rw [ht] at hi
  refine hi.trans_eq ?_
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

lemma across_cut (hd : Disjoint D T) (ha : ∀ b c, 0 ≤ a b c)
    (hv : ∀ b c, 0 ≤ V b c)
    (hf : ∀ b c, remainder H F b c ≤ a b c / 2 * (m b + m c - V b c) + e b c * u b) :
    (∑ b ∈ T, ∑ c ∈ D, F b c) ≤
      (∑ b ∈ T, ∑ c ∈ D, (a b c / 2 * m b + e b c * u b)) +
      ∑ b ∈ T, ∑ c ∈ D, a b c / 2 * m c := by
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc => ?_
  have h := hf b c
  have hn : b ≠ c := by rintro rfl; exact Finset.disjoint_left.mp hd hc hb
  rw [remainder,ite_eq_right hn,sub_zero] at h
  linarith [mul_nonneg (ha b c) (hv b c)]

lemma row_deduction (hd : Disjoint D T)
    (hm : ∀ b, 0 ≤ m b) (hu : ∀ b, 0 ≤ u b)
    (ha : ∀ b, ∑ c ∈ T ∪ D, a b c ≤ β)
    (he : ∀ b, ∑ c ∈ T ∪ D, e b c ≤ κ)
    (hl : ∀ b ∈ T, p b + H b/2 + β/2 * m b + z b ≤ ε*u b) :
    (∑ b ∈ T, p b) + (∑ b ∈ T, H b)/2 + (∑ b ∈ T, z b) +
      (∑ b ∈ T, ∑ c ∈ T, (a b c / 2 * m b + e b c * u b)) +
      (∑ b ∈ T, ∑ c ∈ D, (a b c / 2 * m b + e b c * u b)) ≤
      (ε + κ) * ∑ b ∈ T, u b := by
  simp only [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b hb => ?_
  have h1 := mul_le_mul_of_nonneg_right (ha b) (hm b)
  have h2 := mul_le_mul_of_nonneg_right (he b) (hu b)
  rw [Finset.sum_union hd.symm] at h1 h2
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div]
  linarith [hl b hb]

theorem split_sums (hd : Disjoint D T) (has : ∀ b c, a b c = a c b)
    (ha0 : ∀ b c, 0 ≤ a b c) (he0 : ∀ b c, 0 ≤ e b c)
    (hv : ∀ b c, 0 ≤ V b c) (hm : ∀ b, 0 ≤ m b) (hu : ∀ b, 0 ≤ u b)
    (ha : ∀ b, ∑ c ∈ T ∪ D, a b c ≤ β)
    (he : ∀ b, ∑ c ∈ T ∪ D, e b c ≤ κ)
    (hl : ∀ b ∈ T, p b + H b/2 + β/2 * m b + z b ≤ ε*u b)
    (hf : ∀ b c, remainder H F b c ≤ a b c / 2 * (m b + m c - V b c) + e b c * u b) :
    (∑ b ∈ T, p b) + (∑ b ∈ T, ∑ c ∈ T, F b c)/2 + (∑ b ∈ T, ∑ c ∈ D, F b c) +
      (∑ b ∈ T, z b) + (∑ b ∈ T, ∑ c ∈ T, a b c / 4 * V b c) ≤
      (ε + κ) * (∑ b ∈ T, u b) + ∑ b ∈ T, ∑ c ∈ D, a b c / 2 * m c := by
  rw [on_diagonal H F T]
  linarith [in_same has he0 hu hf T,across_cut hd ha0 hv hf,row_deduction hd hm hu ha he hl]

end QuantumVDW.Corridor
