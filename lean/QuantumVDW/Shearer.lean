module

public import Mathlib

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace QuantumVDW

/-- Shearer's inequality for a submodular function and sets `T t` with weights `w t` that cover each point of `A` with
the total weight `q`. -/
theorem shearer {α τ : Type*} [DecidableEq α] {f : Finset α → ℝ} (hf0 : f ∅ = 0)
    (hf : ∀ (S S' : Finset α) (a : α), S ⊆ S' → a ∉ S' → f (insert a S') - f S' ≤ f (insert a S) - f S)
    (F : Finset τ) (w : τ → ℝ) (hw : ∀ t ∈ F, 0 ≤ w t) (T : τ → Finset α) (q : ℝ) (A : Finset α)
    (hq : ∀ a ∈ A, ∑ t ∈ F, (if a ∈ T t then w t else 0) = q) :
    q * f A ≤ ∑ t ∈ F, w t * f (T t ∩ A) := by
  induction A using Finset.induction_on with
  | empty => simp [hf0]
  | insert a A ha ih =>
    have h1 := ih fun b hb => hq b (Finset.mem_insert_of_mem hb)
    have h2 := hq a (Finset.mem_insert_self _ _)
    have h3 : ∀ t ∈ F, w t * f (T t ∩ A) + (if a ∈ T t then w t else 0) * (f (insert a A) - f A)
        ≤ w t * f (T t ∩ insert a A) := by
      intro t ht
      by_cases hat : a ∈ T t
      · rw [ite_eq_left hat, Finset.inter_insert_of_mem hat, ← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hw t ht)
        have := hf (T t ∩ A) A a Finset.inter_subset_right ha
        linarith
      · rw [ite_eq_right hat, Finset.inter_insert_of_notMem hat, zero_mul, add_zero]
    have h4 := Finset.sum_le_sum h3
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, h2] at h4
    linarith

end QuantumVDW
