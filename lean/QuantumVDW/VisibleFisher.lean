module

public import QuantumVDW.VisibleCost

/-!
# Fisher information of the measured partition
## version 0.10 — 20261226. Sum the pointwise bound over the independent labels and use injectivity of the locations to count each active site once.
-/

@[expose] public section
open Finset Filter Topology
noncomputable section
namespace QuantumVDW.Walls
open Measurement
variable {d R j : ℕ} {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]

def draws (m : I → ℝ) : Law (I → Fin 2) where
  weight := familyProb label m
  nonneg _ := prod_nonneg fun _ _ => label_nn _ _
  total := by
    unfold familyProb
    rw [← Fintype.prod_sum (fun b a => label a (m b))]
    simp only [Fin.sum_univ_two,label_sum,prod_const_one]

def fisher (F : (I → Fin 2) → Z) (m : I → ℝ) :=
  ∑ b, ∑ z, partialPartitionProb label F m b z ^ 2 / partitionProb label F m z

lemma old_size (A : Set (Site d)) (U : Finset (Site d)) (R j : ℕ) :
    ((old A U R j).card:ℝ) = count A U R j := by cases j <;> rfl

lemma sum_events {loc : I → Site d} (hi : Function.Injective loc) (m : I → ℝ)
    (S : (I → Fin 2) → Finset (Site d)) :
    (∑ b, eventProb label m fun g => loc b ∈ S g) ≤
      (draws m).mean (fun g => ((S g).card:ℝ)) := by
  simp only [eventProb,sum_filter]
  rw [sum_comm]
  unfold Law.mean
  refine sum_le_sum fun g _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  have hs : (univ.filter (fun b => loc b ∈ S g)).card ≤ (S g).card :=
    card_le_card_of_injOn loc (fun _ hb => (mem_filter.mp hb).2) hi.injOn
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) ((draws m).nonneg g)

theorem visible_fisher : ∃ K ≥ 0, ∀ (d R j : ℕ)
    (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (loc : I → Site d), Function.Injective loc → ∀ (F : (I → Fin 2) → Z),
    Reads loc R j F → ∀ (m : I → ℝ) (U : Finset (Site d)), (∀ i, 0 < m i → loc i ∈ U) →
      fisher F m ≤ K * area (draws m) (wall loc R) (fun _ => U) R j := by
  obtain ⟨K,hK,hb⟩ := label_bound
  refine ⟨K,hK,?_⟩
  intro d R j I Z _ _ _ _ loc hi F hf m U hu
  let S := fun g => old (wall loc R g) U R j
  have he b :
      ∑ z, partialPartitionProb label F m b z ^ 2 / partitionProb label F m z ≤
      K * eventProb label m (fun g => loc b ∈ S g) := by
    refine compact_cost hK (fun a => (label_smooth a).differentiable (by simp))
      label_nn label_sum hb _ _ _ _ ?_
    intro t ht
    by_cases hm : 0 < m b
    · exact Or.inl (previous_active hi hf b t ht (hu b hm))
    · exact Or.inr (label_flat (le_of_not_gt hm))
  refine (sum_le_sum (s := univ) (fun b _ => he b)).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ((sum_events hi m S).trans_eq ?_) hK
  simp only [S,old_size,area]

end QuantumVDW.Walls
