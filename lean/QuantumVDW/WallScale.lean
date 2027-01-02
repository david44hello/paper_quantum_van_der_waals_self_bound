module

public import QuantumVDW.HiddenVolume

/-!
# Choice of a visibility threshold for a random wall
## version 0.10 — 20261226. Control the volume filled by hiding walls and the expected number of earlier active sites simultaneously, for an arbitrary finite law.
-/

@[expose] public section
open Set
noncomputable section
namespace QuantumVDW.Walls
variable {d R : ℕ} {Ω : Type*} [Fintype Ω]

def count (A : Set (Site d)) (U : Finset (Site d)) (R : ℕ) : ℕ → ℝ
  | 0 => U.card
  | i+1 => (active A U R (scale R ^ i)).card

def hiddenCells (A : Set (Site d)) (U : Finset (Site d)) (R j : ℕ) : Finset (Site d) := by
  classical
  exact (buffer A U R j).filter fun x => x ∈ A ∧ x ∉ visible A (scale R ^ j)

lemma mem_hidden {A : Set (Site d)} {U : Finset (Site d)} {x : Site d} {j : ℕ}
    (hd : 0 < d) (hu : ∀ v ∉ A, v ∈ U) (h0 : A ⊆ visible A 1) :
    x ∈ hiddenCells A U R j ↔ x ∈ A ∧ x ∉ visible A (scale R ^ j) := by
  classical
  exact ⟨fun hx => (Finset.mem_filter.mp hx).2, fun h => Finset.mem_filter.mpr
    ⟨hidden_in_buffer hd hu h0 h.1 h.2,h⟩⟩

lemma hidden_bound (A : Set (Site d)) (U : Finset (Site d)) (R j : ℕ) :
    ((hiddenCells A U R j).card:ℝ) ≤ 5^d * ∑ i ∈ Finset.range j,
      ((scale R:ℝ)^d)^(i+1) * count A U R (i+1) := by
  classical
  have hs : hiddenCells A U R j ⊆ buffer A U R j := Finset.filter_subset _ _
  simp only [count]
  exact_mod_cast (Finset.card_le_card hs).trans (buffer_size A U R j)

def area (w : Law Ω) (A : Ω → Set (Site d)) (U : Ω → Finset (Site d)) (R j : ℕ) :=
  w.mean fun i => count (A i) (U i) R j

lemma hidden_mean (w : Law Ω) (A : Ω → Set (Site d)) (U : Ω → Finset (Site d)) (R j : ℕ) :
    (w.mean fun i => ((hiddenCells (A i) (U i) R j).card:ℝ)) ≤
      5^d * ∑ k ∈ Finset.range j, ((scale R:ℝ)^d)^(k+1) * area w A U R (k+1) := by
  refine (w.mono fun i => hidden_bound (A i) (U i) R j).trans_eq ?_
  rw [Law.mul]
  congr 1
  unfold area Law.mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem select_scale (d R : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ q > 0, ∀ (Ω : Type) [Fintype Ω] (w : Law Ω) (A : Ω → Set (Site d))
      (U : Ω → Finset (Site d)) (τ : ℝ), 0 < τ → ∃ j,
      q * area w A U R j ≤ area w A U R (j+1) + τ ∧
      (w.mean fun i => ((hiddenCells (A i) (U i) R j).card:ℝ)) ≤ ε * area w A U R 0 := by
  have hb : 1 ≤ (scale R:ℝ)^d := one_le_pow₀ (by exact_mod_cast scale_one R)
  obtain ⟨q,hq,h⟩ := choose_ratio hb (show (0:ℝ) < 5^d by positivity) he
  refine ⟨q,hq,?_⟩
  intro Ω _ w A U τ ht
  have hn j : 0 ≤ area w A U R j := by
    refine w.nonnegative fun i => ?_
    cases j <;> simp [count]
  obtain ⟨j,hj,hb⟩ := h _ hn τ ht
  exact ⟨j,hj,(hidden_mean w A U R j).trans hb⟩

end QuantumVDW.Walls
