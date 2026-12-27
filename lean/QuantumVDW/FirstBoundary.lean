module

public import QuantumVDW.FirstRegions

/-!
# Boundaries between first occurrences
## version 0.10 — 20261226. The exterior of the entire board is counted once. Every other boundary cell witnesses a mismatch of the first copies for two neighboring cells.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open GridCut Corridor Kac
variable {d t m : ℕ} {Ω : Type*}

def nearby (b : Cell d t) := Finset.univ.filter
  (fun c : Cell d t => ∀ j, |index c j - index b j| ≤ 1)

def mismatch (S T : Set Ω) : Set (Fin m → Ω) :=
  {X | ∃ i, ¬ (first S X i ↔ first T X i)}

def outside (d t : ℕ) : ℝ := (boundaryCells (board d t)).card

def internal (S : Cell d t → Set Ω) (X : Fin m → Ω) :=
  ∑ b, ∑ c ∈ nearby b, (mismatch (S b) (S c)).indicator (fun _ => (1:ℝ)) X

open Classical in
lemma sum_boundary (S : Cell d t → Set Ω) (X : Fin m → Ω) (i : Fin m) :
    ((boundaryCells (zone S X i)).card:ℝ) =
      ∑ b : Cell d t, if index b ∈ boundaryCells (zone S X i) then (1:ℝ) else 0 := by
  have hsub : boundaryCells (zone S X i) ⊆ board d t :=
    (Finset.filter_subset _ _).trans (zone_sub S X i)
  have he := Finset.sum_subset hsub
    (f := fun b => if b ∈ boundaryCells (zone S X i) then (1:ℝ) else 0)
    (fun b _ hn => ite_eq_right hn)
  rw [board,Finset.sum_image index_injective.injOn] at he
  rw [← he]
  simp

open Classical in
lemma outside_eq (d t : ℕ) :
    outside d t = ∑ b : Cell d t, if index b ∈ boundaryCells (board d t) then (1:ℝ) else 0 := by
  have hsub : boundaryCells (board d t) ⊆ board d t := Finset.filter_subset _ _
  have he := Finset.sum_subset hsub
    (f := fun b => if b ∈ boundaryCells (board d t) then (1:ℝ) else 0)
    (fun b _ hn => ite_eq_right hn)
  conv_rhs at he => rw [board,Finset.sum_image index_injective.injOn]
  exact (show outside d t = ∑ b ∈ boundaryCells (board d t),
    (if b ∈ boundaryCells (board d t) then (1:ℝ) else 0) by simp [outside]).trans he

open Classical in
lemma boundary_point (S : Cell d t → Set Ω) (X : Fin m → Ω) (b : Cell d t) :
    (∑ i, if index b ∈ boundaryCells (zone S X i) then (1:ℝ) else 0) ≤
      (if index b ∈ boundaryCells (board d t) then (1:ℝ) else 0) +
      ∑ c ∈ nearby b, (mismatch (S b) (S c)).indicator (fun _ => (1:ℝ)) X := by
  have hn (c) : 0 ≤ (mismatch (S b) (S c)).indicator (fun _ => (1:ℝ)) X :=
    indicator_nonneg (fun _ _ => zero_le_one) _
  have h1 : 0 ≤ (if index b ∈ boundaryCells (board d t) then (1:ℝ) else 0) := by split <;> simp
  by_cases h : ∃ i, index b ∈ boundaryCells (zone S X i)
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hb,c,hc,hnc⟩ := Finset.mem_filter.mp hi
    have hx := mem_zone.mp hb
    rw [Finset.sum_eq_single i,ite_eq_left hi]
    · by_cases he : c ∈ board d t
      · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
        have ha : a ∈ nearby b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hnc⟩
        have hm : X ∈ mismatch (S b) (S a) := ⟨i,fun h => hc (mem_zone.mpr (h.mp hx))⟩
        refine le_add_of_nonneg_of_le h1 ?_
        exact le_trans (indicator_of_mem hm (fun _ => (1:ℝ))).symm.le
          (Finset.single_le_sum (fun j _ => hn j) ha)
      · have he' : index b ∈ boundaryCells (board d t) :=
          Finset.mem_filter.mpr ⟨zone_sub S X i hb,c,he,hnc⟩
        rw [ite_eq_left he']
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hn j)
    · intro j _ hji
      exact ite_eq_right (fun hj =>
        hji (first_unique (mem_zone.mp (Finset.mem_filter.mp hj).1) hx))
    · simp
  · push Not at h
    simp only [h,ite_false,Finset.sum_const_zero]
    exact add_nonneg h1 (Finset.sum_nonneg fun j _ => hn j)

theorem boundary_cost (S : Cell d t → Set Ω) (X : Fin m → Ω) :
    ∑ i, ((boundaryCells (zone S X i)).card:ℝ) ≤ outside d t + internal S X := by
  classical
  simp_rw [sum_boundary]
  rw [Finset.sum_comm,outside_eq,internal,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ => boundary_point S X b

end QuantumVDW.Glue
