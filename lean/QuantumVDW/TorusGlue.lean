module

public import QuantumVDW.TorusSystem
public import QuantumVDW.TorusMeasure
public import QuantumVDW.GlueCopies
public import QuantumVDW.GlueAlgebra
public import QuantumVDW.Shearer

/-!
# Proposition 5.2 (Gluing) on a `TorMeasuredSystem`
## version 0.10 — 20261226. Averages over `m` independent torus-shifted measured outcomes using pure finite sums, `QuantumVDW.shearer` for entropy, `Glue.tendsto_of_rec` for first-cover expectations, and `Glue.pair_algebra` for cross-pair cancellation.
-/

@[expose] public section
open Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Pure finite-sum first-cover expectations (zero measure theory overhead) -/

section FiniteCopies

variable {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ)

def prodW {m : ℕ} (X : Fin m → α) : ℝ := ∏ j : Fin m, w (X j)

lemma prodW_nonneg (hw : ∀ x, 0 ≤ w x) {m : ℕ} (X : Fin m → α) : 0 ≤ prodW w X :=
  Finset.prod_nonneg fun _ _ => hw _

lemma prodW_sum (htot : ∑ x : α, w x = 1) (m : ℕ) : ∑ X : Fin m → α, prodW w X = 1 := by
  unfold prodW
  rw [← Fintype.prod_sum (fun (_ : Fin m) x => w x)]
  simp [htot]

lemma sum_fin_succ {m : ℕ} (F : (Fin (m + 1) → α) → ℝ) :
    ∑ X : Fin (m + 1) → α, F X = ∑ x : α, ∑ Y : Fin m → α, F (Fin.cons x Y) := by
  let e : α × (Fin m → α) ≃ (Fin (m + 1) → α) :=
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun X => (X 0, Fin.tail X)
      left_inv := fun ⟨_, _⟩ => by simp [Fin.tail]
      right_inv := fun X => Fin.cons_self_tail X }
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e (fun p => F (Fin.cons p.1 p.2)) F fun _ => rfl).symm

lemma prodW_cons {m : ℕ} (x : α) (Y : Fin m → α) :
    prodW w (Fin.cons x Y) = w x * prodW w Y := by
  unfold prodW; exact Fin.prod_univ_succ _

def evProb (S : Finset α) : ℝ := ∑ x ∈ S, w x

lemma mean_gOne_fin (hw : ∀ x, 0 ≤ w x) (htot : ∑ x : α, w x = 1)
    (S : Finset α) (f : α → ℝ) (m : ℕ) :
    ∑ X : Fin m → α, prodW w X * gOne (S : Set α) f X =
      (∑ j ∈ Finset.range m, (1 - evProb w S) ^ j) * ∑ x ∈ S, w x * f x := by
  induction m with
  | zero => simp [gOne]
  | succ m ih =>
    rw [sum_fin_succ]
    simp_rw [prodW_cons, gOne_cons, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ x : α, ∑ Y : Fin m → α, w x * prodW w Y * (S : Set α).indicator f x =
        ∑ x ∈ S, w x * f x := by
      have hi (x : α) : ∑ Y : Fin m → α, w x * prodW w Y * (S : Set α).indicator f x =
          w x * (S : Set α).indicator f x := by
        have hrew : ∀ Y : Fin m → α, w x * prodW w Y * (S : Set α).indicator f x =
            prodW w Y * (w x * (S : Set α).indicator f x) := fun _ => by ring
        simp_rw [hrew, ← Finset.sum_mul, prodW_sum w htot m, one_mul]
      simp_rw [hi]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun x _ hx => by
        rw [Set.indicator_of_notMem (by simpa using hx), mul_zero]]
      refine Finset.sum_congr rfl fun x hx => by rw [Set.indicator_of_mem (by simpa using hx)]
    have h2 : ∑ x : α, ∑ Y : Fin m → α,
          w x * prodW w Y * ((S : Set α)ᶜ.indicator (fun _ => (1 : ℝ)) x * gOne (S : Set α) f Y) =
        (1 - evProb w S) * ∑ Y : Fin m → α, prodW w Y * gOne (S : Set α) f Y := by
      have hfactor : ∀ x : α, ∑ Y : Fin m → α,
          w x * prodW w Y * ((S : Set α)ᶜ.indicator (fun _ => (1 : ℝ)) x * gOne (S : Set α) f Y) =
          (w x * (S : Set α)ᶜ.indicator (fun _ => (1 : ℝ)) x) *
            ∑ Y : Fin m → α, prodW w Y * gOne (S : Set α) f Y := fun x => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => by ring
      simp_rw [hfactor, ← Finset.sum_mul]
      congr 1
      have hcompl : ∑ x : α, w x * (S : Set α)ᶜ.indicator (fun _ => (1 : ℝ)) x = ∑ x ∈ Sᶜ, w x := by
        rw [← Finset.sum_subset (Finset.subset_univ Sᶜ) fun x _ hx => by
          have hmem : x ∈ S := by simpa using hx
          rw [Set.indicator_of_notMem (by simpa using hmem), mul_zero]]
        refine Finset.sum_congr rfl fun x hx => by
          have hnot : x ∉ S := Finset.mem_compl.mp hx
          rw [Set.indicator_of_mem (by simpa using hnot), mul_one]
      rw [hcompl]
      have hadd : evProb w S + ∑ x ∈ Sᶜ, w x = 1 := by
        unfold evProb; rw [Finset.sum_add_sum_compl]; exact htot
      linarith
    rw [h1, h2, ih, Finset.sum_range_succ']
    simp only [pow_succ, ← Finset.sum_mul, pow_zero]
    ring

lemma tendsto_mean_gOne_fin (hw : ∀ x, 0 ≤ w x) (htot : ∑ x : α, w x = 1)
    (S : Finset α) (f : α → ℝ) (hS : 0 < evProb w S) :
    Tendsto (fun m : ℕ => ∑ X : Fin m → α, prodW w X * gOne (S : Set α) f X) atTop
      (𝓝 ((∑ x ∈ S, w x * f x) / evProb w S)) := by
  simp_rw [mean_gOne_fin w hw htot S f]
  have hS1 : evProb w S ≤ 1 := by
    rw [← htot]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => hw _
  have := (tendsto_geom hS hS1).mul_const (∑ x ∈ S, w x * f x)
  convert this using 2; ring

lemma mean_gTwo_succ_fin (htot : ∑ x : α, w x = 1)
    (S T : Finset α) (F f g : α → ℝ) (m : ℕ) :
    ∑ X : Fin (m + 1) → α, prodW w X * gTwo (S : Set α) (T : Set α) F (fun x y => f x * g y) X =
      (∑ x ∈ S ∩ T, w x * F x) +
      (∑ x ∈ S \ T, w x * f x) * (∑ Y : Fin m → α, prodW w Y * gOne (T : Set α) g Y) +
      (∑ x ∈ T \ S, w x * g x) * (∑ Y : Fin m → α, prodW w Y * gOne (S : Set α) f Y) +
      (1 - evProb w (S ∪ T)) *
        ∑ Y : Fin m → α, prodW w Y * gTwo (S : Set α) (T : Set α) F (fun x y => f x * g y) Y := by
  rw [sum_fin_succ]
  simp_rw [prodW_cons, gTwo_cons, mul_add, Finset.sum_add_distrib]
  have hset : ∀ (A : Finset α) (h : α → ℝ),
      ∑ x : α, w x * (A : Set α).indicator h x = ∑ x ∈ A, w x * h x := fun A h => by
    rw [← Finset.sum_subset (Finset.subset_univ A) fun x _ hx => by
      rw [Set.indicator_of_notMem (by simpa using hx), mul_zero]]
    refine Finset.sum_congr rfl fun x hx => by rw [Set.indicator_of_mem (by simpa using hx)]
  have h1 : ∑ x : α, ∑ Y : Fin m → α, w x * prodW w Y * ((S : Set α) ∩ (T : Set α)).indicator F x =
      ∑ x ∈ S ∩ T, w x * F x := by
    have hi (x : α) : ∑ Y : Fin m → α, w x * prodW w Y * ((S : Set α) ∩ (T : Set α)).indicator F x =
        w x * ((S ∩ T : Finset α) : Set α).indicator F x := by
      have hrew : ∀ Y : Fin m → α, w x * prodW w Y * ((S : Set α) ∩ (T : Set α)).indicator F x =
          prodW w Y * (w x * ((S ∩ T : Finset α) : Set α).indicator F x) := fun _ => by
        rw [Finset.coe_inter]; ring
      simp_rw [hrew, ← Finset.sum_mul, prodW_sum w htot m, one_mul]
    simp_rw [hi]; exact hset (S ∩ T) F
  have h2 : ∑ x : α, ∑ Y : Fin m → α,
        w x * prodW w Y * (((S : Set α) \ (T : Set α)).indicator f x * gOne (T : Set α) g Y) =
      (∑ x ∈ S \ T, w x * f x) * ∑ Y : Fin m → α, prodW w Y * gOne (T : Set α) g Y := by
    have hi (x : α) : ∑ Y : Fin m → α,
        w x * prodW w Y * (((S : Set α) \ (T : Set α)).indicator f x * gOne (T : Set α) g Y) =
        (w x * ((S \ T : Finset α) : Set α).indicator f x) *
          ∑ Y : Fin m → α, prodW w Y * gOne (T : Set α) g Y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => by rw [Finset.coe_sdiff]; ring
    simp_rw [hi, ← Finset.sum_mul, hset (S \ T) f]
  have h3 : ∑ x : α, ∑ Y : Fin m → α,
        w x * prodW w Y * (((T : Set α) \ (S : Set α)).indicator g x * gOne (S : Set α) f Y) =
      (∑ x ∈ T \ S, w x * g x) * ∑ Y : Fin m → α, prodW w Y * gOne (S : Set α) f Y := by
    have hi (x : α) : ∑ Y : Fin m → α,
        w x * prodW w Y * (((T : Set α) \ (S : Set α)).indicator g x * gOne (S : Set α) f Y) =
        (w x * ((T \ S : Finset α) : Set α).indicator g x) *
          ∑ Y : Fin m → α, prodW w Y * gOne (S : Set α) f Y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => by rw [Finset.coe_sdiff]; ring
    simp_rw [hi, ← Finset.sum_mul, hset (T \ S) g]
  have h4 : ∑ x : α, ∑ Y : Fin m → α,
        w x * prodW w Y * (((S : Set α) ∪ (T : Set α))ᶜ.indicator (fun _ => (1 : ℝ)) x *
          gTwo (S : Set α) (T : Set α) F (fun a b => f a * g b) Y) =
      (1 - evProb w (S ∪ T)) *
        ∑ Y : Fin m → α, prodW w Y * gTwo (S : Set α) (T : Set α) F (fun a b => f a * g b) Y := by
    have hi (x : α) : ∑ Y : Fin m → α,
        w x * prodW w Y * (((S : Set α) ∪ (T : Set α))ᶜ.indicator (fun _ => (1 : ℝ)) x *
          gTwo (S : Set α) (T : Set α) F (fun a b => f a * g b) Y) =
        (w x * (((S ∪ T)ᶜ : Finset α) : Set α).indicator (fun _ => (1 : ℝ)) x) *
          ∑ Y : Fin m → α, prodW w Y * gTwo (S : Set α) (T : Set α) F (fun a b => f a * g b) Y := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ => by
        rw [Finset.coe_compl, Finset.coe_union]; ring
    simp_rw [hi, ← Finset.sum_mul, hset (S ∪ T)ᶜ (fun _ => 1)]
    congr 1
    simp only [mul_one]
    have hadd : evProb w (S ∪ T) + ∑ x ∈ (S ∪ T)ᶜ, w x = 1 := by
      unfold evProb; rw [Finset.sum_add_sum_compl]; exact htot
    linarith
  rw [h1, h2, h3, h4]

lemma tendsto_mean_gTwo_fin (hw : ∀ x, 0 ≤ w x) (htot : ∑ x : α, w x = 1)
    (S T : Finset α) (F f g : α → ℝ) (hS : 0 < evProb w S) (hT : 0 < evProb w T) :
    Tendsto (fun m : ℕ => ∑ X : Fin m → α, prodW w X *
        gTwo (S : Set α) (T : Set α) F (fun x y => f x * g y) X) atTop
      (𝓝 (((∑ x ∈ S ∩ T, w x * F x) +
        (∑ x ∈ S \ T, w x * f x) * ((∑ x ∈ T, w x * g x) / evProb w T) +
        (∑ x ∈ T \ S, w x * g x) * ((∑ x ∈ S, w x * f x) / evProb w S)) / evProb w (S ∪ T))) := by
  have hST_pos : 0 < evProb w (S ∪ T) :=
    hS.trans_le (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => hw _)
  have hST_le : evProb w (S ∪ T) ≤ 1 := by
    rw [← htot]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => hw _
  have hrec := tendsto_of_rec
    (x := fun m => ∑ X : Fin m → α, prodW w X * gTwo (S : Set α) (T : Set α) F (fun x y => f x * g y) X)
    (y := fun m => (∑ x ∈ S ∩ T, w x * F x) +
      (∑ x ∈ S \ T, w x * f x) * (∑ Y : Fin m → α, prodW w Y * gOne (T : Set α) g Y) +
      (∑ x ∈ T \ S, w x * g x) * (∑ Y : Fin m → α, prodW w Y * gOne (S : Set α) f Y))
    (q := 1 - evProb w (S ∪ T)) (by linarith) (by linarith)
    (fun m => mean_gTwo_succ_fin w htot S T F f g m)
    ((tendsto_const_nhds.add ((tendsto_mean_gOne_fin w hw htot T g hT).const_mul _)).add
      ((tendsto_mean_gOne_fin w hw htot S f hS).const_mul _))
  simpa only [sub_sub_cancel] using hrec

open Classical in
lemma differ_le_fin (hw : ∀ x, 0 ≤ w x) (htot : ∑ x : α, w x = 1)
    (S T : Finset α) (hS : 0 < evProb w S) (m : ℕ) :
    ∑ X : Fin m → α, prodW w X *
        (if ∃ j : Fin m, ¬ (first (S : Set α) X j ↔ first (T : Set α) X j) then (1 : ℝ) else 0) ≤
      (evProb w (S \ T) + evProb w (T \ S)) / evProb w S := by
  have hc_nn : 0 ≤ evProb w (S \ T) + evProb w (T \ S) :=
    add_nonneg (Finset.sum_nonneg fun _ _ => hw _) (Finset.sum_nonneg fun _ _ => hw _)
  induction m with
  | zero =>
    have h0 : ∀ X : Fin 0 → α, ¬ ∃ j : Fin 0, ¬ (first (S : Set α) X j ↔ first (T : Set α) X j) :=
      fun _ ⟨j, _⟩ => Fin.elim0 j
    simp only [h0, ite_false, mul_zero, Finset.sum_const_zero]
    positivity
  | succ m ih =>
    rw [sum_fin_succ]
    have hstep : ∀ (x : α) (Y : Fin m → α),
        (if ∃ j : Fin (m + 1), ¬ (first (S : Set α) (Fin.cons x Y) j ↔ first (T : Set α) (Fin.cons x Y) j)
          then (1 : ℝ) else 0) ≤
        (if x ∈ S \ T ∪ T \ S then (1 : ℝ) else 0) +
        (if x ∉ S then (1 : ℝ) else 0) *
          (if ∃ j : Fin m, ¬ (first (S : Set α) Y j ↔ first (T : Set α) Y j) then (1 : ℝ) else 0) := by
      intro x Y
      by_cases h : ∃ j : Fin (m + 1), ¬ (first (S : Set α) (Fin.cons x Y) j ↔ first (T : Set α) (Fin.cons x Y) j)
      · rw [ite_eq_left h]
        rcases differ_cons (S : Set α) (T : Set α) x Y h with h1 | ⟨h1, h2⟩
        · have hx : x ∈ S \ T ∪ T \ S := by simpa using h1
          rw [ite_eq_left hx]; linarith [show 0 ≤ (if x ∉ S then (1 : ℝ) else 0) *
            (if ∃ j : Fin m, ¬ (first (S : Set α) Y j ↔ first (T : Set α) Y j) then (1 : ℝ) else 0) by
              split_ifs <;> norm_num]
        · have hx : x ∉ S := by simpa using h1
          rw [ite_eq_left hx, ite_eq_left h2, mul_one]
          linarith [show 0 ≤ (if x ∈ S \ T ∪ T \ S then (1 : ℝ) else 0) by split_ifs <;> norm_num]
      · rw [ite_eq_right h]; split_ifs <;> norm_num
    calc ∑ x : α, ∑ Y : Fin m → α, prodW w (Fin.cons x Y) * _
        ≤ ∑ x : α, ∑ Y : Fin m → α, w x * prodW w Y *
            ((if x ∈ S \ T ∪ T \ S then (1 : ℝ) else 0) +
             (if x ∉ S then (1 : ℝ) else 0) *
               (if ∃ j : Fin m, ¬ (first (S : Set α) Y j ↔ first (T : Set α) Y j) then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun Y _ => by
            rw [prodW_cons]
            exact mul_le_mul_of_nonneg_left (hstep x Y) (mul_nonneg (hw x) (prodW_nonneg w hw Y))
      _ = evProb w (S \ T ∪ T \ S) + (1 - evProb w S) *
            ∑ Y : Fin m → α, prodW w Y *
              (if ∃ j : Fin m, ¬ (first (S : Set α) Y j ↔ first (T : Set α) Y j) then (1 : ℝ) else 0) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          congr 1
          · have hi (x : α) : ∑ Y : Fin m → α, w x * prodW w Y * (if x ∈ S \ T ∪ T \ S then (1 : ℝ) else 0) =
                if x ∈ S \ T ∪ T \ S then w x else 0 := by
              by_cases hx : x ∈ S \ T ∪ T \ S
              · simp only [hx, ite_true, mul_one, ← Finset.mul_sum, prodW_sum w htot m]
              · simp [hx]
            simp_rw [hi, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, evProb]
          · have hi (x : α) : ∑ Y : Fin m → α, w x * prodW w Y *
                ((if x ∉ S then (1 : ℝ) else 0) *
                  (if ∃ j : Fin m, ¬ (first (S : Set α) Y j ↔ first (T : Set α) Y j) then (1 : ℝ) else 0)) =
                (if x ∉ S then w x else 0) * ∑ Y : Fin m → α, prodW w Y *
                  (if ∃ j : Fin m, ¬ (first (S : Set α) Y j ↔ first (T : Set α) Y j) then (1 : ℝ) else 0) := by
              by_cases hx : x ∉ S
              · rw [ite_eq_left hx, ite_eq_left hx, Finset.mul_sum]
                refine Finset.sum_congr rfl fun Y _ => by ring
              · rw [ite_eq_right hx, ite_eq_right hx]; simp
            simp_rw [hi, ← Finset.sum_mul]
            congr 1
            rw [← Finset.sum_filter]
            have hfilt : Finset.univ.filter (fun x : α => x ∉ S) = Sᶜ := by ext x; simp
            rw [hfilt]
            have hadd : evProb w S + ∑ x ∈ Sᶜ, w x = 1 := by
              unfold evProb; rw [Finset.sum_add_sum_compl]; exact htot
            linarith
      _ ≤ (evProb w (S \ T) + evProb w (T \ S)) + (1 - evProb w S) *
            ((evProb w (S \ T) + evProb w (T \ S)) / evProb w S) := by
          have hunion : evProb w (S \ T ∪ T \ S) ≤ evProb w (S \ T) + evProb w (T \ S) := by
            unfold evProb
            have h1 := Finset.sum_union_inter (s₁ := S \ T) (s₂ := T \ S) (f := w)
            have h2 : 0 ≤ ∑ x ∈ (S \ T) ∩ (T \ S), w x := Finset.sum_nonneg fun _ _ => hw _
            linarith
          have h1S : 0 ≤ 1 - evProb w S := by
            have : evProb w S ≤ 1 := by
              rw [← htot]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => hw _
            linarith
          exact add_le_add hunion (mul_le_mul_of_nonneg_left ih h1S)
      _ = (evProb w (S \ T) + evProb w (T \ S)) / evProb w S := by field_simp [hS.ne']; ring

end FiniteCopies

/-! ## Shearer entropy lower bound for first-cover pieces -/

lemma submodular_of_ssa {S : Finset (Block d ν) → ℝ}
    (hssa : ∀ A B, S (A ∪ B) + S (A ∩ B) ≤ S A + S B)
    (A A' : Finset (Block d ν)) (a : Block d ν) (hAA' : A ⊆ A') (ha : a ∉ A') :
    S (insert a A') - S A' ≤ S (insert a A) - S A := by
  have hunion : insert a A ∪ A' = insert a A' := by
    ext x; simp only [Finset.mem_union, Finset.mem_insert]; exact ⟨by rintro ((rfl | h) | h); exact Or.inl rfl; exact Or.inr (hAA' h); exact Or.inr h, by rintro (rfl | h); exact Or.inl (Or.inl rfl); exact Or.inr h⟩
  have hinter : insert a A ∩ A' = A := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨by rintro ⟨rfl | h1, h2⟩; exact absurd h2 ha; exact h1, fun hx => ⟨Or.inr hx, hAA' hx⟩⟩
  have h := hssa (insert a A) A'
  rw [hunion, hinter] at h
  linarith

/-! ## Proposition 5.2 (Gluing) on `TorMeasuredSystem` -/

/-- Phase free energy `G(A, ρ)` of eq. (5.1) for a region family `A : Z → Finset (Block d ν)`
and reference phase density `ρ`. -/
def phaseFreeEnergy {g : Gas d} {β γ h x D : ℝ} [NeZero ν] {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ)
    (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D)
    (S : Z → Finset (Block d ν) → ℝ) (A : Z → Finset (Block d ν)) (ρ : ℝ) : ℝ :=
  ∑ z : Z, measProb u Q z *
    ((∑ b ∈ A z, measKin u hD hQ z b) - g.T * S z (A z) -
      x * (∑ b ∈ A z, measNum u Q z b) +
      (∑ b ∈ A z, ∑ c ∈ A z, measPair (β := β) (γ := γ) u Q z b c) / 2 -
      h ^ d * ∑ b ∈ A z, ∑ c ∈ (A z)ᶜ,
        (h ^ d * torLowKac g β γ h (c - b)) *
          (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2))

set_option maxHeartbeats 800000 in
/-- **Proposition 5.2 (Gluing)** on `TorMeasuredSystem`:
for any phase region `A : Z → Finset (Block d ν)` with positive mean fraction `θ > 0`,
`-θ * wrapTot ≤ G(A, ρ) + (C / θ) * (ε₁ + ε₂^{1/2}) * h^d * W_bar + C_cor * h^{d-1} * (ν^{d-1} + 2 * 3^d * W_bar)`. -/
theorem tor_gluing {g : Gas d} {β γ h x D C_cor ρ ε₁ ε₂ W_bar Cap : ℝ} [NeZero ν]
    {Z : Type*} [Fintype Z] [DecidableEq Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ)
    (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D)
    (sys : TorMeasuredSystem g β γ h x D u Q hD hQ C_cor)
    (hβ : 0 < β) (hγ : 0 < γ) (hh : 1 ≤ h) (hCcor : 0 ≤ C_cor)
    (hCap : 0 ≤ Cap) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hW : 0 ≤ W_bar)
    (hprob_nn : ∀ z, 0 ≤ measProb u Q z) (hprob_tot : ∑ z, measProb u Q z = 1)
    (A : Z → Finset (Block d ν))
    (hθ_pos : 0 < (∑ z, measProb u Q z * ((A z).card : ℝ)) / (ν : ℝ) ^ d)
    (R_range : ℕ) (hR_range : 1 ≤ R_range)
    (hJ_sum : ∑ k : Block d ν, (h ^ d * torLowKac g β γ h k) ≤ β)
    (hJ_symm : ∀ k : Block d ν, torLowKac g β γ h (-k) = torLowKac g β γ h k)
    (hJ_supp : ∀ k : Block d ν, R_range < torDist k 0 → torLowKac g β γ h k = 0)
    (hcap_n : ∀ z, 0 < measProb u Q z → ∀ b, |measNum u Q z b / h ^ d - ρ| ≤ Cap)
    (hpair_approx : ∃ β' : Block d ν → ℝ, (∀ k, 0 ≤ β' k) ∧ (∑ k, β' k ≤ ε₁) ∧
      (∀ k, R_range < torDist k 0 → β' k = 0) ∧
      ∀ z, 0 < measProb u Q z → ∀ b c : Block d ν, b ≠ c →
        |-measPair (β := β) (γ := γ) u Q z b c -
          h ^ d * (h ^ d * torLowKac g β γ h (c - b)) *
            measMean u Q z (fun y => torDensity h b y * torDensity h c y)| ≤ β' (c - b) * h ^ d)
    (hpair_mean_sq : ∀ z, 0 < measProb u Q z → ∀ b c : Block d ν,
        |measMean u Q z (fun y => (torDensity h b y - ρ) * (torDensity h c y - ρ))| ≤
          (measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) +
           measMean u Q z (fun y => (torDensity h c y - ρ) ^ 2)) / 2)
    (hpair_id : ∀ z, 0 < measProb u Q z → ∀ b c : Block d ν,
        measMean u Q z (fun y => torDensity h b y * torDensity h c y) =
          (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) +
          (ρ * (measNum u Q z c / h ^ d) - ρ ^ 2 / 2) +
          measMean u Q z (fun y => (torDensity h b y - ρ) * (torDensity h c y - ρ)))
    (hvar : ∑ z, measProb u Q z * ∑ b ∈ A z, measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) ≤
        ε₂ * (ν : ℝ) ^ d)
    (hvar_nn : ∀ z, 0 < measProb u Q z → ∀ b : Block d ν, 0 ≤ measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2))
    (hmiss : ∀ k : Block d ν, torDist k 0 ≤ R_range →
        ∑ z, measProb u Q z * (((A z).filter fun b => b + k ∉ A z).card : ℝ) ≤ W_bar) :
    let θ := (∑ z, measProb u Q z * ((A z).card : ℝ)) / (ν : ℝ) ^ d;
    -θ * wrapTot g β γ x ((ν : ℝ) * h) ≤
      phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S A ρ +
      (1 / θ) * (3 * ε₁ / 2 + β * (Cap * Real.sqrt ε₂ + ε₂)) * h ^ d * W_bar +
      C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W_bar) := by
  classical
  intro θ
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hν_pos : (0 : ℝ) < (ν : ℝ) ^ d := by
    have : (0 : ℝ) < ν := by exact_mod_cast NeZero.pos ν
    positivity
  have hθ_le1 : θ ≤ 1 := by
    unfold θ
    rw [div_le_one hν_pos]
    calc ∑ z, measProb u Q z * ((A z).card : ℝ)
        ≤ ∑ z, measProb u Q z * (ν : ℝ) ^ d := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hprob_nn z)
          have : (A z).card ≤ ν ^ d := (Finset.card_le_univ (A z)).trans_eq (by simp [Fintype.card_pi, ZMod.card])
          exact_mod_cast this
      _ = (ν : ℝ) ^ d := by rw [← Finset.sum_mul, hprob_tot, one_mul]
  -- Define finite Draw space of positive-probability outcomes paired with uniform torus shifts!
  let PosZ := {z : Z // 0 < measProb u Q z}
  let Draw := PosZ × Block d ν
  let wD : Draw → ℝ := fun p => measProb u Q p.1.val / (ν : ℝ) ^ d
  have hwD_nn (p : Draw) : 0 ≤ wD p := div_nonneg (hprob_nn p.1.val) hν_pos.le
  have hwD_tot : ∑ p : Draw, wD p = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ z : PosZ, ∑ _s : Block d ν, measProb u Q z.val / (ν : ℝ) ^ d = measProb u Q z.val := fun z => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
        Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      field_simp [hν_pos.ne']
    simp_rw [wD, h1]
    have hpos_sum : ∑ z : PosZ, measProb u Q z.val = ∑ z : Z, measProb u Q z := by
      have h1 : ∑ z : PosZ, measProb u Q z.val =
          ∑ z ∈ Finset.univ.filter (fun z : Z => 0 < measProb u Q z), measProb u Q z := by
        refine Finset.sum_bij (fun z _ => z.val)
          (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [h1]
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      have hle : measProb u Q z ≤ 0 := by
        simpa [Finset.mem_filter] using hz
      exact le_antisymm hle (hprob_nn z)
    rw [hpos_sum, hprob_tot]
  -- Helper: sums over PosZ equal sums over Z when multiplied by measProb u Q z
  have hsum_posZ (f : Z → ℝ) :
      ∑ z : PosZ, measProb u Q z.val * f z.val = ∑ z : Z, measProb u Q z * f z := by
    have h1 : ∑ z : PosZ, measProb u Q z.val * f z.val =
        ∑ z ∈ Finset.univ.filter (fun z : Z => 0 < measProb u Q z), measProb u Q z * f z :=
      Finset.sum_bij (fun z _ => z.val)
        (fun z _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.property⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun z hz => ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    have h0 : measProb u Q z = 0 := le_antisymm (by simpa [Finset.mem_filter] using hz) (hprob_nn z)
    simp [h0]
  -- Cover sets Cov b = { (z, s) | b - s ∈ A z }
  let Cov (b : Block d ν) : Finset Draw := Finset.univ.filter fun p => b - p.2 ∈ A p.1.val
  have hsum_Cov (b : Block d ν) (f : Z → Block d ν → ℝ) :
      ∑ p ∈ Cov b, wD p * f p.1.val (b - p.2) =
        (∑ z : Z, measProb u Q z * ∑ a ∈ A z, f z a) / (ν : ℝ) ^ d := by
    have h1 : ∑ p ∈ Cov b, wD p * f p.1.val (b - p.2) =
        ∑ p : Draw, if b - p.2 ∈ A p.1.val then (measProb u Q p.1.val * f p.1.val (b - p.2)) / (ν : ℝ) ^ d else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by
        by_cases hp : b - p.2 ∈ A p.1.val <;> simp [wD, hp, div_mul_eq_mul_div]
    rw [h1, Fintype.sum_prod_type]
    have hinner (z : PosZ) :
        ∑ s : Block d ν, (if b - s ∈ A z.val then (measProb u Q z.val * f z.val (b - s)) / (ν : ℝ) ^ d else 0) =
        (measProb u Q z.val * ∑ a ∈ A z.val, f z.val a) / (ν : ℝ) ^ d := by
      have hre : ∑ s : Block d ν, (if b - s ∈ A z.val then (measProb u Q z.val * f z.val (b - s)) / (ν : ℝ) ^ d else 0) =
          ∑ a : Block d ν, (if a ∈ A z.val then (measProb u Q z.val * f z.val a) / (ν : ℝ) ^ d else 0) :=
        Finset.sum_equiv (Equiv.subLeft b) (fun _ => by simp) (fun _ _ => rfl)
      rw [hre, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sum_div, ← Finset.mul_sum]
    simp_rw [hinner]
    rw [← Finset.sum_div]
    congr 1
    exact hsum_posZ (fun z => ∑ a ∈ A z, f z a)
  have hCov_prob (b : Block d ν) : evProb wD (Cov b) = θ := by
    have := hsum_Cov b (fun _ _ => 1)
    simpa [evProb, θ] using this
  have hCov_inter (b c : Block d ν) (f : Z → Block d ν → Block d ν → ℝ) :
      ∑ p ∈ Cov b ∩ Cov c, wD p * f p.1.val (b - p.2) (c - p.2) =
        (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + (c - b) ∈ A z), f z a (a + (c - b))) /
          (ν : ℝ) ^ d := by
    have h1 : ∑ p ∈ Cov b ∩ Cov c, wD p * f p.1.val (b - p.2) (c - p.2) =
        ∑ p : Draw, if b - p.2 ∈ A p.1.val ∧ c - p.2 ∈ A p.1.val then
          (measProb u Q p.1.val * f p.1.val (b - p.2) (c - p.2)) / (ν : ℝ) ^ d else 0 := by
      have hmem : Cov b ∩ Cov c = Finset.univ.filter (fun p : Draw => b - p.2 ∈ A p.1.val ∧ c - p.2 ∈ A p.1.val) := by
        ext p; simp [Cov]
      rw [hmem, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by
        by_cases hp : b - p.2 ∈ A p.1.val ∧ c - p.2 ∈ A p.1.val <;> simp [wD, hp, div_mul_eq_mul_div]
    rw [h1, Fintype.sum_prod_type]
    have hinner (z : PosZ) :
        ∑ s : Block d ν, (if b - s ∈ A z.val ∧ c - s ∈ A z.val then
          (measProb u Q z.val * f z.val (b - s) (c - s)) / (ν : ℝ) ^ d else 0) =
        (measProb u Q z.val * ∑ a ∈ (A z.val).filter (fun a => a + (c - b) ∈ A z.val), f z.val a (a + (c - b))) /
          (ν : ℝ) ^ d := by
      have hre : ∑ s : Block d ν, (if b - s ∈ A z.val ∧ c - s ∈ A z.val then
            (measProb u Q z.val * f z.val (b - s) (c - s)) / (ν : ℝ) ^ d else 0) =
          ∑ a : Block d ν, (if a ∈ A z.val ∧ a + (c - b) ∈ A z.val then
            (measProb u Q z.val * f z.val a (a + (c - b))) / (ν : ℝ) ^ d else 0) :=
        Finset.sum_equiv (Equiv.subLeft b) (fun _ => by simp) fun s _ => by
          have hsub : b - s + (c - b) = c - s := by abel
          simp [Equiv.subLeft_apply, hsub]
      rw [hre, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun a : Block d ν => a ∈ A z.val ∧ a + (c - b) ∈ A z.val) =
          (A z.val).filter fun a => a + (c - b) ∈ A z.val := by ext a; simp
      rw [hfilt, ← Finset.sum_div, ← Finset.mul_sum]
    simp_rw [hinner]
    rw [← Finset.sum_div]
    congr 1
    exact hsum_posZ (fun z => ∑ a ∈ (A z).filter (fun a => a + (c - b) ∈ A z), f z a (a + (c - b)))
  have hCov_sdiff (b c : Block d ν) (f : Z → Block d ν → ℝ) :
      ∑ p ∈ Cov b \ Cov c, wD p * f p.1.val (b - p.2) =
        (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + (c - b) ∉ A z), f z a) /
          (ν : ℝ) ^ d := by
    have h1 : ∑ p ∈ Cov b \ Cov c, wD p * f p.1.val (b - p.2) =
        ∑ p : Draw, if b - p.2 ∈ A p.1.val ∧ c - p.2 ∉ A p.1.val then
          (measProb u Q p.1.val * f p.1.val (b - p.2)) / (ν : ℝ) ^ d else 0 := by
      have hmem : Cov b \ Cov c = Finset.univ.filter (fun p : Draw => b - p.2 ∈ A p.1.val ∧ c - p.2 ∉ A p.1.val) := by
        ext p; simp [Cov]
      rw [hmem, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by
        by_cases hp : b - p.2 ∈ A p.1.val ∧ c - p.2 ∉ A p.1.val <;> simp [wD, hp, div_mul_eq_mul_div]
    rw [h1, Fintype.sum_prod_type]
    have hinner (z : PosZ) :
        ∑ s : Block d ν, (if b - s ∈ A z.val ∧ c - s ∉ A z.val then
          (measProb u Q z.val * f z.val (b - s)) / (ν : ℝ) ^ d else 0) =
        (measProb u Q z.val * ∑ a ∈ (A z.val).filter (fun a => a + (c - b) ∉ A z.val), f z.val a) /
          (ν : ℝ) ^ d := by
      have hre : ∑ s : Block d ν, (if b - s ∈ A z.val ∧ c - s ∉ A z.val then
            (measProb u Q z.val * f z.val (b - s)) / (ν : ℝ) ^ d else 0) =
          ∑ a : Block d ν, (if a ∈ A z.val ∧ a + (c - b) ∉ A z.val then
            (measProb u Q z.val * f z.val a) / (ν : ℝ) ^ d else 0) :=
        Finset.sum_equiv (Equiv.subLeft b) (fun _ => by simp) fun s _ => by
          have hsub : b - s + (c - b) = c - s := by abel
          simp [Equiv.subLeft_apply, hsub]
      rw [hre, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun a : Block d ν => a ∈ A z.val ∧ a + (c - b) ∉ A z.val) =
          (A z.val).filter fun a => a + (c - b) ∉ A z.val := by ext a; simp
      rw [hfilt, ← Finset.sum_div, ← Finset.mul_sum]
    simp_rw [hinner]
    rw [← Finset.sum_div]
    congr 1
    exact hsum_posZ (fun z => ∑ a ∈ (A z).filter (fun a => a + (c - b) ∉ A z), f z a)
  let qK (k : Block d ν) : ℝ :=
    (∑ z : Z, measProb u Q z * (((A z).filter fun a => a + k ∉ A z).card : ℝ)) / (ν : ℝ) ^ d
  have hCov_sdiff_prob (b c : Block d ν) : evProb wD (Cov b \ Cov c) = qK (c - b) := by
    have := hCov_sdiff b c (fun _ _ => 1)
    simpa [evProb, qK] using this
  have hqK_neg (k : Block d ν) : qK (-k) = qK k := by
    unfold qK
    congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    have h1 : ((A z).filter fun a => a + k ∈ A z).card = ((A z).filter fun a => a + -k ∈ A z).card := by
      refine Finset.card_bij (fun a _ => a + k)
        (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, by
          simpa [add_assoc] using (Finset.mem_filter.mp ha).1⟩)
        (fun _ _ _ _ h => add_right_cancel h)
        (fun b hb => ⟨b + -k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, by
          simpa [add_assoc] using (Finset.mem_filter.mp hb).1⟩, by abel⟩)
    have h2 : ((A z).filter fun a => a + k ∈ A z).card + ((A z).filter fun a => a + k ∉ A z).card = (A z).card :=
      Finset.card_filter_add_card_filter_not (s := A z) (p := fun a => a + k ∈ A z)
    have h3 : ((A z).filter fun a => a + -k ∈ A z).card + ((A z).filter fun a => a + -k ∉ A z).card = (A z).card :=
      Finset.card_filter_add_card_filter_not (s := A z) (p := fun a => a + -k ∈ A z)
    exact_mod_cast (by omega : ((A z).filter fun a => a + -k ∉ A z).card = ((A z).filter fun a => a + k ∉ A z).card)
  have hCov_union_prob (b c : Block d ν) : evProb wD (Cov b ∪ Cov c) = θ + qK (c - b) := by
    have hdisj : Disjoint (Cov c) (Cov b \ Cov c) := Finset.disjoint_sdiff
    have hunion : Cov b ∪ Cov c = Cov c ∪ (Cov b \ Cov c) := by
      ext p; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    unfold evProb
    rw [hunion, Finset.sum_union hdisj]
    exact congrArg₂ (· + ·) (hCov_prob c) (hCov_sdiff_prob b c)
  have hqK_nn (k : Block d ν) : 0 ≤ qK k :=
    div_nonneg (Finset.sum_nonneg fun z _ => mul_nonneg (hprob_nn z) (Nat.cast_nonneg _)) hν_pos.le
  -- Define single-block payoff term
  let single (z : Z) (a : Block d ν) : ℝ :=
    x * measNum u Q z a - measKin u hD hQ z a - measPair (β := β) (γ := γ) u Q z a a / 2
  -- For any m and X : Fin m → Draw, apply sys.glue_pieces to B_j(X)
  let Bfn {m : ℕ} (X : Fin m → Draw) (j : Fin m) : Finset (Block d ν) :=
    Finset.univ.filter fun a : Block d ν => first (Cov (a + (X j).2) : Set Draw) X j
  have hglue_X (m : ℕ) (X : Fin m → Draw) :
      (∑ b : Block d ν, gOne (Cov b : Set Draw) (fun p => single p.1.val (b - p.2)) X) +
      (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
        gTwo (Cov b : Set Draw) (Cov c : Set Draw)
          (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
          (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
            measNum u Q p₂.1.val (c - p₂.2)) X) / 2 +
      g.T * (∑ j : Fin m, sys.S (X j).1.val (Bfn X j)) ≤
      wrapTot g β γ x ((ν : ℝ) * h) +
      C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) +
        ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
          if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0) := by
    have hdisj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
        Disjoint ((Bfn X j₁).image (· + (X j₁).2)) ((Bfn X j₂).image (· + (X j₂).2)) := by
      intro j₁ j₂ hne
      refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
      obtain ⟨a₁, ha1, rfl⟩ := Finset.mem_image.mp hb1
      obtain ⟨a₂, ha2, heq⟩ := Finset.mem_image.mp hb2
      have hf1 := (Finset.mem_filter.mp ha1).2
      have hf2 := (Finset.mem_filter.mp ha2).2
      rw [heq] at hf2
      exact hne (first_unique hf1 hf2)
    have hgp := sys.glue_pieces m (fun j => (X j).1.val) (fun j => (X j).2) (Bfn X)
      (fun j => (X j).1.property) hdisj
    -- Rewrite LHS of hgp into gOne + gTwo/2 + g.T * ∑ S
    have hlhs_eq :
        (∑ j : Fin m, (x * (∑ a ∈ Bfn X j, measNum u Q (X j).1.val a) -
            (∑ a ∈ Bfn X j, measKin u hD hQ (X j).1.val a) -
            (∑ a ∈ Bfn X j, ∑ a' ∈ Bfn X j, measPair (β := β) (γ := γ) u Q (X j).1.val a a') / 2 +
            g.T * sys.S (X j).1.val (Bfn X j))) +
        (∑ j₁ : Fin m, ∑ j₂ : Fin m, if j₁ ≠ j₂ then
          ∑ a ∈ Bfn X j₁, ∑ a' ∈ Bfn X j₂,
            torLowKac g β γ h ((a + (X j₁).2) - (a' + (X j₂).2)) *
              measNum u Q (X j₁).1.val a * measNum u Q (X j₂).1.val a'
          else 0) / 2 =
        (∑ b : Block d ν, gOne (Cov b : Set Draw) (fun p => single p.1.val (b - p.2)) X) +
        (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
          gTwo (Cov b : Set Draw) (Cov c : Set Draw)
            (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
            (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
              measNum u Q p₂.1.val (c - p₂.2)) X) / 2 +
        g.T * (∑ j : Fin m, sys.S (X j).1.val (Bfn X j)) := by
      -- Reindex a ∈ Bfn X j as b = a + (X j).2 (so a = b - (X j).2 and first (Cov b) X j)!
      have hre1 (j : Fin m) (f : Block d ν → ℝ) :
          ∑ a ∈ Bfn X j, f a = ∑ b : Block d ν, if first (Cov b : Set Draw) X j then f (b - (X j).2) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun a _ => a + (X j).2)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
          (fun _ _ _ _ h => add_right_cancel h)
          (fun b hb => ⟨b - (X j).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [sub_add_cancel] using (Finset.mem_filter.mp hb).2⟩, sub_add_cancel b _⟩)
          (fun a _ => by simp)
      have hsingle_j (j : Fin m) :
          x * (∑ a ∈ Bfn X j, measNum u Q (X j).1.val a) -
            (∑ a ∈ Bfn X j, measKin u hD hQ (X j).1.val a) -
            (∑ a ∈ Bfn X j, ∑ a' ∈ Bfn X j, measPair (β := β) (γ := γ) u Q (X j).1.val a a') / 2 =
          (∑ b : Block d ν, if first (Cov b : Set Draw) X j then single (X j).1.val (b - (X j).2) else 0) +
          (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
            if first (Cov b : Set Draw) X j ∧ first (Cov c : Set Draw) X j then
              -measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (c - (X j).2) else 0) / 2 := by
        rw [hre1 j, hre1 j]
        have hpair_split : ∑ a ∈ Bfn X j, ∑ a' ∈ Bfn X j, measPair (β := β) (γ := γ) u Q (X j).1.val a a' =
            (∑ b : Block d ν, if first (Cov b : Set Draw) X j then
              measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (b - (X j).2) else 0) +
            ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
              if first (Cov b : Set Draw) X j ∧ first (Cov c : Set Draw) X j then
                measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (c - (X j).2) else 0 := by
          rw [hre1 j]
          simp_rw [hre1 j]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : first (Cov b : Set Draw) X j
          · simp only [hb, ite_true, true_and]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
            simp [hb]
          · simp [hb]
        rw [hpair_split, add_div]
        have hneg_sum : (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
            if first (Cov b : Set Draw) X j ∧ first (Cov c : Set Draw) X j then
              -measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (c - (X j).2) else 0) =
            -(∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
              if first (Cov b : Set Draw) X j ∧ first (Cov c : Set Draw) X j then
                measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (c - (X j).2) else 0) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun b _ => by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun c _ => by split_ifs <;> simp
        rw [hneg_sum]
        have hcomb : x * (∑ b : Block d ν, if first (Cov b : Set Draw) X j then measNum u Q (X j).1.val (b - (X j).2) else 0) -
              (∑ b : Block d ν, if first (Cov b : Set Draw) X j then measKin u hD hQ (X j).1.val (b - (X j).2) else 0) -
              (∑ b : Block d ν, if first (Cov b : Set Draw) X j then measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (b - (X j).2) else 0) / 2 =
            ∑ b : Block d ν, if first (Cov b : Set Draw) X j then single (X j).1.val (b - (X j).2) else 0 := by
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => by unfold single; split_ifs <;> ring
        linarith
      have hcross_eq : (∑ j₁ : Fin m, ∑ j₂ : Fin m, if j₁ ≠ j₂ then
            ∑ a ∈ Bfn X j₁, ∑ a' ∈ Bfn X j₂,
              torLowKac g β γ h ((a + (X j₁).2) - (a' + (X j₂).2)) *
                measNum u Q (X j₁).1.val a * measNum u Q (X j₂).1.val a'
            else 0) =
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
            ∑ j₁ : Fin m, ∑ j₂ : Fin m,
              if j₁ ≠ j₂ ∧ first (Cov b : Set Draw) X j₁ ∧ first (Cov c : Set Draw) X j₂ then
                (torLowKac g β γ h (c - b) * measNum u Q (X j₁).1.val (b - (X j₁).2)) *
                  measNum u Q (X j₂).1.val (c - (X j₂).2)
              else 0 := by
        have hstep (j₁ j₂ : Fin m) :
            (if j₁ ≠ j₂ then ∑ a ∈ Bfn X j₁, ∑ a' ∈ Bfn X j₂,
              torLowKac g β γ h ((a + (X j₁).2) - (a' + (X j₂).2)) *
                measNum u Q (X j₁).1.val a * measNum u Q (X j₂).1.val a' else 0) =
            ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
              if j₁ ≠ j₂ ∧ first (Cov b : Set Draw) X j₁ ∧ first (Cov c : Set Draw) X j₂ then
                (torLowKac g β γ h (c - b) * measNum u Q (X j₁).1.val (b - (X j₁).2)) *
                  measNum u Q (X j₂).1.val (c - (X j₂).2) else 0 := by
          by_cases hne : j₁ ≠ j₂
          · rw [ite_eq_left hne, hre1 j₁]
            simp_rw [hre1 j₂]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hdiag : (if first (Cov b : Set Draw) X j₁ then
                if first (Cov b : Set Draw) X j₂ then
                  torLowKac g β γ h (b - (X j₁).2 + (X j₁).2 - (b - (X j₂).2 + (X j₂).2)) *
                    measNum u Q (X j₁).1.val (b - (X j₁).2) * measNum u Q (X j₂).1.val (b - (X j₂).2)
                else 0 else 0) = 0 := by
              split_ifs with h1 h2
              · exfalso; exact hne (first_unique h1 h2)
              · rfl
              · rfl
            rw [show (if first (Cov b : Set Draw) X j₁ then ∑ c : Block d ν,
                if first (Cov c : Set Draw) X j₂ then
                  torLowKac g β γ h (b - (X j₁).2 + (X j₁).2 - (c - (X j₂).2 + (X j₂).2)) *
                    measNum u Q (X j₁).1.val (b - (X j₁).2) * measNum u Q (X j₂).1.val (c - (X j₂).2)
                else 0 else 0) =
                ∑ c : Block d ν, if first (Cov b : Set Draw) X j₁ then
                  if first (Cov c : Set Draw) X j₂ then
                    torLowKac g β γ h (b - (X j₁).2 + (X j₁).2 - (c - (X j₂).2 + (X j₂).2)) *
                      measNum u Q (X j₁).1.val (b - (X j₁).2) * measNum u Q (X j₂).1.val (c - (X j₂).2)
                  else 0 else 0 by split_ifs <;> simp]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hdiag, zero_add]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [hne, true_and, sub_add_cancel]
            have hsym : torLowKac g β γ h (b - c) = torLowKac g β γ h (c - b) := by
              rw [← hJ_symm (c - b), neg_sub]
            by_cases h1 : first (Cov b : Set Draw) X j₁ <;> by_cases h2 : first (Cov c : Set Draw) X j₂ <;>
              simp [hne, h1, h2, hsym]
          · simp only [hne, ite_false, false_and, Finset.sum_const_zero]
        simp_rw [hstep]
        have hsw1 : ∀ j₁ : Fin m,
            (∑ j₂ : Fin m, ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
              if j₁ ≠ j₂ ∧ first (Cov b : Set Draw) X j₁ ∧ first (Cov c : Set Draw) X j₂ then
                (torLowKac g β γ h (c - b) * measNum u Q (X j₁).1.val (b - (X j₁).2)) *
                  measNum u Q (X j₂).1.val (c - (X j₂).2) else 0) =
            ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b, ∑ j₂ : Fin m,
              if j₁ ≠ j₂ ∧ first (Cov b : Set Draw) X j₁ ∧ first (Cov c : Set Draw) X j₂ then
                (torLowKac g β γ h (c - b) * measNum u Q (X j₁).1.val (b - (X j₁).2)) *
                  measNum u Q (X j₂).1.val (c - (X j₂).2) else 0 := fun j₁ => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        simp_rw [hsw1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      -- Assemble all pieces via gOne and gTwo_split
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsingle_j, Finset.sum_add_distrib,
        ← Finset.sum_div, hcross_eq]
      have hg1 : (∑ j : Fin m, ∑ b : Block d ν, if first (Cov b : Set Draw) X j then
            single (X j).1.val (b - (X j).2) else 0) =
          ∑ b : Block d ν, gOne (Cov b : Set Draw) (fun p => single p.1.val (b - p.2)) X := by
        rw [Finset.sum_comm]; rfl
      have hg2 : (∑ j : Fin m, ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
            if first (Cov b : Set Draw) X j ∧ first (Cov c : Set Draw) X j then
              -measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (c - (X j).2) else 0) +
          (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
            if j₁ ≠ j₂ ∧ first (Cov b : Set Draw) X j₁ ∧ first (Cov c : Set Draw) X j₂ then
              (torLowKac g β γ h (c - b) * measNum u Q (X j₁).1.val (b - (X j₁).2)) *
                measNum u Q (X j₂).1.val (c - (X j₂).2) else 0) =
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
            gTwo (Cov b : Set Draw) (Cov c : Set Draw)
              (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
              (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
                measNum u Q p₂.1.val (c - p₂.2)) X := by
        have hswap : (∑ j : Fin m, ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
              if first (Cov b : Set Draw) X j ∧ first (Cov c : Set Draw) X j then
                -measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (c - (X j).2) else 0) =
            ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b, ∑ j : Fin m,
              if first (Cov b : Set Draw) X j ∧ first (Cov c : Set Draw) X j then
                -measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (c - (X j).2) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        rw [hswap, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [gTwo_split]
      rw [hg1]
      linarith [show ((∑ j : Fin m, ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
          if first (Cov b : Set Draw) X j ∧ first (Cov c : Set Draw) X j then
            -measPair (β := β) (γ := γ) u Q (X j).1.val (b - (X j).2) (c - (X j).2) else 0) +
        (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b, ∑ j₁ : Fin m, ∑ j₂ : Fin m,
          if j₁ ≠ j₂ ∧ first (Cov b : Set Draw) X j₁ ∧ first (Cov c : Set Draw) X j₂ then
            (torLowKac g β γ h (c - b) * measNum u Q (X j₁).1.val (b - (X j₁).2)) *
              measNum u Q (X j₂).1.val (c - (X j₂).2) else 0)) / 2 =
        (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
          gTwo (Cov b : Set Draw) (Cov c : Set Draw)
            (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
            (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
              measNum u Q p₂.1.val (c - p₂.2)) X) / 2 by rw [hg2]]
    -- Bound boundary count by mismatch pairs (b, c)
    have hbd_le : (∑ j : Fin m, ((torBoundary (Bfn X j)).card : ℝ)) ≤
        ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
          if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0 := by
      have h1 (j : Fin m) : ((torBoundary (Bfn X j)).card : ℝ) ≤
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
            if first (Cov b : Set Draw) X j ∧ ¬ first (Cov c : Set Draw) X j then (1 : ℝ) else 0 := by
        have hcard : (torBoundary (Bfn X j)).card =
            ∑ a ∈ Bfn X j, if ∃ a' : Block d ν, TorNb a a' ∧ a' ∉ Bfn X j then 1 else 0 := by
          unfold torBoundary; rw [Finset.card_filter]
        rw [hcard, Nat.cast_sum]
        have hre (f : Block d ν → ℝ) : ∑ a ∈ Bfn X j, f a =
            ∑ b : Block d ν, if first (Cov b : Set Draw) X j then f (b - (X j).2) else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_bij (fun a _ => a + (X j).2)
            (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
            (fun _ _ _ _ h => add_right_cancel h)
            (fun b hb => ⟨b - (X j).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [sub_add_cancel] using (Finset.mem_filter.mp hb).2⟩, sub_add_cancel b _⟩)
            (fun a _ => by simp)
        simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
        rw [hre]
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hb : first (Cov b : Set Draw) X j
        · simp only [hb, ite_true, true_and]
          by_cases hex : ∃ a', TorNb (b - (X j).2) a' ∧ a' ∉ Bfn X j
          · rw [ite_eq_left hex]
            obtain ⟨a', hnb, ha'_not⟩ := hex
            let c := a' + (X j).2
            have hnbc : TorNb b c := ⟨fun heq => hnb.1 (by
              have : b - (X j).2 = a' := by rw [heq]; simp [c]
              exact this), by
              have htr := torDist_add_right (b - (X j).2) a' (X j).2
              rw [sub_add_cancel] at htr
              exact htr.le.trans hnb.2⟩
            have hc_not : ¬ first (Cov c : Set Draw) X j := fun hf =>
              ha'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
            have hle := Finset.single_le_sum
              (f := fun c' => if ¬ first (Cov c' : Set Draw) X j then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hnbc⟩)
            simpa [hc_not] using hle
          · rw [ite_eq_right hex]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
        · simp only [hb, ite_false, false_and, Finset.sum_const_zero, le_rfl]
      calc (∑ j : Fin m, ((torBoundary (Bfn X j)).card : ℝ))
          ≤ ∑ j : Fin m, ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
              if first (Cov b : Set Draw) X j ∧ ¬ first (Cov c : Set Draw) X j then (1 : ℝ) else 0 :=
            Finset.sum_le_sum fun j _ => h1 j
        _ = ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
              ∑ j : Fin m, if first (Cov b : Set Draw) X j ∧ ¬ first (Cov c : Set Draw) X j then (1 : ℝ) else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ ≤ _ := Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => by
            by_cases hex : ∃ j : Fin m, first (Cov b : Set Draw) X j ∧ ¬ first (Cov c : Set Draw) X j
            · obtain ⟨j₀, hj0_b, hj0_c⟩ := hex
              have hdiff : ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) :=
                ⟨j₀, by tauto⟩
              rw [ite_eq_left hdiff, Finset.sum_eq_single j₀]
              · simp [hj0_b, hj0_c]
              · intro j _ hne
                rw [ite_eq_right (fun h => hne (first_unique h.1 hj0_b))]
              · intro h; exact absurd (Finset.mem_univ j₀) h
            · push Not at hex
              have h0 : ∑ j : Fin m, (if first (Cov b : Set Draw) X j ∧ ¬ first (Cov c : Set Draw) X j then (1 : ℝ) else 0) = 0 :=
                Finset.sum_eq_zero fun j _ => ite_eq_right fun h => h.2 (hex j h.1)
              rw [h0]; split_ifs <;> norm_num
    rw [← hlhs_eq]
    exact hgp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hbd_le) (by positivity)))
  -- Shearer entropy lower bound for each m!
  have hshearer_m (m : ℕ) :
      (∑ j ∈ Finset.range m, (1 - θ) ^ j) * (∑ z : Z, measProb u Q z * sys.S z (A z)) ≤
        ∑ X : Fin m → Draw, prodW wD X * ∑ j : Fin m, sys.S (X j).1.val (Bfn X j) := by
    have hswap : ∑ X : Fin m → Draw, prodW wD X * ∑ j : Fin m, sys.S (X j).1.val (Bfn X j) =
        ∑ j : Fin m, ∑ X : Fin m → Draw, prodW wD X * sys.S (X j).1.val (Bfn X j) := by
      simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap, Finset.sum_mul, Finset.sum_range]
    refine Finset.sum_le_sum fun j _ => ?_
    -- Split X : Fin m → Draw into (X j, Y_before : Fin j.val → Draw, Y_after : Fin (m - 1 - j.val) → Draw)
    -- Simpler: use Fin.insertNth / Equiv splitting at j and integrating out coordinates > j!
    let e_split : (Fin m → Draw) ≃ Draw × ({i : Fin m // i < j} → Draw) × ({i : Fin m // j < i} → Draw) :=
      { toFun := fun X => (X j, fun i => X i.val, fun i => X i.val)
        invFun := fun ⟨p, Y, Z'⟩ i =>
          if h1 : i = j then p
          else if h2 : i < j then Y ⟨i, h2⟩
          else Z' ⟨i, lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h1)⟩
        left_inv := fun X => by
          funext i; dsimp only; split_ifs with h1 h2
          · subst h1; rfl
          · rfl
          · rfl
        right_inv := fun ⟨p, Y, Z'⟩ => by
          refine Prod.ext (by simp) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
          · simp [ne_of_lt i.property, i.property]
          · simp [ne_of_gt i.property, not_lt.mpr i.property.le] }
    have hprod_split (X : Fin m → Draw) :
        prodW wD X = wD (X j) * (∏ i : {i : Fin m // i < j}, wD (X i.val)) *
          (∏ i : {i : Fin m // j < i}, wD (X i.val)) := by
      unfold prodW
      rw [← Finset.mul_prod_erase Finset.univ (fun i => wD (X i)) (Finset.mem_univ j), mul_assoc]
      congr 1
      have hpart : Finset.univ.erase j =
          (Finset.univ.filter fun i : Fin m => i < j) ∪ (Finset.univ.filter fun i : Fin m => j < i) := by
        ext i; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]; exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin m => i < j)
          (Finset.univ.filter fun i : Fin m => j < i) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => (h1.trans h2).false
      rw [hpart, Finset.prod_union hdisj]
      congr 1
      · exact (Finset.prod_coe_sort (Finset.univ.filter fun i : Fin m => i < j) fun i => wD (X i)).symm.trans
          (Finset.prod_bij (fun i _ => ⟨i.val, (Finset.mem_filter.mp i.property).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun i _ => ⟨⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl))
      · exact (Finset.prod_coe_sort (Finset.univ.filter fun i : Fin m => j < i) fun i => wD (X i)).symm.trans
          (Finset.prod_bij (fun i _ => ⟨i.val, (Finset.mem_filter.mp i.property).2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun i _ => ⟨⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl))
    -- Reindex sum via e_split and integrate out Z' (sums to 1)
    have hsum_eq : ∑ X : Fin m → Draw, prodW wD X * sys.S (X j).1.val (Bfn X j) =
        ∑ p : Draw, wD p * ∑ Y : {i : Fin m // i < j} → Draw,
          (∏ i : {i : Fin m // i < j}, wD (Y i)) *
            sys.S p.1.val ((A p.1.val).filter fun a => ∀ i : {i : Fin m // i < j}, Y i ∉ Cov (a + p.2)) := by
      have hre := Fintype.sum_equiv e_split (fun X => prodW wD X * sys.S (X j).1.val (Bfn X j))
        (fun q => wD q.1 * (∏ i, wD (q.2.1 i)) * (∏ i, wD (q.2.2 i)) *
          sys.S q.1.1.val ((A q.1.1.val).filter fun a => ∀ i, q.2.1 i ∉ Cov (a + q.1.2)))
        (fun X => by
          rw [hprod_split X]
          congr 2
          ext a
          simp only [Bfn, Finset.mem_filter, Finset.mem_univ, true_and, first, e_split,
            Equiv.coe_fn_mk, Finset.mem_coe, Cov]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1, fun i => h2 i.val i.property⟩
          · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1, fun j' hj' => h2 ⟨j', hj'⟩⟩)
      rw [hre, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have hZ_sum : ∑ Z' : {i : Fin m // j < i} → Draw, ∏ i, wD (Z' i) = 1 := by
        rw [← Fintype.prod_sum (fun (_ : {i : Fin m // j < i}) d => wD d)]
        simp [hwD_tot]
      have hfac : ∀ Z' : {i : Fin m // j < i} → Draw,
          wD p * (∏ i, wD (Y i)) * (∏ i, wD (Z' i)) *
            sys.S p.1.val ((A p.1.val).filter fun a => ∀ i, Y i ∉ Cov (a + p.2)) =
          (∏ i, wD (Z' i)) * (wD p * ((∏ i, wD (Y i)) *
            sys.S p.1.val ((A p.1.val).filter fun a => ∀ i, Y i ∉ Cov (a + p.2)))) := fun _ => by ring
      simp_rw [hfac, ← Finset.sum_mul, hZ_sum, one_mul]
    rw [hsum_eq]
    -- Apply QuantumVDW.shearer for each fixed p : Draw!
    have hsh_p (p : Draw) :
        (1 - θ) ^ j.val * sys.S p.1.val (A p.1.val) ≤
          ∑ Y : {i : Fin m // i < j} → Draw, (∏ i, wD (Y i)) *
            sys.S p.1.val ((A p.1.val).filter fun a => ∀ i, Y i ∉ Cov (a + p.2)) := by
      have hcard_lt : Fintype.card {i : Fin m // i < j} = j.val := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ.filter fun i : Fin m => i < j) =
            (Finset.range j.val).attach.map ⟨fun k => ⟨k.val, Nat.lt_trans (Finset.mem_range.mp k.property) j.isLt⟩,
              fun _ _ h => Subtype.ext (congrArg Fin.val h)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
            Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_range]
          exact ⟨fun hi => ⟨i.val, hi, Fin.ext rfl⟩, fun ⟨k, hk, heq⟩ => by rw [← heq]; exact hk⟩
        rw [hfilt, Finset.card_map, Finset.card_attach, Finset.card_range]
      have hshe := QuantumVDW.shearer (f := sys.S p.1.val) (sys.ent_empty p.1.val)
        (fun A₁ A₂ a h1 h2 => submodular_of_ssa (sys.ent_ssa p.1.val) A₁ A₂ a h1 h2)
        Finset.univ (fun Y : {i : Fin m // i < j} → Draw => ∏ i, wD (Y i))
        (fun Y _ => Finset.prod_nonneg fun _ _ => hwD_nn _)
        (fun Y => (A p.1.val).filter fun a => ∀ i, Y i ∉ Cov (a + p.2))
        ((1 - θ) ^ j.val) (A p.1.val) (fun a ha => by
          have hmem : ∀ Y : {i : Fin m // i < j} → Draw,
              (a ∈ (A p.1.val).filter fun b => ∀ i, Y i ∉ Cov (b + p.2)) ↔
                ∀ i, Y i ∈ (Cov (a + p.2))ᶜ := fun Y => by
            simp [ha]
          have hrew : ∑ Y : {i : Fin m // i < j} → Draw,
              (if a ∈ (A p.1.val).filter fun b => ∀ i, Y i ∉ Cov (b + p.2) then ∏ i, wD (Y i) else 0) =
              ∑ Y : {i : Fin m // i < j} → Draw, ∏ i, (if Y i ∈ (Cov (a + p.2))ᶜ then wD (Y i) else 0) := by
            refine Finset.sum_congr rfl fun Y _ => ?_
            by_cases hY : ∀ i, Y i ∈ (Cov (a + p.2))ᶜ
            · rw [ite_eq_left ((hmem Y).mpr hY)]
              exact Finset.prod_congr rfl fun i _ => (ite_eq_left (hY i)).symm
            · rw [ite_eq_right (fun h => hY ((hmem Y).mp h))]
              push Not at hY
              obtain ⟨i₀, hi₀⟩ := hY
              symm; exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
          rw [hrew, ← Fintype.prod_sum (fun (_ : {i : Fin m // i < j}) d =>
            if d ∈ (Cov (a + p.2))ᶜ then wD d else 0)]
          have h1c : ∑ d : Draw, (if d ∈ (Cov (a + p.2))ᶜ then wD d else 0) = 1 - θ := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            have hadd : evProb wD (Cov (a + p.2)) + ∑ d ∈ (Cov (a + p.2))ᶜ, wD d = 1 := by
              unfold evProb; rw [Finset.sum_add_sum_compl]; exact hwD_tot
            rw [hCov_prob] at hadd; linarith
          simp only [h1c, Finset.prod_const, Finset.card_univ, hcard_lt])
      refine hshe.trans (le_of_eq (Finset.sum_congr rfl fun Y _ => ?_))
      congr 2; exact Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
    calc (1 - θ) ^ j.val * (∑ z : Z, measProb u Q z * sys.S z (A z))
        = ∑ p : Draw, wD p * ((1 - θ) ^ j.val * sys.S p.1.val (A p.1.val)) := by
          rw [Fintype.sum_prod_type, ← hsum_posZ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [wD, Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
          field_simp [hν_pos.ne']
      _ ≤ _ := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hsh_p p) (hwD_nn p)
  -- Average hglue_X over X : Fin m → Draw and take m → ∞!
  have hlim_ineq :
      (∑ b : Block d ν, (∑ p ∈ Cov b, wD p * single p.1.val (b - p.2)) / θ) +
      (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
        ((∑ p ∈ Cov b ∩ Cov c, wD p * (-measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))) +
         (∑ p ∈ Cov b \ Cov c, wD p * (torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))) *
           ((∑ p ∈ Cov c, wD p * measNum u Q p.1.val (c - p.2)) / θ) +
         (∑ p ∈ Cov c \ Cov b, wD p * measNum u Q p.1.val (c - p.2)) *
           ((∑ p ∈ Cov b, wD p * (torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))) / θ)) /
          (θ + qK (c - b))) / 2 +
      g.T * ((1 / θ) * (∑ z : Z, measProb u Q z * sys.S z (A z))) ≤
      wrapTot g β γ x ((ν : ℝ) * h) +
      C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W_bar / θ) := by
    have hL1 : Tendsto (fun m : ℕ =>
        ∑ X : Fin m → Draw, prodW wD X *
          (∑ b : Block d ν, gOne (Cov b : Set Draw) (fun p => single p.1.val (b - p.2)) X)) atTop
        (𝓝 (∑ b : Block d ν, (∑ p ∈ Cov b, wD p * single p.1.val (b - p.2)) / θ)) := by
      have hrew (m : ℕ) : (∑ X : Fin m → Draw, prodW wD X *
          ∑ b : Block d ν, gOne (Cov b : Set Draw) (fun p => single p.1.val (b - p.2)) X) =
          ∑ b : Block d ν, ∑ X : Fin m → Draw, prodW wD X *
            gOne (Cov b : Set Draw) (fun p => single p.1.val (b - p.2)) X := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      simp_rw [hrew]
      refine tendsto_finsetSum _ fun b _ => ?_
      simpa [hCov_prob b] using tendsto_mean_gOne_fin wD hwD_nn hwD_tot (Cov b)
        (fun p => single p.1.val (b - p.2)) (by rw [hCov_prob b]; exact hθ_pos)
    have hL2 : Tendsto (fun m : ℕ =>
        (∑ X : Fin m → Draw, prodW wD X *
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
            gTwo (Cov b : Set Draw) (Cov c : Set Draw)
              (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
              (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
                measNum u Q p₂.1.val (c - p₂.2)) X) / 2) atTop
        (𝓝 ((∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
          ((∑ p ∈ Cov b ∩ Cov c, wD p * (-measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))) +
           (∑ p ∈ Cov b \ Cov c, wD p * (torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))) *
             ((∑ p ∈ Cov c, wD p * measNum u Q p.1.val (c - p.2)) / θ) +
           (∑ p ∈ Cov c \ Cov b, wD p * measNum u Q p.1.val (c - p.2)) *
             ((∑ p ∈ Cov b, wD p * (torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))) / θ)) /
            (θ + qK (c - b))) / 2)) := by
      have hrew (m : ℕ) : (∑ X : Fin m → Draw, prodW wD X *
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
            gTwo (Cov b : Set Draw) (Cov c : Set Draw)
              (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
              (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
                measNum u Q p₂.1.val (c - p₂.2)) X) =
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b, ∑ X : Fin m → Draw, prodW wD X *
            gTwo (Cov b : Set Draw) (Cov c : Set Draw)
              (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
              (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
                measNum u Q p₂.1.val (c - p₂.2)) X := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      simp_rw [hrew]
      refine (tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun c _ => ?_).div_const 2
      simpa [hCov_prob b, hCov_prob c, hCov_union_prob b c] using
        tendsto_mean_gTwo_fin wD hwD_nn hwD_tot (Cov b) (Cov c)
          (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
          (fun p => torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))
          (fun p => measNum u Q p.1.val (c - p.2))
          (by rw [hCov_prob b]; exact hθ_pos) (by rw [hCov_prob c]; exact hθ_pos)
    have hL3 : Tendsto (fun m : ℕ =>
        g.T * ((∑ j ∈ Finset.range m, (1 - θ) ^ j) * (∑ z : Z, measProb u Q z * sys.S z (A z)))) atTop
        (𝓝 (g.T * ((1 / θ) * (∑ z : Z, measProb u Q z * sys.S z (A z))))) :=
      ((tendsto_geom hθ_pos hθ_le1).mul_const _).const_mul g.T
    refine le_of_tendsto ((hL1.add hL2).add hL3) (.of_forall fun m => ?_)
    -- Bound for each m by summing hglue_X over X weighted by prodW wD X!
    have havg_X := Finset.sum_le_sum fun X (_ : X ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hglue_X m X) (prodW_nonneg wD hwD_nn X)
    have hbd_m : ∑ X : Fin m → Draw, prodW wD X *
        (∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
          if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0) ≤
        2 * (3 : ℝ) ^ d * W_bar / θ := by
      have hrew : (∑ X : Fin m → Draw, prodW wD X *
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
            if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0) =
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
            ∑ X : Fin m → Draw, prodW wD X *
              if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0 := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      rw [hrew]
      have hterm (b : Block d ν) (c : Block d ν) (hc : TorNb b c) :
          (∑ X : Fin m → Draw, prodW wD X *
            if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0) ≤
          2 * (W_bar / (ν : ℝ) ^ d) / θ := by
        refine (differ_le_fin wD hwD_nn hwD_tot (Cov b) (Cov c) (by rw [hCov_prob b]; exact hθ_pos) m).trans ?_
        rw [hCov_prob b, hCov_sdiff_prob b c, hCov_sdiff_prob c b, ← neg_sub c b, hqK_neg]
        refine div_le_div_of_nonneg_right ?_ hθ_pos.le
        have hqle : qK (c - b) ≤ W_bar / (ν : ℝ) ^ d := by
          refine div_le_div_of_nonneg_right (hmiss (c - b) ?_) hν_pos.le
          have heq : torDist (c - b) 0 = torDist b c := by
            rw [torDist_symm b c]; have := torDist_add_right (c - b) 0 b; simpa using this.symm
          rw [heq]; exact hc.2.trans hR_range
        linarith
      have hnb_card (b : Block d ν) : (Finset.univ.filter fun c : Block d ν => TorNb b c).card ≤ 3 ^ d := by
        let f : Site d → Block d ν := fun s => b + torProj ν s
        have hsub : (Finset.univ.filter fun c : Block d ν => TorNb b c) ⊆ (radiusSet d 1).image f := by
          intro c hc
          obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift b) c
          refine Finset.mem_image.mpr ⟨t - torLift b, ?_, ?_⟩
          · rw [mem_radius]; intro a
            have h1 := htdist a; rw [torProj_torLift] at h1
            have h2 := torDist_le_iff.mp (Finset.mem_filter.mp hc).2.2 a
            have hsym : torCoord (c a - b a) = torCoord (b a - c a) := by rw [← neg_sub, torCoord_neg]
            simp only [Pi.sub_apply]; rw [abs_le]; omega
          · funext a; have := congrFun htproj a
            simp only [f, torProj, Pi.add_apply, Pi.sub_apply] at this ⊢
            rw [← this]; simp [torLift]
        calc _ ≤ ((radiusSet d 1).image f).card := Finset.card_le_card hsub
          _ ≤ (radiusSet d 1).card := Finset.card_image_le
          _ = 3 ^ d := by simp [radiusSet, Pi.card_Icc, Int.card_Icc]
      calc ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c), _
          ≤ ∑ b : Block d ν, ∑ _c ∈ Finset.univ.filter (fun c => TorNb b c), (2 * (W_bar / (ν : ℝ) ^ d) / θ) :=
            Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c hc => hterm b c (Finset.mem_filter.mp hc).2
        _ ≤ ∑ _b : Block d ν, (3 : ℝ) ^ d * (2 * (W_bar / (ν : ℝ) ^ d) / θ) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnb_card b) (by positivity)
        _ = 2 * (3 : ℝ) ^ d * W_bar / θ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
              Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            field_simp [hν_pos.ne', hθ_pos.ne']
    have hsh_gT := mul_le_mul_of_nonneg_left (hshearer_m m) g.temp_nonneg
    have hlhs_avg : ∑ X : Fin m → Draw, prodW wD X *
        ((∑ b : Block d ν, gOne (Cov b : Set Draw) (fun p => single p.1.val (b - p.2)) X) +
         (∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
           gTwo (Cov b : Set Draw) (Cov c : Set Draw)
             (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
             (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
               measNum u Q p₂.1.val (c - p₂.2)) X) / 2 +
         g.T * ∑ j : Fin m, sys.S (X j).1.val (Bfn X j)) =
        (∑ X : Fin m → Draw, prodW wD X *
          ∑ b : Block d ν, gOne (Cov b : Set Draw) (fun p => single p.1.val (b - p.2)) X) +
        (∑ X : Fin m → Draw, prodW wD X *
          ∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
            gTwo (Cov b : Set Draw) (Cov c : Set Draw)
              (fun p => -measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))
              (fun p₁ p₂ => (torLowKac g β γ h (c - b) * measNum u Q p₁.1.val (b - p₁.2)) *
                measNum u Q p₂.1.val (c - p₂.2)) X) / 2 +
        g.T * ∑ X : Fin m → Draw, prodW wD X * ∑ j : Fin m, sys.S (X j).1.val (Bfn X j) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · congr 1
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun X _ => by ring
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun X _ => by ring
    have hrhs_avg : ∑ X : Fin m → Draw, prodW wD X *
        (wrapTot g β γ x ((ν : ℝ) * h) +
         C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) +
           ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
             if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0)) =
        wrapTot g β γ x ((ν : ℝ) * h) +
        C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) +
          ∑ X : Fin m → Draw, prodW wD X *
            ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
              if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0) := by
      have h1 : ∀ X : Fin m → Draw, prodW wD X *
          (wrapTot g β γ x ((ν : ℝ) * h) +
           C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) +
             ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
               if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0)) =
          prodW wD X * (wrapTot g β γ x ((ν : ℝ) * h) + C_cor * h ^ (d - 1) * (ν : ℝ) ^ (d - 1)) +
          C_cor * h ^ (d - 1) * (prodW wD X *
            ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
              if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0) :=
        fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, prodW_sum wD hwD_tot m, one_mul]
      ring
    rw [hlhs_avg, hrhs_avg] at havg_X
    have hrhs_le : wrapTot g β γ x ((ν : ℝ) * h) +
        C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) +
          ∑ X : Fin m → Draw, prodW wD X *
            ∑ b : Block d ν, ∑ c ∈ Finset.univ.filter (fun c => TorNb b c),
              if ∃ j : Fin m, ¬ (first (Cov b : Set Draw) X j ↔ first (Cov c : Set Draw) X j) then (1 : ℝ) else 0) ≤
        wrapTot g β γ x ((ν : ℝ) * h) +
        C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W_bar / θ) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hbd_m) (by positivity))
    linarith [havg_X, hsh_gT, hrhs_le]
  -- Multiply hlim_ineq by θ > 0 and compare pair terms with phaseFreeEnergy!
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  have hmul_θ := mul_le_mul_of_nonneg_left hlim_ineq hθ_pos.le
  -- Simplify single-block and entropy terms after multiplying by θ
  have hsingle_θ : θ * (∑ b : Block d ν, (∑ p ∈ Cov b, wD p * single p.1.val (b - p.2)) / θ) =
      ∑ z : Z, measProb u Q z * ∑ a ∈ A z, single z a := by
    simp_rw [hsum_Cov]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    field_simp [hν_pos.ne', hθ_ne]
  have hent_θ : θ * (g.T * ((1 / θ) * (∑ z : Z, measProb u Q z * sys.S z (A z)))) =
      g.T * ∑ z : Z, measProb u Q z * sys.S z (A z) := by
    field_simp [hθ_ne]
  have hcor_θ : θ * (C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W_bar / θ)) ≤
      C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W_bar) := by
    have h1 : θ * (C_cor * h ^ (d - 1) * ((ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W_bar / θ)) =
        C_cor * h ^ (d - 1) * (θ * (ν : ℝ) ^ (d - 1) + 2 * (3 : ℝ) ^ d * W_bar) := by
      field_simp [hθ_ne]
    rw [h1]
    have h2 : θ * (ν : ℝ) ^ (d - 1) ≤ (ν : ℝ) ^ (d - 1) := mul_le_of_le_one_left (by positivity) hθ_le1
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  -- Now compare the off-diagonal pair term with the pair + tangent terms of -phaseFreeEnergy!
  obtain ⟨β', hβ'_nn, hβ'_sum, hβ'_supp, hβ'_bd⟩ := hpair_approx
  -- Define per-displacement averages (independent of b!)
  let N₀ : ℝ := (∑ z : Z, measProb u Q z * ∑ a ∈ A z, measNum u Q z a / h ^ d) / (ν : ℝ) ^ d
  let xK (k : Block d ν) : ℝ :=
    (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), measNum u Q z a / h ^ d) / (ν : ℝ) ^ d
  let Fsame (k : Block d ν) : ℝ :=
    (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
      -measPair (β := β) (γ := γ) u Q z a (a + k)) / (ν : ℝ) ^ d
  let jK (k : Block d ν) : ℝ := h ^ d * torLowKac g β γ h k
  -- Key deviation bounds: |N₀ - ρ θ| ≤ √ε₂ and |xK k - ρ qK k| ≤ Cap * qK k
  have hN0_dev : |N₀ - ρ * θ| ≤ Real.sqrt ε₂ := by
    have hdiff : N₀ - ρ * θ =
        (∑ z : Z, measProb u Q z * ∑ a ∈ A z, (measNum u Q z a / h ^ d - ρ)) / (ν : ℝ) ^ d := by
      unfold N₀ θ
      rw [← mul_div_assoc, ← sub_div]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
      ring
    rw [hdiff, abs_div, abs_of_pos hν_pos, div_le_iff₀ hν_pos]
    -- Apply Cauchy-Schwarz: (∑_z P z ∑_{a ∈ A z} |n_a - ρ|)^2 ≤ (∑_z P z |A z|) * (∑_z P z ∑_{a ∈ A z} E[(n_a - ρ)^2])
    have hsq_le : |∑ z : Z, measProb u Q z * ∑ a ∈ A z, (measNum u Q z a / h ^ d - ρ)| ^ 2 ≤
        ε₂ * ((ν : ℝ) ^ d) ^ 2 := by
      -- For each z with P z > 0 and a ∈ A z, |measNum z a / h^d - ρ|^2 ≤ measMean z ((torDensity a - ρ)^2)
      -- Wait: by hpair_mean_sq with b = c = a, |measMean ((n_a - ρ)^2)| = measMean ((n_a - ρ)^2)!
      -- Wait: we need Jensen (E[X])^2 ≤ E[X^2] for measNum z a / h^d - ρ!
      -- Let's check: does hpair_id at b = c give E[n_a^2] = 2(ρ E[n_a] - ρ^2/2) + E[(n_a - ρ)^2]?!
      -- YES!! Wait: E[(n_a - ρ)^2] - (E[n_a] - ρ)^2 = E[n_a^2] - (E[n_a])^2 ≥ 0!
      -- Wait: even simpler: we have hpair_mean_sq and hvar! Check if we can bound (measNum z a / h^d - ρ)^2 ≤ measMean z ((n_a - ρ)^2)!
      -- Actually let's check: from `measNum z a = measMean z (number h (torLift a))`,
      -- `measMean z (fun y => (torDensity h a y - measNum z a / h^d)^2) ≥ 0` expands to
      -- `measMean z ((torDensity a - ρ)^2) - (measNum z a / h^d - ρ)^2 ≥ 0`!
      -- Let's prove that in 5 lines using `measMean` linearity!
      have hjensen_a (z : Z) (hz : 0 < measProb u Q z) (a : Block d ν) :
          (measNum u Q z a / h ^ d - ρ) ^ 2 ≤
            measMean u Q z (fun y => (torDensity h a y - ρ) ^ 2) := by
        -- Expand (torDensity h a y - measNum z a / h^d)^2 ≥ 0 inside measMean!
        set μa := measNum u Q z a / h ^ d
        have hpos_int : 0 ≤ ∑ i, u.p i * Slice.meanPotential (u.wave i)
            (fun y => Q z y * (torDensity h a y - μa) ^ 2) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (u.nonneg i) (Finset.sum_nonneg fun σ _ =>
            MeasureTheory.integral_nonneg fun y => mul_nonneg (mul_nonneg ((hQ z).nonneg y) (sq_nonneg _)) (sq_nonneg _))
        have hbm1 : BM (torDensity (ν := ν) (n := n) h a) := by
          have hb := (number_bm (n := n) h (torLift a)).mul (BM.const (Ω := Position d n) (h ^ d)⁻¹)
          have heq : (fun y : Position d n => number h (torLift a) y * (h ^ d)⁻¹) = torDensity h a := by
            funext y; simp [torDensity, div_eq_mul_inv]
          rwa [← heq]
        have hbmQ : BM (Q z) := ⟨((hQ z).smooth.continuous).measurable, 1, fun y => by
          rw [abs_of_nonneg ((hQ z).nonneg y)]; exact (hQ z).le_one y⟩
        have hexp_i (i : u.Index) :
            Slice.meanPotential (u.wave i) (fun y => Q z y * (torDensity h a y - μa) ^ 2) =
            Slice.meanPotential (u.wave i) (fun y => Q z y * (torDensity h a y - ρ) ^ 2) -
            2 * (μa - ρ) * Slice.meanPotential (u.wave i) (fun y => Q z y * torDensity h a y) +
            ((μa - ρ) ^ 2 + 2 * ρ * (μa - ρ)) * Slice.meanPotential (u.wave i) (Q z) := by
          have hint1 : ∀ σ, MeasureTheory.Integrable (fun y => (Q z y * (torDensity h a y - ρ) ^ 2) * ‖(u.wave i).val σ y‖ ^ 2) := fun σ => by
            simpa only [sq] using Tensor.integrable_bm (u.wave i) (hbmQ.mul ((hbm1.sub (BM.const ρ)).mul (hbm1.sub (BM.const ρ)))) σ
          have hint2 : ∀ σ, MeasureTheory.Integrable (fun y => (Q z y * torDensity h a y) * ‖(u.wave i).val σ y‖ ^ 2) :=
            Tensor.integrable_bm (u.wave i) (hbmQ.mul hbm1)
          have hint3 : ∀ σ, MeasureTheory.Integrable (fun y => Q z y * ‖(u.wave i).val σ y‖ ^ 2) :=
            Tensor.integrable_bm (u.wave i) hbmQ
          unfold Slice.meanPotential
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hsub := MeasureTheory.integral_sub (hint1 σ) ((hint2 σ).const_mul (2 * (μa - ρ)))
          have hadd := MeasureTheory.integral_add ((hint1 σ).sub ((hint2 σ).const_mul (2 * (μa - ρ))))
            ((hint3 σ).const_mul ((μa - ρ) ^ 2 + 2 * ρ * (μa - ρ)))
          dsimp only [Pi.sub_apply] at hadd
          rw [MeasureTheory.integral_const_mul] at hsub
          rw [hsub, MeasureTheory.integral_const_mul] at hadd
          rw [← hadd]
          refine MeasureTheory.integral_congr_ae (.of_forall fun y => by ring)
        have hmean_td : ∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * torDensity h a y) =
            measProb u Q z * μa := by
          have h1 : ∀ i, Slice.meanPotential (u.wave i) (fun y => Q z y * torDensity h a y) =
              Slice.meanPotential (u.wave i) (fun y => Q z y * number h (torLift a) y) / h ^ d := fun i => by
            unfold Slice.meanPotential torDensity
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [← MeasureTheory.integral_div]
            refine MeasureTheory.integral_congr_ae (.of_forall fun y => by ring)
          have h2 : ∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * torDensity h a y) =
              (∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * number h (torLift a) y)) / h ^ d := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => by rw [h1 i, mul_div_assoc]
          rw [h2]
          unfold μa measNum measMean
          field_simp [hz.ne', (pow_pos hh0 d).ne']
        have hsum_exp : 0 ≤ (∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * (torDensity h a y - ρ) ^ 2)) -
            measProb u Q z * (μa - ρ) ^ 2 := by
          have h2 : ∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * (torDensity h a y - μa) ^ 2) =
              (∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * (torDensity h a y - ρ) ^ 2)) -
              2 * (μa - ρ) * (∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * torDensity h a y)) +
              ((μa - ρ) ^ 2 + 2 * ρ * (μa - ρ)) * (∑ i, u.p i * Slice.meanPotential (u.wave i) (Q z)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by rw [hexp_i i]; ring
          rw [h2, hmean_td] at hpos_int
          change 0 ≤ _ - 2 * (μa - ρ) * (measProb u Q z * μa) +
            ((μa - ρ) ^ 2 + 2 * ρ * (μa - ρ)) * measProb u Q z at hpos_int
          linarith
        unfold measMean
        rw [inv_mul_eq_div, le_div_iff₀' hz]
        linarith
      -- Now apply Cauchy-Schwarz to ∑_{(z, a)} (P z / ν^d) * (n_a - ρ)
      have hcs1 : |∑ z : Z, measProb u Q z * ∑ a ∈ A z, (measNum u Q z a / h ^ d - ρ)| ^ 2 ≤
          (∑ z : Z, measProb u Q z * ((A z).card : ℝ)) *
          (∑ z : Z, measProb u Q z * ∑ a ∈ A z, (measNum u Q z a / h ^ d - ρ) ^ 2) := by
        have hrew : (∑ z : Z, measProb u Q z * ∑ a ∈ A z, (measNum u Q z a / h ^ d - ρ)) =
            ∑ p : Z × Block d ν, if p.2 ∈ A p.1 then
              Real.sqrt (measProb u Q p.1) * (Real.sqrt (measProb u Q p.1) * (measNum u Q p.1 p.2 / h ^ d - ρ))
            else 0 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          dsimp only
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by
            rw [← mul_assoc, Real.mul_self_sqrt (hprob_nn z)]
        rw [sq_abs, hrew]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Z × Block d ν))
          (fun p => if p.2 ∈ A p.1 then Real.sqrt (measProb u Q p.1) else 0)
          (fun p => if p.2 ∈ A p.1 then Real.sqrt (measProb u Q p.1) * (measNum u Q p.1 p.2 / h ^ d - ρ) else 0)
        have hprod_eq : ∑ p : Z × Block d ν,
            (if p.2 ∈ A p.1 then Real.sqrt (measProb u Q p.1) else 0) *
            (if p.2 ∈ A p.1 then Real.sqrt (measProb u Q p.1) * (measNum u Q p.1 p.2 / h ^ d - ρ) else 0) =
            ∑ p : Z × Block d ν, if p.2 ∈ A p.1 then
              Real.sqrt (measProb u Q p.1) * (Real.sqrt (measProb u Q p.1) * (measNum u Q p.1 p.2 / h ^ d - ρ)) else 0 :=
          Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
        rw [hprod_eq] at hcs
        refine hcs.trans (le_of_eq ?_)
        congr 1
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h1 : ∑ a : Block d ν, (if a ∈ A z then Real.sqrt (measProb u Q z) else 0) ^ 2 =
              ∑ a ∈ A z, measProb u Q z := by
            rw [← Finset.sum_subset (Finset.subset_univ (A z)) fun a _ ha => by simp [ha]]
            refine Finset.sum_congr rfl fun a ha => by simp [ha, Real.sq_sqrt (hprob_nn z)]
          rw [h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
        · rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun z _ => ?_
          have h1 : ∑ a : Block d ν, (if a ∈ A z then Real.sqrt (measProb u Q z) * (measNum u Q z a / h ^ d - ρ) else 0) ^ 2 =
              ∑ a ∈ A z, measProb u Q z * (measNum u Q z a / h ^ d - ρ) ^ 2 := by
            rw [← Finset.sum_subset (Finset.subset_univ (A z)) fun a _ ha => by simp [ha]]
            refine Finset.sum_congr rfl fun a ha => by
              simp [ha, mul_pow, Real.sq_sqrt (hprob_nn z)]
          rw [h1, ← Finset.mul_sum]
      have hvar_bd : ∑ z : Z, measProb u Q z * ∑ a ∈ A z, (measNum u Q z a / h ^ d - ρ) ^ 2 ≤ ε₂ * (ν : ℝ) ^ d := by
        refine (Finset.sum_le_sum fun z _ => ?_).trans hvar
        rcases (hprob_nn z).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hjensen_a z hpos a) hpos.le
      have hcard_le : ∑ z : Z, measProb u Q z * ((A z).card : ℝ) ≤ (ν : ℝ) ^ d := by
        have := (div_le_one hν_pos).mp hθ_le1; exact this
      calc |∑ z : Z, measProb u Q z * ∑ a ∈ A z, (measNum u Q z a / h ^ d - ρ)| ^ 2
          ≤ (ν : ℝ) ^ d * (ε₂ * (ν : ℝ) ^ d) := hcs1.trans (mul_le_mul hcard_le hvar_bd
              (Finset.sum_nonneg fun z _ => mul_nonneg (hprob_nn z) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hν_pos.le)
        _ = ε₂ * ((ν : ℝ) ^ d) ^ 2 := by ring
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (abs_nonneg _), Real.sqrt_mul hε₂, Real.sqrt_sq hν_pos.le] at hsqrt
    exact hsqrt
  have hxK_dev (k : Block d ν) : |xK k - ρ * qK k| ≤ Cap * qK k := by
    unfold xK qK
    rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hν_pos, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hν_pos.le
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rcases (hprob_nn z).eq_or_lt with hz | hpos
    · simp [← hz]
    · have heq : measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), measNum u Q z a / h ^ d -
          ρ * (measProb u Q z * (((A z).filter fun a => a + k ∉ A z).card : ℝ)) =
          measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (measNum u Q z a / h ^ d - ρ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      rw [heq, abs_mul, abs_of_pos hpos, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hpos.le
      calc ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), |measNum u Q z a / h ^ d - ρ|
          ≤ ∑ _a ∈ (A z).filter (fun a => a + k ∉ A z), Cap :=
            Finset.sum_le_sum fun a _ => hcap_n z hpos a
        _ = Cap * (((A z).filter fun a => a + k ∉ A z).card : ℝ) := by simp [mul_comm]
  -- Pair-term comparison for each k ≠ 0!
  have hjK_nn (k : Block d ν) : 0 ≤ jK k :=
    mul_nonneg (pow_nonneg hh0.le d) (torLowKac_nonneg g hβ hγ hh0 k)
  have hjK_symm (k : Block d ν) : jK (-k) = jK k := by simp [jK, hJ_symm]
  have hpair_k (k : Block d ν) (hk : k ≠ 0) :
      Fsame k + h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k + ρ * xK (-k) - ρ ^ 2 / 2 * qK (-k)) -
        θ * ((Fsame k + h ^ d * jK k * xK k * (N₀ / θ) + h ^ d * jK k * xK (-k) * (N₀ / θ)) /
          (θ + qK k)) ≤
      (1 / θ) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * qK k := by
    set q := qK k
    have hq_nn : 0 ≤ q := hqK_nn k
    have hθq_pos : 0 < θ + q := by linarith
    have hq_neg : qK (-k) = q := hqK_neg k
    let Fkac : ℝ :=
      (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
        h ^ d * jK k * measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y)) / (ν : ℝ) ^ d
    let Rk : ℝ := Fsame k - Fkac
    -- Bound |Rk| ≤ β' k * h^d * θ
    have hRk_bd : |Rk| ≤ β' k * h ^ d * θ := by
      have hdiff : Rk =
          (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
            (-measPair (β := β) (γ := γ) u Q z a (a + k) -
              h ^ d * jK k * measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y))) /
            (ν : ℝ) ^ d := by
        unfold Rk Fsame Fkac
        rw [← sub_div]; congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, abs_div, abs_of_pos hν_pos, show β' k * h ^ d * θ =
          (β' k * h ^ d * ∑ z, measProb u Q z * ((A z).card : ℝ)) / (ν : ℝ) ^ d by
            unfold θ; ring]
      refine div_le_div_of_nonneg_right ?_ hν_pos.le
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun z _ => ?_
      rcases (hprob_nn z).eq_or_lt with hz | hzpos
      · simp [← hz]
      · rw [abs_mul, abs_of_pos hzpos]
        calc measProb u Q z * |∑ a ∈ (A z).filter (fun a => a + k ∈ A z), _|
            ≤ measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
                |-measPair (β := β) (γ := γ) u Q z a (a + k) -
                  h ^ d * jK k * measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hzpos.le
          _ ≤ measProb u Q z * ∑ _a ∈ (A z).filter (fun a => a + k ∈ A z), (β' k * h ^ d) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hzpos.le
              have hne : a ≠ a + k := fun h => hk (by simpa using h.symm)
              simpa [jK, add_sub_cancel_left] using hβ'_bd z hzpos a (a + k) hne
          _ ≤ measProb u Q z * (((A z).card : ℝ) * (β' k * h ^ d)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
                (mul_nonneg (hβ'_nn k) (pow_nonneg hh0.le d))) hzpos.le
              exact_mod_cast Finset.card_filter_le (A z) _
          _ = β' k * h ^ d * (measProb u Q z * ((A z).card : ℝ)) := by ring
    -- Expand Fkac using hpair_id!
    let Vk : ℝ :=
      (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
        measMean u Q z (fun y => (torDensity h a y - ρ) * (torDensity h (a + k) y - ρ))) / (ν : ℝ) ^ d
    have hVk_bd : |Vk| ≤ ε₂ := by
      unfold Vk
      rw [abs_div, abs_of_pos hν_pos, div_le_iff₀ hν_pos]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun z _ => ?_).trans hvar
      rcases (hprob_nn z).eq_or_lt with hz | hzpos
      · simp [← hz]
      · rw [abs_mul, abs_of_pos hzpos]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) hzpos.le
        have hstep1 : ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
            |measMean u Q z (fun y => (torDensity h a y - ρ) * (torDensity h (a + k) y - ρ))| ≤
            (∑ a ∈ (A z).filter (fun a => a + k ∈ A z), measMean u Q z (fun y => (torDensity h a y - ρ) ^ 2)) / 2 +
            (∑ a ∈ (A z).filter (fun a => a + k ∈ A z), measMean u Q z (fun y => (torDensity h (a + k) y - ρ) ^ 2)) / 2 := by
          rw [← add_div, ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_le_sum fun a _ => hpair_mean_sq z hzpos a (a + k)
        have hsub1 : ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
            measMean u Q z (fun y => (torDensity h a y - ρ) ^ 2) ≤
            ∑ a ∈ A z, measMean u Q z (fun y => (torDensity h a y - ρ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => hvar_nn z hzpos b
        have hsub2 : ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
            measMean u Q z (fun y => (torDensity h (a + k) y - ρ) ^ 2) ≤
            ∑ b ∈ A z, measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) := by
          have hbij : ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
              measMean u Q z (fun y => (torDensity h (a + k) y - ρ) ^ 2) =
              ∑ b ∈ (A z).filter (fun b => b + -k ∈ A z),
                measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) :=
            Finset.sum_bij (fun a _ => a + k)
              (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, by
                simpa [add_assoc] using (Finset.mem_filter.mp ha).1⟩)
              (fun _ _ _ _ h => add_right_cancel h)
              (fun b hb => ⟨b + -k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, by
                simpa [add_assoc] using (Finset.mem_filter.mp hb).1⟩, by abel⟩)
              (fun _ _ => rfl)
          rw [hbij]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun b _ _ => hvar_nn z hzpos b
        linarith
    have hFkac_eq : Fkac = h ^ d * jK k * (ρ * (N₀ - xK k) + ρ * (N₀ - xK (-k)) - ρ ^ 2 * (θ - q) + Vk) := by
      have hA_split (z : Z) (f : Block d ν → ℝ) :
          ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), f a =
          (∑ a ∈ A z, f a) - ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), f a := by
        have h := Finset.sum_filter_add_sum_filter_not (A z) (fun a => a + k ∈ A z) f
        linarith
      have hA_shift (z : Z) (f : Block d ν → ℝ) :
          ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), f (a + k) =
          (∑ b ∈ A z, f b) - ∑ b ∈ (A z).filter (fun b => b + -k ∉ A z), f b := by
        have hbij : ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), f (a + k) =
            ∑ b ∈ (A z).filter (fun b => b + -k ∈ A z), f b :=
          Finset.sum_bij (fun a _ => a + k)
            (fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).2, by
              simpa [add_assoc] using (Finset.mem_filter.mp ha).1⟩)
            (fun _ _ _ _ h => add_right_cancel h)
            (fun b hb => ⟨b + -k, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, by
              simpa [add_assoc] using (Finset.mem_filter.mp hb).1⟩, by abel⟩)
            (fun _ _ => rfl)
        rw [hbij]
        have h := Finset.sum_filter_add_sum_filter_not (A z) (fun b => b + -k ∈ A z) f
        linarith
      have hcard_split (z : Z) :
          (((A z).filter fun a => a + k ∈ A z).card : ℝ) =
          ((A z).card : ℝ) - (((A z).filter fun a => a + k ∉ A z).card : ℝ) := by
        have := Finset.card_filter_add_card_filter_not (s := A z) (p := fun a => a + k ∈ A z)
        have hcast : (((A z).filter fun a => a + k ∈ A z).card : ℝ) +
            (((A z).filter fun a => a + k ∉ A z).card : ℝ) = ((A z).card : ℝ) := by exact_mod_cast this
        linarith
      have hinner (z : Z) :
          measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
            measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y) =
          measProb u Q z * (ρ * ((∑ a ∈ A z, measNum u Q z a / h ^ d) -
              ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), measNum u Q z a / h ^ d) +
            ρ * ((∑ b ∈ A z, measNum u Q z b / h ^ d) -
              ∑ b ∈ (A z).filter (fun b => b + -k ∉ A z), measNum u Q z b / h ^ d) -
            ρ ^ 2 * (((A z).card : ℝ) - (((A z).filter fun a => a + k ∉ A z).card : ℝ)) +
            ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
              measMean u Q z (fun y => (torDensity h a y - ρ) * (torDensity h (a + k) y - ρ))) := by
        rcases (hprob_nn z).eq_or_lt with hz | hzpos
        · simp [← hz]
        · congr 1
          have hsum_id : ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
              measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y) =
              ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
                (ρ * (measNum u Q z a / h ^ d) + ρ * (measNum u Q z (a + k) / h ^ d) - ρ ^ 2 +
                 measMean u Q z (fun y => (torDensity h a y - ρ) * (torDensity h (a + k) y - ρ))) :=
            Finset.sum_congr rfl fun a _ => by rw [hpair_id z hzpos a (a + k)]; ring
          rw [hsum_id, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm _ (ρ ^ 2),
            hA_split z (fun a => measNum u Q z a / h ^ d),
            hA_shift z (fun a => measNum u Q z a / h ^ d), hcard_split z]
      unfold Fkac
      have hpull : (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
          h ^ d * jK k * measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y)) =
          h ^ d * jK k * ∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
            measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hiz : ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
            h ^ d * jK k * measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y) =
            (h ^ d * jK k) * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
              measMean u Q z (fun y => torDensity h a y * torDensity h (a + k) y) :=
          (Finset.mul_sum ..).symm
        rw [hiz]; ring
      rw [hpull, mul_div_assoc]
      congr 1
      simp_rw [hinner]
      have hnum : (∑ z : Z, measProb u Q z *
            (ρ * ((∑ a ∈ A z, measNum u Q z a / h ^ d) -
                ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), measNum u Q z a / h ^ d) +
              ρ * ((∑ b ∈ A z, measNum u Q z b / h ^ d) -
                ∑ b ∈ (A z).filter (fun b => b + -k ∉ A z), measNum u Q z b / h ^ d) -
              ρ ^ 2 * (((A z).card : ℝ) - (((A z).filter fun a => a + k ∉ A z).card : ℝ)) +
              ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
                measMean u Q z (fun y => (torDensity h a y - ρ) * (torDensity h (a + k) y - ρ)))) =
          (ν : ℝ) ^ d * (ρ * (N₀ - xK k) + ρ * (N₀ - xK (-k)) - ρ ^ 2 * (θ - q) + Vk) := by
        have hN₀ : (ν : ℝ) ^ d * N₀ = ∑ z : Z, measProb u Q z * ∑ a ∈ A z, measNum u Q z a / h ^ d := by
          unfold N₀; exact mul_div_cancel₀ _ hν_pos.ne'
        have hx1 : (ν : ℝ) ^ d * xK k = ∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), measNum u Q z a / h ^ d := by
          unfold xK; exact mul_div_cancel₀ _ hν_pos.ne'
        have hx2 : (ν : ℝ) ^ d * xK (-k) = ∑ z : Z, measProb u Q z * ∑ b ∈ (A z).filter (fun b => b + -k ∉ A z), measNum u Q z b / h ^ d := by
          unfold xK; exact mul_div_cancel₀ _ hν_pos.ne'
        have hθ' : (ν : ℝ) ^ d * θ = ∑ z : Z, measProb u Q z * ((A z).card : ℝ) := by
          unfold θ; exact mul_div_cancel₀ _ hν_pos.ne'
        have hq' : (ν : ℝ) ^ d * q = ∑ z : Z, measProb u Q z * (((A z).filter fun a => a + k ∉ A z).card : ℝ) := by
          unfold q qK; exact mul_div_cancel₀ _ hν_pos.ne'
        have hV' : (ν : ℝ) ^ d * Vk = ∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z),
            measMean u Q z (fun y => (torDensity h a y - ρ) * (torDensity h (a + k) y - ρ)) := by
          unfold Vk; exact mul_div_cancel₀ _ hν_pos.ne'
        have hlin (f1 f2 f3 f4 f5 f6 f7 : Z → ℝ) :
            ∑ z : Z, measProb u Q z * (ρ * (f1 z - f2 z) + ρ * (f3 z - f4 z) - ρ ^ 2 * (f5 z - f6 z) + f7 z) =
            ρ * ((∑ z, measProb u Q z * f1 z) - ∑ z, measProb u Q z * f2 z) +
            ρ * ((∑ z, measProb u Q z * f3 z) - ∑ z, measProb u Q z * f4 z) -
            ρ ^ 2 * ((∑ z, measProb u Q z * f5 z) - ∑ z, measProb u Q z * f6 z) +
            ∑ z, measProb u Q z * f7 z := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [hlin, ← hN₀, ← hx1, ← hx2, ← hθ', ← hq', ← hV']
        ring
      rw [hnum, mul_div_cancel_left₀ _ hν_pos.ne']
    -- Exact algebraic identity combining Fsame = Fkac + Rk!
    have halg_pure : ∀ (t qq j rr x1 x2 n0 vv fk fs : ℝ), t ≠ 0 → t + qq ≠ 0 →
        fs = fk + rr → fk = j * (ρ * (n0 - x1) + ρ * (n0 - x2) - ρ ^ 2 * (t - qq) + vv) →
        fs + j * (ρ * x1 - ρ ^ 2 / 2 * qq + ρ * x2 - ρ ^ 2 / 2 * qq) -
          t * ((fs + j * x1 * (n0 / t) + j * x2 * (n0 / t)) / (t + qq)) =
        (qq / (t + qq)) * rr + (j / (t + qq)) * (-((x1 - ρ * qq) + (x2 - ρ * qq)) * (n0 - ρ * t) + qq * vv) := by
      intro t qq j rr x1 x2 n0 vv fk fs ht htq hfs hfk
      rw [hfs, hfk]; field_simp [ht, htq]; ring
    have halg :
        Fsame k + h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * q + ρ * xK (-k) - ρ ^ 2 / 2 * q) -
          θ * ((Fsame k + h ^ d * jK k * xK k * (N₀ / θ) + h ^ d * jK k * xK (-k) * (N₀ / θ)) / (θ + q)) =
        (q / (θ + q)) * Rk +
          (h ^ d * jK k / (θ + q)) *
            (-((xK k - ρ * q) + (xK (-k) - ρ * q)) * (N₀ - ρ * θ) + q * Vk) :=
      halg_pure θ q (h ^ d * jK k) Rk (xK k) (xK (-k)) N₀ Vk Fkac (Fsame k) hθ_ne hθq_pos.ne'
        (by unfold Rk; ring) hFkac_eq
    rw [hq_neg, halg]
    have hRk_term : (q / (θ + q)) * Rk ≤ (1 / θ) * (β' k * h ^ d) * q := by
      have hβq_nn : 0 ≤ β' k * h ^ d * q := mul_nonneg (mul_nonneg (hβ'_nn k) (pow_nonneg hh0.le d)) hq_nn
      calc (q / (θ + q)) * Rk
          ≤ (q / (θ + q)) * |Rk| := mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hq_nn hθq_pos.le)
        _ ≤ (q / (θ + q)) * (β' k * h ^ d * θ) :=
            mul_le_mul_of_nonneg_left hRk_bd (div_nonneg hq_nn hθq_pos.le)
        _ = (θ / (θ + q)) * (β' k * h ^ d * q) := by ring
        _ ≤ 1 * (β' k * h ^ d * q) :=
            mul_le_mul_of_nonneg_right ((div_le_one hθq_pos).mpr (by linarith)) hβq_nn
        _ ≤ (1 / θ) * (β' k * h ^ d) * q := by
            have h1θ : (1 : ℝ) ≤ 1 / θ := (le_div_iff₀ hθ_pos).mpr (by linarith)
            nlinarith
    have hKac_term :
        (h ^ d * jK k / (θ + q)) *
          (-((xK k - ρ * q) + (xK (-k) - ρ * q)) * (N₀ - ρ * θ) + q * Vk) ≤
        (1 / θ) * (h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * q := by
      have hbr : -((xK k - ρ * q) + (xK (-k) - ρ * q)) * (N₀ - ρ * θ) + q * Vk ≤
          (2 * Cap * Real.sqrt ε₂ + ε₂) * q := by
        have h1 : -((xK k - ρ * q) + (xK (-k) - ρ * q)) * (N₀ - ρ * θ) ≤
            (2 * Cap * q) * Real.sqrt ε₂ := by
          calc _ ≤ |-(xK k - ρ * q + (xK (-k) - ρ * q)) * (N₀ - ρ * θ)| := le_abs_self _
            _ = |xK k - ρ * q + (xK (-k) - ρ * q)| * |N₀ - ρ * θ| := by rw [abs_mul, abs_neg]
            _ ≤ (|xK k - ρ * q| + |xK (-k) - ρ * q|) * Real.sqrt ε₂ :=
                mul_le_mul (abs_add_le _ _) hN0_dev (abs_nonneg _) (by positivity)
            _ ≤ (Cap * q + Cap * q) * Real.sqrt ε₂ := by
                refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
                have h2 := hxK_dev (-k); rw [hq_neg] at h2
                linarith [hxK_dev k, h2]
            _ = 2 * Cap * q * Real.sqrt ε₂ := by ring
        have h2 : q * Vk ≤ q * ε₂ :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans hVk_bd) hq_nn
        linarith
      have hj_nn : 0 ≤ h ^ d * jK k := mul_nonneg (pow_nonneg hh0.le d) (hjK_nn k)
      calc (h ^ d * jK k / (θ + q)) * _
          ≤ (h ^ d * jK k / (θ + q)) * ((2 * Cap * Real.sqrt ε₂ + ε₂) * q) :=
            mul_le_mul_of_nonneg_left hbr (div_nonneg hj_nn hθq_pos.le)
        _ ≤ (h ^ d * jK k / θ) * ((2 * Cap * Real.sqrt ε₂ + ε₂) * q) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact div_le_div_of_nonneg_left hj_nn hθ_pos (by linarith)
        _ = (1 / θ) * (h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * q := by ring
    linarith
  -- Rewrite the pair sum in hmul_θ and in -phaseFreeEnergy in terms of Fsame, xK, qK!
  have hpair_lim_eq :
      θ * ((∑ b : Block d ν, ∑ c ∈ Finset.univ.erase b,
        ((∑ p ∈ Cov b ∩ Cov c, wD p * (-measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))) +
         (∑ p ∈ Cov b \ Cov c, wD p * (torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))) *
           ((∑ p ∈ Cov c, wD p * measNum u Q p.1.val (c - p.2)) / θ) +
         (∑ p ∈ Cov c \ Cov b, wD p * measNum u Q p.1.val (c - p.2)) *
           ((∑ p ∈ Cov b, wD p * (torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))) / θ)) /
          (θ + qK (c - b))) / 2) =
      ((ν : ℝ) ^ d / 2) * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
        θ * ((Fsame k + h ^ d * jK k * xK k * (N₀ / θ) + h ^ d * jK k * xK (-k) * (N₀ / θ)) /
          (θ + qK k)) := by
    have hinner (b : Block d ν) :
        ∑ c ∈ Finset.univ.erase b,
          ((∑ p ∈ Cov b ∩ Cov c, wD p * (-measPair (β := β) (γ := γ) u Q p.1.val (b - p.2) (c - p.2))) +
           (∑ p ∈ Cov b \ Cov c, wD p * (torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))) *
             ((∑ p ∈ Cov c, wD p * measNum u Q p.1.val (c - p.2)) / θ) +
           (∑ p ∈ Cov c \ Cov b, wD p * measNum u Q p.1.val (c - p.2)) *
             ((∑ p ∈ Cov b, wD p * (torLowKac g β γ h (c - b) * measNum u Q p.1.val (b - p.2))) / θ)) /
            (θ + qK (c - b)) =
        ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          (Fsame k + h ^ d * jK k * xK k * (N₀ / θ) + h ^ d * jK k * xK (-k) * (N₀ / θ)) /
            (θ + qK k) := by
      refine Finset.sum_bij (fun c _ => c - b)
        (fun c hc => Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hc).1, Finset.mem_univ _⟩)
        (fun _ _ _ _ h => sub_left_inj.mp h)
        (fun k hk => ⟨b + k, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hk).1 (by simpa using h),
          Finset.mem_univ _⟩, by abel⟩)
        fun c _ => ?_
      rw [hCov_inter b c (fun z a1 a2 => -measPair (β := β) (γ := γ) u Q z a1 a2),
        hCov_sdiff b c (fun z a1 => torLowKac g β γ h (c - b) * measNum u Q z a1),
        hCov_sdiff c b (fun z a1 => measNum u Q z a1),
        hsum_Cov c (fun z a1 => measNum u Q z a1),
        hsum_Cov b (fun z a1 => torLowKac g β γ h (c - b) * measNum u Q z a1)]
      congr 1
      have h1 : (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + (c - b) ∉ A z),
          torLowKac g β γ h (c - b) * measNum u Q z a) / (ν : ℝ) ^ d = jK (c - b) * xK (c - b) := by
        unfold jK xK
        have hz (z : Z) : measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + (c - b) ∉ A z),
              torLowKac g β γ h (c - b) * measNum u Q z a =
            (h ^ d * torLowKac g β γ h (c - b)) *
              (measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + (c - b) ∉ A z), measNum u Q z a / h ^ d) := by
          have : ∑ a ∈ (A z).filter (fun a => a + (c - b) ∉ A z), torLowKac g β γ h (c - b) * measNum u Q z a =
              (h ^ d * torLowKac g β γ h (c - b)) * ∑ a ∈ (A z).filter (fun a => a + (c - b) ∉ A z),
                measNum u Q z a / h ^ d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by field_simp [(pow_pos hh0 d).ne']
          rw [this]; ring
        simp_rw [hz]; rw [← Finset.mul_sum, mul_div_assoc]
      have h2 : (∑ z : Z, measProb u Q z * ∑ a ∈ A z, measNum u Q z a) / (ν : ℝ) ^ d = h ^ d * N₀ := by
        unfold N₀
        have hz (z : Z) : measProb u Q z * ∑ a ∈ A z, measNum u Q z a =
            h ^ d * (measProb u Q z * ∑ a ∈ A z, measNum u Q z a / h ^ d) := by
          have : ∑ a ∈ A z, measNum u Q z a = h ^ d * ∑ a ∈ A z, measNum u Q z a / h ^ d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by field_simp [(pow_pos hh0 d).ne']
          rw [this]; ring
        simp_rw [hz]; rw [← Finset.mul_sum, mul_div_assoc]
      have h3 : (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + (b - c) ∉ A z),
          measNum u Q z a) / (ν : ℝ) ^ d = h ^ d * xK (-(c - b)) := by
        unfold xK
        have hneg : b - c = -(c - b) := by abel
        rw [hneg]
        have hz (z : Z) : measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + -(c - b) ∉ A z), measNum u Q z a =
            h ^ d * (measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + -(c - b) ∉ A z), measNum u Q z a / h ^ d) := by
          have : ∑ a ∈ (A z).filter (fun a => a + -(c - b) ∉ A z), measNum u Q z a =
              h ^ d * ∑ a ∈ (A z).filter (fun a => a + -(c - b) ∉ A z), measNum u Q z a / h ^ d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by field_simp [(pow_pos hh0 d).ne']
          rw [this]; ring
        simp_rw [hz]; rw [← Finset.mul_sum, mul_div_assoc]
      have h4 : (∑ z : Z, measProb u Q z * ∑ a ∈ A z, torLowKac g β γ h (c - b) * measNum u Q z a) /
          (ν : ℝ) ^ d = jK (c - b) * N₀ := by
        unfold jK N₀
        have hz (z : Z) : measProb u Q z * ∑ a ∈ A z, torLowKac g β γ h (c - b) * measNum u Q z a =
            (h ^ d * torLowKac g β γ h (c - b)) * (measProb u Q z * ∑ a ∈ A z, measNum u Q z a / h ^ d) := by
          have : ∑ a ∈ A z, torLowKac g β γ h (c - b) * measNum u Q z a =
              (h ^ d * torLowKac g β γ h (c - b)) * ∑ a ∈ A z, measNum u Q z a / h ^ d := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by field_simp [(pow_pos hh0 d).ne']
          rw [this]; ring
        simp_rw [hz]; rw [← Finset.mul_sum, mul_div_assoc]
      rw [h1, h2, h3, h4]
      dsimp only [Fsame]; ring
    simp_rw [hinner]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
      Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, ← Finset.mul_sum]
    ring
  have hneg_G_eq :
      -phaseFreeEnergy (β := β) (γ := γ) (x := x) u Q hD hQ sys.S A ρ =
      (∑ z : Z, measProb u Q z * ∑ a ∈ A z, single z a) +
      g.T * (∑ z : Z, measProb u Q z * sys.S z (A z)) +
      ((ν : ℝ) ^ d / 2) * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
        (Fsame k + h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k + ρ * xK (-k) - ρ ^ 2 / 2 * qK (-k))) := by
    have hpair_z (z : Z) :
        ∑ b ∈ A z, ∑ c ∈ A z, measPair (β := β) (γ := γ) u Q z b c =
        (∑ b ∈ A z, measPair (β := β) (γ := γ) u Q z b b) +
        ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), measPair (β := β) (γ := γ) u Q z a (a + k) := by
      have h1 : ∀ b ∈ A z, ∑ c ∈ A z, measPair (β := β) (γ := γ) u Q z b c =
          measPair (β := β) (γ := γ) u Q z b b +
          ∑ c ∈ (A z).erase b, measPair (β := β) (γ := γ) u Q z b c := fun b hb =>
        (Finset.add_sum_erase _ _ hb).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      congr 1
      have h2 : ∑ b ∈ A z, ∑ c ∈ (A z).erase b, measPair (β := β) (γ := γ) u Q z b c =
          ∑ b ∈ A z, ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            if b + k ∈ A z then measPair (β := β) (γ := γ) u Q z b (b + k) else 0 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun c _ => c - b)
          (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_erase.mp hc).1,
            Finset.mem_univ _⟩, by simpa [add_sub_cancel] using (Finset.mem_erase.mp hc).2⟩)
          (fun _ _ _ _ h => sub_left_inj.mp h)
          (fun k hk => ⟨b + k, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1
            (by simpa using h), (Finset.mem_filter.mp hk).2⟩, by abel⟩)
          (fun c _ => by simp)
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_filter]
    have htan_z (z : Z) :
        ∑ b ∈ A z, ∑ c ∈ (A z)ᶜ, jK (c - b) * (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) =
        ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          jK k * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (ρ * (measNum u Q z a / h ^ d) - ρ ^ 2 / 2) := by
      have h2 : ∑ b ∈ A z, ∑ c ∈ (A z)ᶜ, jK (c - b) * (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) =
          ∑ b ∈ A z, ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            if b + k ∉ A z then jK k * (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) else 0 := by
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun c _ => c - b)
          (fun c hc => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (fun h => by
            subst h; exact Finset.mem_compl.mp hc hb), Finset.mem_univ _⟩,
            by simpa [add_sub_cancel] using Finset.mem_compl.mp hc⟩)
          (fun _ _ _ _ h => sub_left_inj.mp h)
          (fun k hk => ⟨b + k, Finset.mem_compl.mpr (Finset.mem_filter.mp hk).2, by abel⟩)
          (fun c _ => by simp)
      rw [h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => by
        rw [Finset.mul_sum, Finset.sum_filter]
    have hFsame_sum :
        (∑ z : Z, measProb u Q z * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), -measPair (β := β) (γ := γ) u Q z a (a + k)) =
        (ν : ℝ) ^ d * ∑ k ∈ Finset.univ.erase (0 : Block d ν), Fsame k := by
      have h1 : ∀ z : Z, measProb u Q z * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), -measPair (β := β) (γ := γ) u Q z a (a + k) =
          ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), -measPair (β := β) (γ := γ) u Q z a (a + k) :=
        fun z => Finset.mul_sum ..
      simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      unfold Fsame; exact (mul_div_cancel₀ _ hν_pos.ne').symm
    have htan_sum :
        h ^ d * (∑ z : Z, measProb u Q z * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          jK k * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (ρ * (measNum u Q z a / h ^ d) - ρ ^ 2 / 2)) =
        ((ν : ℝ) ^ d / 2) * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k + ρ * xK (-k) - ρ ^ 2 / 2 * qK (-k)) := by
      have hsingle_tan :
          h ^ d * (∑ z : Z, measProb u Q z * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            jK k * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (ρ * (measNum u Q z a / h ^ d) - ρ ^ 2 / 2)) =
          (ν : ℝ) ^ d * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k) := by
        have h1 : ∀ z : Z, measProb u Q z * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            jK k * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (ρ * (measNum u Q z a / h ^ d) - ρ ^ 2 / 2) =
            ∑ k ∈ Finset.univ.erase (0 : Block d ν),
              measProb u Q z * (jK k * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (ρ * (measNum u Q z a / h ^ d) - ρ ^ 2 / 2)) :=
          fun z => Finset.mul_sum ..
        simp_rw [h1]; rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hx' : (ν : ℝ) ^ d * xK k = ∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), measNum u Q z a / h ^ d := by
          unfold xK; exact mul_div_cancel₀ _ hν_pos.ne'
        have hq' : (ν : ℝ) ^ d * qK k = ∑ z : Z, measProb u Q z * (((A z).filter fun a => a + k ∉ A z).card : ℝ) := by
          unfold qK; exact mul_div_cancel₀ _ hν_pos.ne'
        have hlin : (∑ z : Z, measProb u Q z *
              (jK k * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (ρ * (measNum u Q z a / h ^ d) - ρ ^ 2 / 2))) =
            jK k * (ρ * (∑ z : Z, measProb u Q z * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), measNum u Q z a / h ^ d) -
              ρ ^ 2 / 2 * (∑ z : Z, measProb u Q z * (((A z).filter fun a => a + k ∉ A z).card : ℝ))) := by
          have hz_eq (z : Z) : ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (ρ * (measNum u Q z a / h ^ d) - ρ ^ 2 / 2) =
              ρ * (∑ a ∈ (A z).filter (fun a => a + k ∉ A z), measNum u Q z a / h ^ d) -
              ρ ^ 2 / 2 * (((A z).filter fun a => a + k ∉ A z).card : ℝ) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm _ (ρ ^ 2 / 2)]
          simp_rw [hz_eq]
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ => by ring
        rw [hlin, ← hx', ← hq']; ring
      have hneg_bij : ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            h ^ d * jK k * (ρ * xK (-k) - ρ ^ 2 / 2 * qK (-k)) =
          ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k) :=
        Finset.sum_bij (fun k _ => -k)
          (fun k hk => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩)
          (fun _ _ _ _ h => neg_inj.mp h)
          (fun k hk => ⟨-k, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hk).1, Finset.mem_univ _⟩,
            neg_neg k⟩)
          (fun k _ => by rw [hjK_symm])
      rw [hsingle_tan]
      have hsplit : ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k + ρ * xK (-k) - ρ ^ 2 / 2 * qK (-k)) =
          (∑ k ∈ Finset.univ.erase (0 : Block d ν), h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k)) +
          (∑ k ∈ Finset.univ.erase (0 : Block d ν), h ^ d * jK k * (ρ * xK (-k) - ρ ^ 2 / 2 * qK (-k))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hsplit, hneg_bij]; ring
    unfold phaseFreeEnergy
    have hexp :
        -∑ z : Z, measProb u Q z *
          ((∑ b ∈ A z, measKin u hD hQ z b) - g.T * sys.S z (A z) - x * (∑ b ∈ A z, measNum u Q z b) +
            (∑ b ∈ A z, ∑ c ∈ A z, measPair (β := β) (γ := γ) u Q z b c) / 2 -
            h ^ d * ∑ b ∈ A z, ∑ c ∈ (A z)ᶜ, (h ^ d * torLowKac g β γ h (c - b)) *
              (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2)) =
        (∑ z : Z, measProb u Q z * ∑ a ∈ A z, single z a) +
        g.T * (∑ z : Z, measProb u Q z * sys.S z (A z)) +
        (∑ z : Z, measProb u Q z * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), -measPair (β := β) (γ := γ) u Q z a (a + k)) / 2 +
        h ^ d * (∑ z : Z, measProb u Q z * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          jK k * ∑ a ∈ (A z).filter (fun a => a + k ∉ A z), (ρ * (measNum u Q z a / h ^ d) - ρ ^ 2 / 2)) := by
      simp_rw [hpair_z, show ∀ (k : Block d ν), h ^ d * torLowKac g β γ h k = jK k from fun _ => rfl, htan_z]
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hsing : ∑ a ∈ A z, single z a =
          x * (∑ b ∈ A z, measNum u Q z b) - (∑ b ∈ A z, measKin u hD hQ z b) -
            (∑ b ∈ A z, measPair (β := β) (γ := γ) u Q z b b) / 2 := by
        unfold single
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
      have hnegp : ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), -measPair (β := β) (γ := γ) u Q z a (a + k) =
          -∑ k ∈ Finset.univ.erase (0 : Block d ν),
            ∑ a ∈ (A z).filter (fun a => a + k ∈ A z), measPair (β := β) (γ := γ) u Q z a (a + k) := by
        simp [Finset.sum_neg_distrib]
      rw [hsing, hnegp]; ring
    rw [hexp, hFsame_sum, htan_sum]
    rw [Finset.sum_add_distrib, mul_add]
    ring
  -- Sum hpair_k over k ∈ univ.erase 0 and bound by W_bar!
  have hpair_diff_le :
      ((ν : ℝ) ^ d / 2) * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
        (Fsame k + h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k + ρ * xK (-k) - ρ ^ 2 / 2 * qK (-k))) -
      ((ν : ℝ) ^ d / 2) * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
        θ * ((Fsame k + h ^ d * jK k * xK k * (N₀ / θ) + h ^ d * jK k * xK (-k) * (N₀ / θ)) /
          (θ + qK k)) ≤
      (1 / θ) * (3 * ε₁ / 2 + β * (Cap * Real.sqrt ε₂ + ε₂)) * h ^ d * W_bar := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hstep1 :
        ((ν : ℝ) ^ d / 2) * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          ((Fsame k + h ^ d * jK k * (ρ * xK k - ρ ^ 2 / 2 * qK k + ρ * xK (-k) - ρ ^ 2 / 2 * qK (-k))) -
           θ * ((Fsame k + h ^ d * jK k * xK k * (N₀ / θ) + h ^ d * jK k * xK (-k) * (N₀ / θ)) /
             (θ + qK k))) ≤
        ((ν : ℝ) ^ d / 2) * ∑ k ∈ Finset.univ.erase (0 : Block d ν),
          (1 / θ) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * qK k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => hpair_k k (Finset.mem_erase.mp hk).1)
        (by positivity)
    have hterm_W (k : Block d ν) :
        ((ν : ℝ) ^ d / 2) * ((1 / θ) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * qK k) ≤
        (1 / (2 * θ)) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * W_bar := by
      by_cases hkR : torDist k 0 ≤ R_range
      · have hqW : (ν : ℝ) ^ d * qK k ≤ W_bar := by
          unfold qK; field_simp [hν_pos.ne']; exact hmiss k hkR
        have hfac : 0 ≤ (1 / (2 * θ)) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) := by
          have := hβ'_nn k; have := hjK_nn k; positivity
        calc ((ν : ℝ) ^ d / 2) * ((1 / θ) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * qK k)
            = (1 / (2 * θ)) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * ((ν : ℝ) ^ d * qK k) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hqW hfac
      · have hlt : R_range < torDist k 0 := not_le.mp hkR
        simp [hβ'_supp k hlt, jK, hJ_supp k hlt]
    refine hstep1.trans ?_
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            ((ν : ℝ) ^ d / 2) * ((1 / θ) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * qK k)
        ≤ ∑ k ∈ Finset.univ.erase (0 : Block d ν),
            (1 / (2 * θ)) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * W_bar :=
          Finset.sum_le_sum fun k _ => hterm_W k
      _ ≤ ∑ k : Block d ν,
            (1 / (2 * θ)) * (β' k * h ^ d + h ^ d * jK k * (2 * Cap * Real.sqrt ε₂ + ε₂)) * W_bar :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun k _ _ => by
            have := hβ'_nn k; have := hjK_nn k; positivity
      _ = (1 / (2 * θ)) * ((∑ k : Block d ν, β' k) + (∑ k : Block d ν, jK k) * (2 * Cap * Real.sqrt ε₂ + ε₂)) *
            h ^ d * W_bar := by
          have hj_pull : ∑ k : Block d ν, h ^ d * jK k = h ^ d * ∑ k : Block d ν, jK k :=
            (Finset.mul_sum ..).symm
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.sum_mul, hj_pull]
          ring
      _ ≤ (1 / (2 * θ)) * (ε₁ + β * (2 * Cap * Real.sqrt ε₂ + ε₂)) * h ^ d * W_bar := by
          have h1 : (∑ k : Block d ν, β' k) + (∑ k : Block d ν, jK k) * (2 * Cap * Real.sqrt ε₂ + ε₂) ≤
              ε₁ + β * (2 * Cap * Real.sqrt ε₂ + ε₂) :=
            add_le_add hβ'_sum (mul_le_mul_of_nonneg_right hJ_sum (by positivity))
          have hfac : 0 ≤ (1 / (2 * θ)) * (h ^ d * W_bar) := by positivity
          nlinarith
      _ ≤ (1 / θ) * (3 * ε₁ / 2 + β * (Cap * Real.sqrt ε₂ + ε₂)) * h ^ d * W_bar := by
          have hfac : 0 ≤ (1 / θ) * h ^ d * W_bar := by positivity
          have h2 : (1 / 2) * (ε₁ + β * (2 * Cap * Real.sqrt ε₂ + ε₂)) ≤
              3 * ε₁ / 2 + β * (Cap * Real.sqrt ε₂ + ε₂) := by nlinarith
          calc (1 / (2 * θ)) * (ε₁ + β * (2 * Cap * Real.sqrt ε₂ + ε₂)) * h ^ d * W_bar
              = ((1 / θ) * h ^ d * W_bar) * ((1 / 2) * (ε₁ + β * (2 * Cap * Real.sqrt ε₂ + ε₂))) := by ring
            _ ≤ ((1 / θ) * h ^ d * W_bar) * (3 * ε₁ / 2 + β * (Cap * Real.sqrt ε₂ + ε₂)) :=
                mul_le_mul_of_nonneg_left h2 hfac
            _ = _ := by ring
  -- Combine hmul_θ, hsingle_θ, hent_θ, hcor_θ, hpair_lim_eq, hneg_G_eq, and hpair_diff_le!
  rw [mul_add, mul_add, hsingle_θ, hpair_lim_eq, hent_θ, mul_add] at hmul_θ
  linarith [hmul_θ, hcor_θ, hneg_G_eq, hpair_diff_le]

end QuantumVDW.TwoPhase
