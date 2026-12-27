module

public import QuantumVDW.CompactLabels

/-!
# Measurement cost of a function of the visible walls
## version 0.10 — 20261226. The cutoff is flat outside the rescaled interval from zero to one. A change of the visible set charges both choices of the label at the preceding scale.
-/

@[expose] public section
open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Walls
open Measurement GridCut
variable {d R j : ℕ} {Z I : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]

def root (a : Fin 2) : ℝ → ℝ := if a = 0 then fall else rise

def label (a : Fin 2) (s : ℝ) := root a s ^ 2

lemma root_smooth (a : Fin 2) : ContDiff ℝ ∞ (root a) := by
  unfold root
  split <;> first | exact rise_smooth | exact fall_smooth

lemma label_smooth (a : Fin 2) : ContDiff ℝ ∞ (label a) :=
  (root_smooth a).pow 2

lemma label_sum (s : ℝ) : label 0 s + label 1 s = 1 := by
  simp [label,root,rise,fall]

lemma label_nn (a : Fin 2) (s : ℝ) : 0 ≤ label a s := sq_nonneg _

lemma label_lo {s : ℝ} (h : s ≤ 0) : label 1 s = 0 := by simp [label,root,rise_zero _ h]

lemma label_hi {s : ℝ} (h : 1 ≤ s) : label 0 s = 0 := by simp [label,root,fall_zero _ h]

lemma label_flat {s : ℝ} (h : s ≤ 0) (a : Fin 2) : deriv (label a) s = 0 := by
  have h1 : IsLocalMin (label 1) s :=
    .of_forall fun y => (label_lo h).le.trans (label_nn _ y)
  have hd := h1.deriv_eq_zero
  fin_cases a
  · have he : deriv (label 0) s + deriv (label 1) s = 0 := by
      rw [← deriv_fun_add ((label_smooth 0).differentiable (by simp) _)
        ((label_smooth 1).differentiable (by simp) _)]
      simp [label_sum]
    change deriv (label 0) s = 0
    linarith
  · exact hd

lemma label_bound : ∃ K ≥ 0, ∀ s, ∑ a, deriv (label a) s ^ 2 / label a s ≤ K := by
  obtain ⟨B,hB,h1,h2⟩ := edge_derivatives
  have hr (a : Fin 2) (s : ℝ) : |deriv (root a) s| ≤ B := by
    unfold root
    split <;> first | exact h1 _ | exact h2 _
  refine ⟨8*B^2,by positivity,fun s => ?_⟩
  have he a : deriv (label a) s ^ 2 / label a s ≤ 4*B^2 := by
    by_cases hz : root a s = 0
    · simp only [label, hz,zero_pow (by decide : 2 ≠ 0),div_zero]
      positivity
    have hd : deriv (label a) s = 2 * root a s * deriv (root a) s := by
      change deriv (root a ^ 2) s = _
      simpa using (((root_smooth a).differentiable (by simp) s).hasDerivAt.pow 2).deriv
    rw [hd, label, div_le_iff₀ (sq_pos_of_ne_zero hz)]
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hr a s) 2
    rw [sq_abs] at ht
    linarith [mul_le_mul_of_nonneg_right ht (sq_nonneg (root a s))]
  rw [Fin.sum_univ_two]
  linarith [he 0,he 1]

def zeros (loc : I → Site d) (g : I → Fin 2) : Set (Site d) :=
  {x | ¬ ∃ i, loc i = x ∧ g i = 1}

def wall (loc : I → Site d) (R : ℕ) (g : I → Fin 2) := expand R (zeros loc g)

def old (A : Set (Site d)) (U : Finset (Site d)) (R : ℕ) : ℕ → Finset (Site d)
  | 0 => U
  | i+1 => active A U R (scale R ^ i)

def Reads (loc : I → Site d) (R j : ℕ) (F : (I → Fin 2) → Z) :=
  ∀ g g', visible (wall loc R g) (scale R ^ j) = visible (wall loc R g') (scale R ^ j) →
    F g = F g'

omit [Fintype I] in
lemma zeros_insert {loc : I → Site d} (hi : Function.Injective loc) (b : I)
    (t : {j // j ≠ b} → Fin 2) :
    zeros loc (glue b t 0) = insert (loc b) (zeros loc (glue b t 1)) := by
  ext x
  by_cases he : loc b = x
  · subst x
    simp [zeros,hi.eq_iff]
  have hh : (∃ i, loc i = x ∧ glue b t 0 i = 1) ↔ ∃ i, loc i = x ∧ glue b t 1 i = 1 := by
    refine exists_congr fun i => and_congr_right fun hx => ?_
    have hn : i ≠ b := by rintro rfl; contradiction
    rw [glue_ne b t 0 hn,glue_ne b t 1 hn]
  simp only [zeros,Set.mem_insert_iff,Set.mem_ofPred_eq,Ne.symm he,false_or,hh]

omit [Fintype I] [Fintype Z] [DecidableEq Z] in
lemma previous_active {loc : I → Site d} (hi : Function.Injective loc)
    {F : (I → Fin 2) → Z} (hf : Reads loc R j F)
    (b : I) (t : {j // j ≠ b} → Fin 2) (h : F (glue b t 0) ≠ F (glue b t 1))
    {U : Finset (Site d)} (hu : loc b ∈ U) (a : Fin 2) :
    loc b ∈ old (wall loc R (glue b t a)) U R j := by
  classical
  cases j with
  | zero => exact hu
  | succ j =>
    have hv := mt (hf (glue b t 0) (glue b t 1)) h
    unfold wall at hv
    rw [zeros_insert hi] at hv
    obtain ⟨x,hx,hn⟩ := label_pivot (scale_grows R j) hv
    refine Finset.mem_filter.mpr ⟨hu,x,?_,hn⟩
    have hs : zeros loc (glue b t 1) ⊆ zeros loc (glue b t a) := by
      fin_cases a
      · change zeros loc (glue b t 1) ⊆ zeros loc (glue b t 0)
        rw [zeros_insert hi]
        exact Set.subset_insert _ _
      · exact Set.Subset.rfl
    have hsub : wall loc R (glue b t 1) ⊆ wall loc R (glue b t a) :=
      fun _ ⟨y,hy,h⟩ => ⟨y,hs hy,h⟩
    exact visible_mono hsub le_rfl hx

end QuantumVDW.Walls
