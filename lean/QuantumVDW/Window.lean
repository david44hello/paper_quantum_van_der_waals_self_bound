module

public import QuantumVDW.Measurement.Labels

/-! # Smooth windows on a finite row of intervals

Each internal boundary uses a sine and cosine pair in a strip of width
one. The first and last windows are continued to infinity. This gives
a partition of unity on the entire real line, including when t is one.
-/

@[expose] public section
open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.GridCut

def rise (s : ℝ) := Real.sin (Real.pi / 2 * Real.smoothTransition s)
def fall (s : ℝ) := Real.cos (Real.pi / 2 * Real.smoothTransition s)

theorem rise_smooth : ContDiff ℝ ∞ rise :=
  (contDiff_const.mul Real.smoothTransition.contDiff).sin

theorem fall_smooth : ContDiff ℝ ∞ fall :=
  (contDiff_const.mul Real.smoothTransition.contDiff).cos

theorem rise_zero (s : ℝ) (hs : s ≤ 0) : rise s = 0 := by
  simp [rise,Real.smoothTransition.zero_of_nonpos hs]

theorem fall_zero (s : ℝ) (hs : 1 ≤ s) : fall s = 0 := by
  simp [fall,Real.smoothTransition.one_of_one_le hs]

theorem rise_one (s : ℝ) (hs : 1 ≤ s) : rise s = 1 := by
  simp [rise,Real.smoothTransition.one_of_one_le hs]

theorem fall_one (s : ℝ) (hs : s ≤ 0) : fall s = 1 := by
  simp [fall,Real.smoothTransition.zero_of_nonpos hs]

theorem edge_derivatives :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ s, |deriv rise s| ≤ B) ∧ (∀ s, |deriv fall s| ≤ B) := by
  obtain ⟨a,ha,h1⟩ := Measurement.exists_deriv_bound (rise_smooth.of_le (by norm_num)) rise_zero rise_one
  obtain ⟨b,_,h2⟩ := Measurement.exists_deriv_bound (fall_smooth.of_le (by norm_num)) fall_one fall_zero
  exact ⟨max a b, ha.trans (le_max_left _ _), fun s => (h1 s).trans (le_max_left _ _),
    fun s => (h2 s).trans (le_max_right _ _)⟩

def enter (t : ℕ) (h : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 1 else if k < t then rise (x - k*h) else 0

def leave (t : ℕ) (h : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if k = 0 then 0 else if k < t then fall (x - k*h) else 1

def window (h : ℝ) {t : ℕ} (i : Fin t) (x : ℝ) :=
  enter t h i.val x * leave t h (i.val+1) x

variable {t : ℕ} {h : ℝ}

theorem enter_smooth (t : ℕ) (h : ℝ) (k : ℕ) : ContDiff ℝ ∞ (enter t h k) := by
  unfold enter
  split_ifs
  · exact contDiff_const
  · exact rise_smooth.comp (contDiff_id.sub contDiff_const)
  · exact contDiff_const

theorem leave_smooth (t : ℕ) (h : ℝ) (k : ℕ) : ContDiff ℝ ∞ (leave t h k) := by
  unfold leave
  split_ifs
  · exact contDiff_const
  · exact fall_smooth.comp (contDiff_id.sub contDiff_const)
  · exact contDiff_const

theorem window_smooth (h : ℝ) (i : Fin t) : ContDiff ℝ ∞ (window h i) :=
  (enter_smooth t h i.val).mul (leave_smooth t h (i.val+1))

lemma edge_sum (t : ℕ) (h : ℝ) (k : ℕ) (x : ℝ) :
    enter t h k x ^ 2 + leave t h k x ^ 2 = 1 := by
  unfold enter leave
  split_ifs <;> simp [rise,fall,Real.sin_sq_add_cos_sq]

lemma next_enter (hh : 1 ≤ h) (i : Fin t) (x : ℝ) :
    enter t h (i.val+1) x ≠ 0 → enter t h i.val x = 1 := by
  intro hn
  by_cases he : i.val = 0
  · simp [enter,he]
  rw [enter, ite_eq_right he, ite_eq_left i.isLt]
  apply rise_one
  by_contra! hbad
  have hz : x - ((i.val+1 : ℕ) : ℝ)*h ≤ 0 := by push_cast; linarith
  apply hn
  rw [enter, ite_eq_right (Nat.succ_ne_zero _)]
  split_ifs
  · exact rise_zero _ hz
  · rfl

theorem window_sq (hh : 1 ≤ h) (i : Fin t) (x : ℝ) :
    window h i x ^ 2 = enter t h i.val x ^ 2 - enter t h (i.val+1) x ^ 2 := by
  rw [window,mul_pow]
  have he := edge_sum t h (i.val+1) x
  by_cases hn : enter t h (i.val+1) x = 0
  · rw [hn,zero_pow (by decide : 2 ≠ 0),zero_add] at he
    rw [he,hn]
    ring
  · rw [next_enter hh i x hn]
    linarith

theorem window_sum (ht : 1 ≤ t) (hh : 1 ≤ h) (x : ℝ) :
    ∑ i : Fin t, window h i x ^ 2 = 1 := by
  simp_rw [window_sq hh]
  have hs := Finset.sum_range_sub' (fun k => enter t h k x ^ 2) t
  rw [← Fin.sum_univ_eq_sum_range] at hs
  simpa [enter,show t ≠ 0 by omega] using hs

theorem window_fits (i : Fin t) {x : ℝ} (hx : x ∈ Ioo 0 (t*h))
    (hw : window h i x ≠ 0) : i.val*h ≤ x ∧ x ≤ i.val*h + h + 1 := by
  have he := left_ne_zero_of_mul hw
  have hl := right_ne_zero_of_mul hw
  constructor
  · by_cases hi : i.val = 0
    · simpa [hi] using hx.1.le
    rw [enter,ite_eq_right hi,ite_eq_left i.isLt] at he
    exact le_of_not_gt fun hh => he (rise_zero _ (by linarith))
  · by_cases hi : i.val + 1 < t
    · rw [leave,ite_eq_right (Nat.succ_ne_zero _),ite_eq_left hi] at hl
      refine le_of_not_gt fun hh => hl (fall_zero _ ?_)
      push_cast
      linarith
    · have ht : t = i.val + 1 := by omega
      have h1 := hx.2
      rw [ht] at h1
      push_cast at h1
      linarith

end QuantumVDW.GridCut
