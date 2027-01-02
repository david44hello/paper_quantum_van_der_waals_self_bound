module

public import QuantumVDW.Window

/-! # Bounds for the derivatives of the one-dimensional windows -/

@[expose] public section
open Set Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.GridCut

variable {t : ℕ} {h B : ℝ}

lemma shifted_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a x : ℝ) :
    deriv (fun y => f (y-a)) x = deriv f (x-a) := by
  have h1 := ((hf.differentiable (by norm_num) (x-a)).hasDerivAt).comp x
    ((hasDerivAt_id' x).sub_const a)
  simpa only [Function.comp_def,mul_one] using h1.deriv

lemma active_shift {f : ℝ → ℝ} {b c : ℝ} (hl : ∀ s ≤ 0, f s = b)
    (hr : ∀ s, 1 ≤ s → f s = c) {x : ℝ} (hn : deriv f x ≠ 0) :
    0 ≤ x ∧ x ≤ 1 := by
  constructor
  · by_contra! h
    have he : f =ᶠ[𝓝 x] fun _ => b := by
      filter_upwards [Iio_mem_nhds h] with y hy using hl y (le_of_lt hy)
    exact hn (by rw [he.deriv_eq, deriv_const])
  · by_contra! h
    have he : f =ᶠ[𝓝 x] fun _ => c := by
      filter_upwards [Ioi_mem_nhds h] with y hy using hr y (le_of_lt hy)
    exact hn (by rw [he.deriv_eq, deriv_const])

lemma enter_active {k : ℕ} {x : ℝ} (hn : deriv (enter t h k) x ≠ 0) :
    k < t ∧ 0 ≤ x - k*h ∧ x - k*h ≤ 1 := by
  unfold enter at hn
  split_ifs at hn with h0 h1
  · simp at hn
  · rw [shifted_deriv rise_smooth] at hn
    exact ⟨h1, active_shift rise_zero rise_one hn⟩
  · simp at hn

lemma leave_active {k : ℕ} {x : ℝ} (hn : deriv (leave t h k) x ≠ 0) :
    k < t ∧ 0 ≤ x - k*h ∧ x - k*h ≤ 1 := by
  unfold leave at hn
  split_ifs at hn with h0 h1
  · simp at hn
  · rw [shifted_deriv fall_smooth] at hn
    exact ⟨h1, active_shift fall_one fall_zero hn⟩
  · simp at hn

lemma window_deriv (h : ℝ) (i : Fin t) (x : ℝ) :
    deriv (window h i) x =
      deriv (enter t h i.val) x * leave t h (i.val+1) x +
      enter t h i.val x * deriv (leave t h (i.val+1)) x := by
  exact ((enter_smooth t h i.val).differentiable (by norm_num) x).hasDerivAt.fun_mul
    ((leave_smooth t h (i.val+1)).differentiable (by norm_num) x).hasDerivAt |>.deriv

theorem exists_window_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (t : ℕ) (h : ℝ) (i : Fin t) (x : ℝ), |deriv (window h i) x| ≤ B := by
  obtain ⟨C,hC,h1,h2⟩ := edge_derivatives
  refine ⟨2*C,by positivity,fun t h i x => ?_⟩
  have h3 : |deriv (enter t h i.val) x| ≤ C := by
    unfold enter
    split_ifs <;> simp [shifted_deriv rise_smooth,hC,h1]
  have h4 : |deriv (leave t h (i.val+1)) x| ≤ C := by
    unfold leave
    split_ifs <;> simp [shifted_deriv fall_smooth,hC,h2]
  have h5 : |enter t h i.val x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [edge_sum t h i.val x, sq_nonneg (leave t h i.val x)]
  have h6 : |leave t h (i.val+1) x| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [edge_sum t h (i.val+1) x, sq_nonneg (enter t h (i.val+1) x)]
  rw [window_deriv, two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul h3 h6 (abs_nonneg _) hC).trans_eq (mul_one _)
  · rw [abs_mul]
    exact (mul_le_mul h5 h4 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma active_window {i : Fin t} {x : ℝ} (hn : deriv (window h i) x ≠ 0) :
    ∃ k : Fin t, (k.val = i.val ∨ k.val = i.val + 1) ∧ 0 ≤ x - k.val*h ∧ x - k.val*h ≤ 1 := by
  by_cases he : deriv (enter t h i.val) x = 0
  · have h1 : deriv (leave t h (i.val+1)) x ≠ 0 := by
      intro h1
      exact hn (by rw [window_deriv,he,h1]; ring)
    obtain ⟨hk,hk'⟩ := leave_active h1
    exact ⟨⟨_,hk⟩,Or.inr rfl,hk'⟩
  · exact ⟨i,Or.inl rfl,(enter_active he).2⟩

lemma active_span (hh : 1 ≤ h) (x : ℝ) (i j : Fin t)
    (hi : deriv (window h i) x ≠ 0) (hj : deriv (window h j) x ≠ 0) :
    j.val ≤ i.val+2 := by
  obtain ⟨k,hk,_,hk'⟩ := active_window hi
  obtain ⟨l,hl,hl',_⟩ := active_window hj
  have hkl : l.val ≤ k.val + 1 := by
    by_contra! hbad
    have hcast : (k.val:ℝ) + 2 ≤ l.val := by
      exact_mod_cast (show k.val + 2 ≤ l.val by omega)
    linarith [mul_le_mul_of_nonneg_right hcast (by linarith : 0 ≤ h)]
  omega

theorem window_cost_bound (hB : ∀ (i : Fin t) (x : ℝ), |deriv (window h i) x| ≤ B)
    (hh : 1 ≤ h) (x : ℝ) : ∑ i : Fin t, deriv (window h i) x ^ 2 ≤ 3 * B^2 := by
  let s := Finset.univ.filter (fun i : Fin t => deriv (window h i) x ≠ 0)
  have card : s.card ≤ 3 := by
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs]
    let i := s.min' hs
    have hi : i ∈ s := Finset.min'_mem s hs
    have hle : s.card ≤ (Finset.Icc i.val (i.val+2)).card := by
      refine Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
      intro j hj
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le s j hj,active_span hh x i j
        (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2⟩
    rw [Nat.card_Icc] at hle
    omega
  calc
    _ = ∑ i ∈ s, deriv (window h i) x ^ 2 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hni
      have hz : deriv (window h i) x = 0 := by
        by_contra hn
        exact hni (Finset.mem_filter.mpr ⟨hi,hn⟩)
      simp [hz]
    _ ≤ ∑ _i ∈ s, B^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB i x) _
    _ ≤ 3 * B^2 := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (sq_nonneg _)

end QuantumVDW.GridCut
