module

public import QuantumVDW.SmoothCell

/-!
# Smooth fields built from weighted cell counts
## version 0.10 — 20261226. Any finite real matrix and a constant shift give a smooth sampler, symmetric under permutations of the particles.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Walls
open Kac Corridor Truncate
variable {d n : ℕ} {B : ℝ} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

lemma sample_smooth (hB : ProfileBound B) (h : ℝ) (b : Site d) :
    ContDiff ℝ ∞ (sample (n := n) hB h b) :=
  ContDiff.sum fun i _ => (probe_smooth hB h b).comp
    (by fun_prop : ContDiff ℝ ∞ fun x : Position d n => x i)

lemma sample_deriv (hB : ProfileBound B) (h : ℝ) (b : Site d) (x v : Position d n) :
    fderiv ℝ (sample hB h b) x v = ∑ i, fderiv ℝ (probe hB h b) (x i) (v i) := by
  let f := fun i (y : Position d n) => probe hB h b (y i)
  let L := fun i => (fderiv ℝ (probe hB h b) (x i)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) i)
  have he (i) : HasFDerivAt (f i) (L i) x :=
    (((probe_smooth hB h b).differentiable (by simp) _).hasFDerivAt).comp x (hasFDerivAt_apply i x)
  have hs : HasFDerivAt (sample hB h b) (∑ i, L i) x := HasFDerivAt.fun_sum fun i _ => he i
  rw [hs.fderiv]
  simp [L]

def readout (hB : ProfileBound B) (h : ℝ) (s : J → Site d) (a : I → J → ℝ)
    (u : I → ℝ) (x : Position d n) (i : I) := (∑ j, a i j * sample hB h (s j) x) + u i

omit [DecidableEq I] in
lemma readout_smooth (hB : ProfileBound B) (h : ℝ) (s : J → Site d) (a : I → J → ℝ)
    (u : I → ℝ) : ContDiff ℝ ∞ (readout (n := n) hB h s a u) := by
  apply contDiff_pi.mpr
  intro i
  exact (ContDiff.sum fun j _ => contDiff_const.mul (sample_smooth hB h (s j))).add contDiff_const

omit [DecidableEq I] in
lemma readout_deriv (hB : ProfileBound B) (h : ℝ) (s : J → Site d) (a : I → J → ℝ)
    (u : I → ℝ) (x v : Position d n) (i : I) :
    fderiv ℝ (readout hB h s a u) x v i =
      ∑ j, a i j * ∑ k, fderiv ℝ (probe hB h (s j)) (x k) (v k) := by
  have hd := (hasFDerivAt_pi'.mp
    ((readout_smooth hB h s a u).differentiable (by simp) x).hasFDerivAt) i
  let L := fun j => a i j • fderiv ℝ (sample hB h (s j)) x
  have he : HasFDerivAt (fun y => readout hB h s a u y i) (∑ j, L j) x :=
    (HasFDerivAt.fun_sum fun j _ =>
      (((sample_smooth hB h (s j)).differentiable (by simp) x).hasFDerivAt.const_mul (a i j))).add_const (u i)
  have h1 := congrArg (fun T : Position d n →L[ℝ] ℝ => T v) (hd.unique he)
  simpa [L,sample_deriv] using h1

omit [DecidableEq I] in
lemma readout_dir (hB : ProfileBound B) (h : ℝ) (s : J → Site d) (a : I → J → ℝ)
    (u : I → ℝ) (x : Position d n) (i : I) (l : Fin n) (p : Fin d) :
    fderiv ℝ (readout hB h s a u) x (dir l p) i =
      ∑ j, a i j * fderiv ℝ (probe hB h (s j)) (x l) (Pi.single p 1) := by
  rw [readout_deriv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single l]
  · simp [dir]
  · intro k _ hne
    simp [dir,hne]
  · simp

omit [Fintype I] [DecidableEq I] in
lemma readout_sym (hB : ProfileBound B) (h : ℝ) (s : J → Site d) (a : I → J → ℝ)
    (u : I → ℝ) (π : Equiv.Perm (Fin n)) (x : Position d n) :
    readout hB h s a u (x ∘ π) = readout hB h s a u x := by
  funext i
  unfold readout
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (a i j * ·) (Equiv.sum_comp π (fun k => probe hB h (s j) (x k)))

lemma readout_bounded (hB : ProfileBound B) (h : ℝ) (s : J → Site d) (a : I → J → ℝ)
    (u : I → ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ x : Position d n, ‖readout hB h s a u x‖ ≤ C ∧
      ‖fderiv ℝ (readout hB h s a u) x‖ ≤ C := by
  have hb := hB.1
  let Q := fun i => ∑ j, |a i j|
  let L := ∑ i, Q i
  have hq i : 0 ≤ Q i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hl : 0 ≤ L := Finset.sum_nonneg fun i _ => hq i
  have hu i : Q i ≤ L := Finset.single_le_sum (fun j _ => hq j) (Finset.mem_univ _)
  refine ⟨max (L*n + ‖u‖) (L*(n*(2*B))),fun x => ⟨?_,?_⟩⟩
  · refine le_trans ?_ (le_max_left _ _)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    unfold readout
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_le_pi_norm u i))
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu i) (Nat.cast_nonneg _))
    unfold Q
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sample_cap hB h (s j) x).1]
    refine mul_le_mul_of_nonneg_left ((sample_cap hB h (s j) x).2.trans ?_) (abs_nonneg _)
    unfold number
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · refine le_trans ?_ (le_max_right _ _)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [readout_deriv]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_assoc L]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hu i) (by positivity))
    unfold Q
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul,Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
    calc _ ≤ ∑ _k : Fin n, 2*B*‖v‖ := Finset.sum_le_sum fun k _ =>
            ((fderiv ℝ _ _).le_opNorm _).trans (mul_le_mul (probe_slope hB h (s j) (x k))
              (norm_le_pi_norm v k) (norm_nonneg _) (by positivity))
      _ = _ := by simp [mul_assoc]

def sampler (hB : ProfileBound B) (h : ℝ) (s : J → Site d) (a : I → J → ℝ)
    (u : I → ℝ) (loc : I → Site d) (hi : Function.Injective loc) : Field d n I where
  loc := loc
  injective := hi
  value := readout hB h s a u
  regular := readout_smooth hB h s a u
  symmetric := readout_sym hB h s a u
  bounded := readout_bounded hB h s a u n

end QuantumVDW.Walls
