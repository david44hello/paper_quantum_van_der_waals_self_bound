module

public import QuantumVDW.TorusWalls
public import QuantumVDW.WrappedKac
public import QuantumVDW.Measurement
public import QuantumVDW.CommonNeighbor
public import QuantumVDW.WallLayer
public import QuantumVDW.LocalizationMixture

/-!
# Smooth torus averages, 3-label measurement cost, wall prices, and partition entropy
## version 0.10 — 20261226. Implements Sections 3 and 4 of the paper on `Block d ν` using `Measurement.exists_measurement_cost`, `CommonNeighbor.common_neighbor_sq`, and `WallLayer.choose_cut`.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Measurement Glue Corridor Kac GridCut Packing Walls

variable {d ν n : ℕ}

/-! ## Smooth 1D and d-dimensional torus bump kernel (Lemma 3.1) -/

/-- Smooth 1D bump: `1` on `[-1/2, 1/2]`, `0` outside `(-1, 1)`, values in `[0, 1]`. -/
def bump1D (s : ℝ) : ℝ :=
  Real.smoothTransition (2 + 2 * s) * Real.smoothTransition (2 - 2 * s)

lemma bump1D_smooth : ContDiff ℝ ∞ bump1D :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

lemma bump1D_nonneg (s : ℝ) : 0 ≤ bump1D s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma bump1D_le_one (s : ℝ) : bump1D s ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

lemma bump1D_one {s : ℝ} (hs : |s| ≤ 1 / 2) : bump1D s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  unfold bump1D
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma bump1D_zero {s : ℝ} (hs : 1 ≤ |s|) : bump1D s = 0 := by
  unfold bump1D
  rcases le_or_gt 0 s with h0 | h0
  · rw [abs_of_nonneg h0] at hs
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 - 2 * s) (by linarith), mul_zero]
  · rw [abs_of_neg h0] at hs
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 + 2 * s) (by linarith), zero_mul]

lemma bump1D_deriv_bound : ∃ Kb : ℝ, 0 < Kb ∧ ∀ s : ℝ, |deriv bump1D s| ≤ Kb := by
  obtain ⟨K, hK0, hK⟩ := Measurement.exists_deriv_bound (bump1D_smooth.of_le (by norm_num))
    (a := -1) (b := 1) (c := 0) (c' := 0)
    (fun s hs => bump1D_zero (by rw [abs_of_nonpos (by linarith)]; linarith))
    (fun s hs => bump1D_zero (by rw [abs_of_nonneg (by linarith)]; linarith))
  exact ⟨K + 1, by linarith, fun s => (hK s).trans (by linarith)⟩

lemma bump1D_lip {Kb : ℝ} (hKb : ∀ s, |deriv bump1D s| ≤ Kb) (s t : ℝ) :
    |bump1D s - bump1D t| ≤ Kb * |s - t| := by
  have hdiff : ∀ x, HasDerivAt bump1D (deriv bump1D x) x := fun x =>
    (bump1D_smooth.differentiable (by norm_num) x).hasDerivAt
  have hKnn : 0 ≤ Kb := (abs_nonneg _).trans (hKb 0)
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hdiff x).hasDerivWithinAt) (fun x _ => by simpa [Real.norm_eq_abs] using hKb x)
    convex_univ (mem_univ t) (mem_univ s)
  simpa [Real.norm_eq_abs] using hlip

/-- `d`-dimensional product bump of radius `R`. -/
def bumpD (R : ℝ) (y : Pt d) : ℝ := ∏ a : Fin d, bump1D (y a / R)

lemma bumpD_smooth (R : ℝ) : ContDiff ℝ ∞ (bumpD (d := d) R) := by
  unfold bumpD
  have h : ∀ s : Finset (Fin d), ContDiff ℝ ∞ fun y : Pt d => ∏ a ∈ s, bump1D (y a / R) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (bump1D_smooth.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) a).contDiff.div_const R)).mul ih
  exact h Finset.univ

lemma bumpD_nonneg (R : ℝ) (y : Pt d) : 0 ≤ bumpD R y :=
  Finset.prod_nonneg fun _ _ => bump1D_nonneg _

lemma prod_bump1D_le_one (R : ℝ) (y : Pt d) (s : Finset (Fin d)) :
    ∏ a ∈ s, bump1D (y a / R) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_le_one₀ (bump1D_le_one _) (Finset.prod_nonneg fun _ _ => bump1D_nonneg _) ih

lemma bumpD_le_one (R : ℝ) (y : Pt d) : bumpD R y ≤ 1 :=
  prod_bump1D_le_one R y Finset.univ

lemma bumpD_one {R : ℝ} (hR : 0 < R) {y : Pt d} (hy : ∀ a, |y a| ≤ R / 2) :
    bumpD R y = 1 :=
  Finset.prod_eq_one fun a _ => bump1D_one (by
    rw [abs_div, abs_of_pos hR]
    exact (div_le_iff₀ hR).mpr (by linarith [hy a]))

lemma bumpD_zero {R : ℝ} (hR : 0 < R) {y : Pt d} (a : Fin d) (ha : R ≤ |y a|) :
    bumpD R y = 0 := by
  refine Finset.prod_eq_zero (Finset.mem_univ a) (bump1D_zero ?_)
  rw [abs_div, abs_of_pos hR]
  exact (one_le_div hR).mpr ha

lemma bumpD_lip {Kb R : ℝ} (hR : 0 < R) (hKb : ∀ s, |deriv bump1D s| ≤ Kb) (y z : Pt d) :
    |bumpD R y - bumpD R z| ≤ (Kb / R) * ∑ a : Fin d, |y a - z a| := by
  have hKnn : 0 ≤ Kb := (abs_nonneg _).trans (hKb 0)
  have hprod : ∀ s : Finset (Fin d),
      |∏ a ∈ s, bump1D (y a / R) - ∏ a ∈ s, bump1D (z a / R)| ≤
        ∑ a ∈ s, |bump1D (y a / R) - bump1D (z a / R)| := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
      have h1 : bump1D (y a / R) * ∏ b ∈ s, bump1D (y b / R) -
          bump1D (z a / R) * ∏ b ∈ s, bump1D (z b / R) =
          (bump1D (y a / R) - bump1D (z a / R)) * ∏ b ∈ s, bump1D (y b / R) +
          bump1D (z a / R) * (∏ b ∈ s, bump1D (y b / R) - ∏ b ∈ s, bump1D (z b / R)) := by ring
      rw [h1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => bump1D_nonneg _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (prod_bump1D_le_one R y s)
      · rw [abs_mul, abs_of_nonneg (bump1D_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (bump1D_le_one _)).trans ih
  refine (hprod Finset.univ).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  calc |bump1D (y a / R) - bump1D (z a / R)|
      ≤ Kb * |y a / R - z a / R| := bump1D_lip hKb _ _
    _ = Kb / R * |y a - z a| := by
        rw [← sub_div, abs_div, abs_of_pos hR]; ring

/-- Torus-wrapped smooth kernel on a cube of side `L`. -/
def torKernel (R L : ℝ) (y : Pt d) : ℝ :=
  ∑ k ∈ radiusSet d 1, bumpD R (y + fun a => (k a : ℝ) * L)

lemma torKernel_smooth (R L : ℝ) : ContDiff ℝ ∞ (torKernel (d := d) R L) :=
  ContDiff.sum fun _ _ => (bumpD_smooth R).comp (contDiff_id.add contDiff_const)

lemma torKernel_nonneg (R L : ℝ) (y : Pt d) : 0 ≤ torKernel R L y :=
  Finset.sum_nonneg fun _ _ => bumpD_nonneg _ _

lemma torKernel_lip {Kb R L : ℝ} (hR : 0 < R) (hKb : ∀ s, |deriv bump1D s| ≤ Kb) (y z : Pt d) :
    |torKernel R L y - torKernel R L z| ≤
      ((radiusSet d 1).card : ℝ) * (Kb / R) * ∑ a : Fin d, |y a - z a| := by
  unfold torKernel
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ radiusSet d 1, |bumpD R (y + fun a => (k a : ℝ) * L) - bumpD R (z + fun a => (k a : ℝ) * L)|
      ≤ ∑ _k ∈ radiusSet d 1, (Kb / R) * ∑ a : Fin d, |y a - z a| := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h := bumpD_lip hR hKb (y + fun a => (k a : ℝ) * L) (z + fun a => (k a : ℝ) * L)
        simpa [Pi.add_apply, add_sub_add_right_eq_sub] using h
    _ = ((radiusSet d 1).card : ℝ) * (Kb / R) * ∑ a : Fin d, |y a - z a| := by
        simp [mul_assoc]

/-- Center of torus block `b : Block d ν` inside `cube d (ν * h)`. -/
def torCenter [NeZero ν] (h : ℝ) (b : Block d ν) : Pt d :=
  fun a => h * (((b a).val : ℝ) + 1 / 2)

/-- Discrete normalization `W_norm = ∑ c, torKernel R (ν*h) (torCenter h c - torCenter h 0)`. -/
def torNorm (d ν : ℕ) [NeZero ν] (R h : ℝ) : ℝ :=
  ∑ c : Block d ν, torKernel R ((ν : ℝ) * h) (torCenter h c - torCenter h (0 : Block d ν))

/-- Torus shift-invariant discrete kernel weight `α(k)`. -/
def torWeight [NeZero ν] (R h : ℝ) (k : Block d ν) : ℝ :=
  torKernel R ((ν : ℝ) * h) (torCenter h k - torCenter h (0 : Block d ν)) / torNorm d ν R h

/-- Minimal centered integer representative of a torus coordinate `a : ZMod ν` in `[-ν/2, ν/2]`. -/
def torRep [NeZero ν] (b : Block d ν) : Site d :=
  fun i => if (b i).val ≤ ν - (b i).val then ((b i).val : ℤ) else ((b i).val : ℤ) - (ν : ℤ)

lemma torRep_natAbs [NeZero ν] (b : Block d ν) (i : Fin d) :
    (torRep b i).natAbs = torCoord (b i) := by
  have hlt := (b i).val_lt
  unfold torRep torCoord
  split_ifs <;> omega

lemma torKernel_center_sub_eq_bumpD_rep [NeZero ν] {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (h2R : 2 * R < (ν : ℝ) * h) (b c : Block d ν) :
    torKernel R ((ν : ℝ) * h) (torCenter h c - torCenter h b) =
      bumpD R (fun i => (torRep (c - b) i : ℝ) * h) := by
  -- For each coordinate i, (c i).val - (b i).val - torRep (c - b) i = q i * ν with q i ∈ {-1, 0, 1}!
  have hex : ∀ i : Fin d, ∃ k₀ : ℤ, |k₀| ≤ 1 ∧
      ((c i).val : ℤ) - ((b i).val : ℤ) + k₀ * (ν : ℤ) = torRep (c - b) i := by
    intro i
    have hc := (c i).val_lt; have hb := (b i).val_lt; have hcb := ((c - b) i).val_lt
    have hdiv : ((ν : ℤ) ∣ torRep (c - b) i - (((c i).val : ℤ) - ((b i).val : ℤ))) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hr : ((torRep (c - b) i : ℤ) : ZMod ν) = (c - b) i := by
        unfold torRep; split_ifs <;> simp
      push_cast; rw [hr]; simp
    obtain ⟨q, hq⟩ := hdiv
    have hrep_bd : (torRep (c - b) i).natAbs ≤ ν / 2 := by
      rw [torRep_natAbs]; unfold torCoord; omega
    have hν0 : (0 : ℤ) < (ν : ℤ) := by exact_mod_cast NeZero.pos ν
    have hq_bd : |q| ≤ 1 := by
      rw [abs_le]
      have h1 : -(ν : ℤ) ≤ 2 * torRep (c - b) i ∧ 2 * torRep (c - b) i ≤ (ν : ℤ) := by omega
      have hcZ : (0 : ℤ) ≤ ((c i).val : ℤ) ∧ ((c i).val : ℤ) < (ν : ℤ) := by omega
      have hbZ : (0 : ℤ) ≤ ((b i).val : ℤ) ∧ ((b i).val : ℤ) < (ν : ℤ) := by omega
      constructor
      · by_contra! h
        have h' : q ≤ -2 := by omega
        nlinarith
      · by_contra! h
        have h' : 2 ≤ q := by omega
        nlinarith
    exact ⟨q, hq_bd, by linarith⟩
  choose k₀ hk0_bd hk0_eq using hex
  have hk0_mem : k₀ ∈ radiusSet d 1 := mem_radius.mpr hk0_bd
  have harg : (torCenter h c - torCenter h b + fun i => (k₀ i : ℝ) * ((ν : ℝ) * h)) =
      fun i => (torRep (c - b) i : ℝ) * h := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, torCenter]
    have hqR : ((c i).val : ℝ) - ((b i).val : ℝ) + (k₀ i : ℝ) * (ν : ℝ) = (torRep (c - b) i : ℝ) := by
      exact_mod_cast hk0_eq i
    nlinarith
  unfold torKernel
  rw [Finset.sum_eq_single k₀]
  · rw [harg]
  · intro k hk hne
    have hex_i : ∃ i : Fin d, k i ≠ k₀ i := by
      by_contra! hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex_i
    refine bumpD_zero hR i ?_
    have hsimp : (torCenter h c - torCenter h b + fun j => (k j : ℝ) * ((ν : ℝ) * h)) i =
        ((torRep (c - b) i : ℝ) + ((k i - k₀ i : ℤ) : ℝ) * (ν : ℝ)) * h := by
      simp only [Pi.add_apply, Pi.sub_apply, torCenter, Int.cast_sub]
      have hqR : ((c i).val : ℝ) - ((b i).val : ℝ) + (k₀ i : ℝ) * (ν : ℝ) = (torRep (c - b) i : ℝ) := by
        exact_mod_cast hk0_eq i
      nlinarith
    rw [hsimp, abs_mul, abs_of_pos hh]
    have hrep_bd : |(torRep (c - b) i : ℝ)| ≤ (ν : ℝ) / 2 := by
      have h1 : (torRep (c - b) i).natAbs ≤ ν / 2 := by
        rw [torRep_natAbs]; unfold torCoord; have := ((c - b) i).val_lt; omega
      have h2 : 2 * (torRep (c - b) i).natAbs ≤ ν := by omega
      have h3 : (2 : ℝ) * |(torRep (c - b) i : ℝ)| ≤ (ν : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
      linarith
    have hdiff_ge1 : (1 : ℝ) ≤ |((k i - k₀ i : ℤ) : ℝ)| := by
      have hne0 : k i - k₀ i ≠ 0 := sub_ne_zero.mpr hi
      have h1 : 1 ≤ (k i - k₀ i).natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hne0)
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h1
    have hge_half : (ν : ℝ) / 2 ≤ |(torRep (c - b) i : ℝ) + ((k i - k₀ i : ℤ) : ℝ) * (ν : ℝ)| := by
      have htri := abs_sub_le (((k i - k₀ i : ℤ) : ℝ) * (ν : ℝ))
        ((torRep (c - b) i : ℝ) + ((k i - k₀ i : ℤ) : ℝ) * (ν : ℝ)) 0
      have heq : ((k i - k₀ i : ℤ) : ℝ) * (ν : ℝ) -
          ((torRep (c - b) i : ℝ) + ((k i - k₀ i : ℤ) : ℝ) * (ν : ℝ)) = -(torRep (c - b) i : ℝ) := by ring
      rw [sub_zero, sub_zero, heq, abs_neg, abs_mul,
        abs_of_nonneg (show (0 : ℝ) ≤ (ν : ℝ) from Nat.cast_nonneg ν)] at htri
      have h1 : (ν : ℝ) ≤ |((k i - k₀ i : ℤ) : ℝ)| * (ν : ℝ) :=
        le_mul_of_one_le_left (Nat.cast_nonneg ν) hdiff_ge1
      linarith
    nlinarith
  · intro hnot; exact absurd hk0_mem hnot

lemma torKernel_center_sub [NeZero ν] {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (h2R : 2 * R < (ν : ℝ) * h) (b c : Block d ν) :
    torKernel R ((ν : ℝ) * h) (torCenter h c - torCenter h b) =
      torKernel R ((ν : ℝ) * h) (torCenter h (c - b) - torCenter h (0 : Block d ν)) := by
  rw [torKernel_center_sub_eq_bumpD_rep hR hh h2R b c,
    torKernel_center_sub_eq_bumpD_rep hR hh h2R 0 (c - b), sub_zero]

lemma torNorm_ge_one (d ν : ℕ) [NeZero ν] (R h : ℝ) : 1 ≤ torNorm d ν R h := by
  have h0 : torKernel R ((ν : ℝ) * h) (torCenter h (0 : Block d ν) - torCenter h (0 : Block d ν)) ≤
      torNorm d ν R h :=
    Finset.single_le_sum (f := fun c : Block d ν => torKernel R ((ν : ℝ) * h) (torCenter h c - torCenter h (0 : Block d ν)))
      (fun c _ => torKernel_nonneg _ _ _) (Finset.mem_univ (0 : Block d ν))
  have h1 : 1 ≤ torKernel R ((ν : ℝ) * h) (0 : Pt d) := by
    have h0m : (0 : Site d) ∈ radiusSet d 1 := mem_radius.mpr fun _ => by simp
    have hs := Finset.single_le_sum (f := fun k => bumpD R ((0 : Pt d) + fun a => (k a : ℝ) * ((ν : ℝ) * h)))
      (fun _ _ => bumpD_nonneg _ _) h0m
    have hb0 : bumpD R (0 : Pt d) = 1 := by
      unfold bumpD
      exact Finset.prod_eq_one fun a _ => by
        simp only [Pi.zero_apply, zero_div]
        exact bump1D_one (by norm_num)
    have h0arg : ((0 : Pt d) + fun a => (((0 : Site d) a : ℤ) : ℝ) * ((ν : ℝ) * h)) = (0 : Pt d) := by
      ext a; simp
    rw [h0arg, hb0] at hs
    exact hs
  rw [sub_self] at h0
  exact h1.trans h0

lemma torNorm_lower [NeZero ν] {R h : ℝ} (hR : 2 * h ≤ R) (hh : 0 < h) (h2R : 2 * R < (ν : ℝ) * h) :
    (R / (4 * h)) ^ d ≤ torNorm d ν R h := by
  let q : ℕ := ⌊R / (2 * h)⌋₊
  have hR0 : 0 < R := by linarith
  have hq_pos : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by
    rw [one_le_div (by positivity)]; linarith)).ne'
  have hq_lt : q < ν := by
    have h1 : (q : ℝ) ≤ R / (2 * h) := Nat.floor_le (by positivity)
    have h2 : (q : ℝ) < (ν : ℝ) := by
      have : R / (2 * h) < (ν : ℝ) := by rw [div_lt_iff₀ (by positivity)]; linarith
      linarith
    exact_mod_cast h2
  -- Every block c with (c a).val < q has |torCenter h c a - torCenter h 0 a| ≤ R / 2, so bumpD = 1!
  let S : Finset (Block d ν) := Finset.univ.filter fun c => ∀ a, (c a).val < q
  have hS_card : S.card = q ^ d := by
    let f : (Fin d → Fin q) → Block d ν := fun g a => ((g a).val : ZMod ν)
    have hf_inj : Function.Injective f := by
      intro g₁ g₂ heq
      funext a
      have ha := congrFun heq a
      simp only [f] at ha
      have h1 : ((g₁ a).val : ZMod ν).val = (g₁ a).val := ZMod.val_natCast_of_lt ((g₁ a).isLt.trans hq_lt)
      have h2 : ((g₂ a).val : ZMod ν).val = (g₂ a).val := ZMod.val_natCast_of_lt ((g₂ a).isLt.trans hq_lt)
      exact Fin.ext (by rw [← h1, ha, h2])
    have hS_eq : S = Finset.univ.image f := by
      ext c
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hc
        refine ⟨fun a => ⟨(c a).val, hc a⟩, ?_⟩
        funext a; simp [f]
      · rintro ⟨g, rfl⟩ a
        simp only [f]
        rw [ZMod.val_natCast_of_lt ((g a).isLt.trans hq_lt)]
        exact (g a).isLt
    rw [hS_eq, Finset.card_image_of_injective _ hf_inj]
    simp
  have hterm : ∀ c ∈ S, 1 ≤ torKernel R ((ν : ℝ) * h) (torCenter h c - torCenter h (0 : Block d ν)) := by
    intro c hc
    have h0m : (0 : Site d) ∈ radiusSet d 1 := mem_radius.mpr fun _ => by simp
    have hs := Finset.single_le_sum
      (f := fun k => bumpD R (torCenter h c - torCenter h (0 : Block d ν) + fun a => (k a : ℝ) * ((ν : ℝ) * h)))
      (fun _ _ => bumpD_nonneg _ _) h0m
    have h1 : bumpD R (torCenter h c - torCenter h (0 : Block d ν)) = 1 := by
      refine bumpD_one (by linarith) fun a => ?_
      simp only [Pi.sub_apply, torCenter, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_add]
      have hc_lt : ((c a).val : ℝ) ≤ (q : ℝ) := by exact_mod_cast ((Finset.mem_filter.mp hc).2 a).le
      have hq_le : (q : ℝ) ≤ R / (2 * h) := Nat.floor_le (by positivity)
      have hnn : 0 ≤ h * (((c a).val : ℝ) + 1 / 2) - h * (1 / 2) := by
        have : (0 : ℝ) ≤ (c a).val := Nat.cast_nonneg _; nlinarith
      rw [abs_of_nonneg hnn]
      have : h * ((c a).val : ℝ) ≤ R / 2 := by
        calc h * ((c a).val : ℝ) ≤ h * (R / (2 * h)) := mul_le_mul_of_nonneg_left (hc_lt.trans hq_le) hh.le
          _ = R / 2 := by field_simp
      linarith
    have h0arg : torCenter h c - torCenter h (0 : Block d ν) +
        (fun a => (((0 : Site d) a : ℤ) : ℝ) * ((ν : ℝ) * h)) =
        torCenter h c - torCenter h (0 : Block d ν) := by ext a; simp
    rw [h0arg, h1] at hs
    exact hs
  have hge : (q : ℝ) ^ d ≤ torNorm d ν R h := by
    calc (q : ℝ) ^ d = (S.card : ℝ) := by exact_mod_cast hS_card.symm
      _ = ∑ _c ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ c ∈ S, torKernel R ((ν : ℝ) * h) (torCenter h c - torCenter h (0 : Block d ν)) :=
          Finset.sum_le_sum hterm
      _ ≤ torNorm d ν R h :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => torKernel_nonneg _ _ _
  have hq_ge : R / (4 * h) ≤ (q : ℝ) := by
    have hfl := Nat.lt_floor_add_one (R / (2 * h))
    have h1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq_pos
    linarith [show R / (2 * h) = 2 * (R / (4 * h)) by ring]
  exact (pow_le_pow_left₀ (by positivity) hq_ge d).trans hge

lemma torWeight_nonneg [NeZero ν] (R h : ℝ) (k : Block d ν) :
    0 ≤ torWeight (d := d) (ν := ν) R h k :=
  div_nonneg (torKernel_nonneg _ _ _) ((zero_lt_one.trans_le (torNorm_ge_one d ν R h)).le)

lemma torWeight_sum [NeZero ν] (R h : ℝ) :
    ∑ k : Block d ν, torWeight (d := d) (ν := ν) R h k = 1 := by
  unfold torWeight
  rw [← Finset.sum_div]
  exact div_self (zero_lt_one.trans_le (torNorm_ge_one d ν R h)).ne'

lemma torWeight_support [NeZero ν] {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (h2R : 2 * R < (ν : ℝ) * h) {k : Block d ν} (hk : R / h ≤ (torDist k 0 : ℝ)) :
    torWeight (d := d) (ν := ν) R h k = 0 := by
  unfold torWeight
  suffices hz : torKernel R ((ν : ℝ) * h) (torCenter h k - torCenter h (0 : Block d ν)) = 0 by simp [hz]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hex : ∃ a : Fin d, R / h ≤ (torCoord (k a) : ℝ) := by
    by_contra! hall
    have hsup : (torDist k 0 : ℝ) < R / h := by
      have hmax : torDist k 0 = Finset.univ.sup fun a => torCoord (k a) := by
        simp [torDist]
      rw [hmax]
      by_cases hne : (Finset.univ : Finset (Fin d)).Nonempty
      · obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup _ hne fun a => torCoord (k a)
        rw [ha]; exact hall a
      · have hd0 : (Finset.univ.sup fun a : Fin d => torCoord (k a)) = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        rw [hd0]; simp; positivity
    linarith
  obtain ⟨a, ha⟩ := hex
  refine bumpD_zero hR a ?_
  simp only [Pi.add_apply, Pi.sub_apply, torCenter, Pi.zero_apply, ZMod.val_zero, Nat.cast_zero,
    zero_add]
  have hm1 := abs_le.mp (mem_radius.mp hm a)
  have hka := (k a).val_lt
  have htc : (torCoord (k a) : ℝ) * h ≤ |h * ((k a).val : ℝ) + (m a : ℝ) * ((ν : ℝ) * h)| := by
    have hcases : m a = -1 ∨ m a = 0 ∨ m a = 1 := by omega
    unfold torCoord
    rcases hcases with h1 | h1 | h1
    · rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul]
      have hneg : h * ((k a).val : ℝ) + -((ν : ℝ) * h) = -(((ν - (k a).val : ℕ) : ℝ) * h) := by
        rw [Nat.cast_sub hka.le]; ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
      have hmin : ((min (k a).val (ν - (k a).val) : ℕ) : ℝ) ≤ ((ν - (k a).val : ℕ) : ℝ) := by
        exact_mod_cast min_le_right (k a).val (ν - (k a).val)
      exact mul_le_mul_of_nonneg_right hmin hh.le
    · rw [h1, Int.cast_zero, zero_mul, add_zero, abs_of_nonneg (by positivity), mul_comm h]
      have hmin : ((min (k a).val (ν - (k a).val) : ℕ) : ℝ) ≤ ((k a).val : ℝ) := by
        exact_mod_cast min_le_left (k a).val (ν - (k a).val)
      exact mul_le_mul_of_nonneg_right hmin hh.le
    · rw [h1, Int.cast_one, one_mul, abs_of_nonneg (by positivity)]
      have hge : ((k a).val : ℝ) * h ≤ h * ((k a).val : ℝ) + (ν : ℝ) * h := by
        have : 0 ≤ (ν : ℝ) * h := by positivity
        linarith
      have hmin : ((min (k a).val (ν - (k a).val) : ℕ) : ℝ) ≤ ((k a).val : ℝ) := by
        exact_mod_cast min_le_left (k a).val (ν - (k a).val)
      exact (mul_le_mul_of_nonneg_right hmin hh.le).trans hge
  have hRle : R ≤ (torCoord (k a) : ℝ) * h := (div_le_iff₀ hh).mp ha
  have hsimp : h * (((k a).val : ℝ) + 1 / 2) - h * (1 / 2) + (m a : ℝ) * ((ν : ℝ) * h) =
      h * ((k a).val : ℝ) + (m a : ℝ) * ((ν : ℝ) * h) := by ring
  rw [hsimp]
  exact hRle.trans htc

/-- The smooth torus average `m̃_b(X)` of Section 3.1. -/
def torSmooth [NeZero ν] (R h : ℝ) (b : Block d ν) (x : Position d n) : ℝ :=
  (1 / (h ^ d * torNorm d ν R h)) *
    ∑ i : Fin n, torKernel R ((ν : ℝ) * h) (x i - torCenter h b)

lemma torSmooth_smooth [NeZero ν] (R h : ℝ) (b : Block d ν) :
    ContDiff ℝ ∞ (torSmooth (d := d) (ν := ν) (n := n) R h b) :=
  contDiff_const.mul (ContDiff.sum fun i _ =>
    (torKernel_smooth R ((ν : ℝ) * h)).comp
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) i).contDiff).sub contDiff_const))

lemma torSmooth_symm [NeZero ν] (R h : ℝ) (b : Block d ν)
    (π : Equiv.Perm (Fin n)) (x : Position d n) :
    torSmooth R h b (x ∘ π) = torSmooth R h b x := by
  unfold torSmooth
  congr 1
  exact Equiv.sum_comp π (fun i => torKernel R ((ν : ℝ) * h) (x i - torCenter h b))

/-- Discrete cell density `u b x = number h (torLift b) x / h^d` and weighted average. -/
def torDensity [NeZero ν] (h : ℝ) (b : Block d ν) (x : Position d n) : ℝ :=
  number h (torLift b) x / h ^ d

def torAvg [NeZero ν] (R h : ℝ) (u : Block d ν → ℝ) (b : Block d ν) : ℝ :=
  ∑ c : Block d ν, torWeight R h (c - b) * u c

/-- **Lemma 3.1 (accuracy & Lipschitz)**: `torSmooth` is within `C * h / R` of `torAvg`
and varies by at most `C * (s * h / R)` over steps of torus distance `s`. -/
lemma torSmooth_close [NeZero ν] {Kb R h : ℝ} (hR : 2 * h ≤ R) (hh : 1 ≤ h)
    (h2R : 2 * R < (ν : ℝ) * h) (hKb : ∀ s, |deriv bump1D s| ≤ Kb)
    {x : Position d n} (hx : separated x) (hcube : ∀ i, x i ∈ cube d ((ν : ℝ) * h))
    (b : Block d ν) :
    |torSmooth R h b x - torAvg R h (fun c => torDensity h c x) b| ≤
      ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hR0 : 0 < R := by linarith
  have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb 0)
  have hnorm_pos : 0 < torNorm d ν R h := zero_lt_one.trans_le (torNorm_ge_one d ν R h)
  -- Partition Fin n by which block c contains x i
  have hpart : ∀ i : Fin n, ∃! c : Block d ν, x i ∈ box h (torLift c) := by
    intro i
    let c : Block d ν := fun a => (⌊x i a / h⌋₊ : ZMod ν)
    have hc_val : ∀ a, (c a).val = ⌊x i a / h⌋₊ := fun a => by
      have h1 : x i a / h < (ν : ℝ) := (div_lt_iff₀ hh0).mpr (by
        have := (hcube i a (mem_univ _)).2; linarith)
      have hlt : ⌊x i a / h⌋₊ < ν := Nat.floor_lt (div_nonneg (hcube i a (mem_univ _)).1.le hh0.le) |>.mpr h1
      exact ZMod.val_natCast_of_lt hlt
    refine ⟨c, fun a _ => ?_, fun c' hc' => ?_⟩
    · simp only [torLift, hc_val a, mem_Ico, Int.cast_natCast]
      have hnn : 0 ≤ x i a / h := div_nonneg (hcube i a (mem_univ _)).1.le hh0.le
      constructor
      · have := (le_div_iff₀ hh0).mp (Nat.floor_le hnn); linarith
      · have := (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one (x i a / h)); linarith
    · funext a
      have ha1 := hc' a (mem_univ _)
      simp only [torLift, mem_Ico, Int.cast_natCast] at ha1
      have hfl : ⌊x i a / h⌋₊ = (c' a).val :=
        (Nat.floor_eq_iff (div_nonneg (hcube i a (mem_univ _)).1.le hh0.le)).mpr
          ⟨(le_div_iff₀ hh0).mpr (by linarith [ha1.1]), (div_lt_iff₀ hh0).mpr (by linarith [ha1.2])⟩
      simp [c, hfl]
  -- Rewrite torAvg as a sum over i : Fin n of torKernel at torCenter of i's block
  let blk : Fin n → Block d ν := fun i => (hpart i).choose
  have hblk_mem (i : Fin n) : x i ∈ box h (torLift (blk i)) := (hpart i).choose_spec.1
  have hblk_eq (i : Fin n) (c : Block d ν) : x i ∈ box h (torLift c) ↔ blk i = c :=
    ⟨fun h => ((hpart i).choose_spec.2 c h).symm, fun h => h ▸ hblk_mem i⟩
  have havg_eq : torAvg R h (fun c => torDensity h c x) b =
      (1 / (h ^ d * torNorm d ν R h)) *
        ∑ i : Fin n, torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b) := by
    unfold torAvg torWeight torDensity
    have hsum_c : ∀ c : Block d ν,
        torKernel R ((ν : ℝ) * h) (torCenter h (c - b) - torCenter h (0 : Block d ν)) /
            torNorm d ν R h * (number h (torLift c) x / h ^ d) =
        (1 / (h ^ d * torNorm d ν R h)) *
          ∑ i ∈ Finset.univ.filter (fun i => blk i = c),
            torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b) := by
      intro c
      rw [← torKernel_center_sub hR0 hh0 h2R b c]
      have hocc : occupants h (torLift c) x = Finset.univ.filter (fun i => blk i = c) := by
        ext i; simp [occupants, mem_selected, hblk_eq i c]
      have hnum : number h (torLift c) x = ((Finset.univ.filter fun i => blk i = c).card : ℝ) := by
        rw [number, hocc]
      rw [hnum]
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i => blk i = c),
          torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b) =
          ((Finset.univ.filter fun i => blk i = c).card : ℝ) *
            torKernel R ((ν : ℝ) * h) (torCenter h c - torCenter h b) := by
        rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]]
        simp
      rw [hcongr]
      field_simp
    simp_rw [hsum_c]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_biUnion (fun c₁ _ c₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
      hne (h1.symm.trans h2))]
    refine Finset.sum_congr (by ext i; simp) fun _ _ => rfl
  rw [havg_eq, torSmooth, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
  -- Only particles with torDist (blk i) b ≤ R/h + 2 can have nonzero difference!
  let Near := Finset.univ.filter fun i : Fin n =>
    torKernel R ((ν : ℝ) * h) (x i - torCenter h b) ≠ 0 ∨
    torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b) ≠ 0
  have hNear_card : (Near.card : ℝ) ≤ (5 * ((d : ℝ) + 3)) ^ d * R ^ d := by
    -- Every i ∈ Near lies in one of the (radiusSet d 1) boxes of side 2*(R + h) around torCenter h b - L*k
    -- Actually, for each k ∈ radiusSet d 1, at most cellCount d (2*R + 2*h) particles have |x i - c_b + L*k| ≤ R + h
    -- Wait: with torKernel, simpler: count blocks c with torDist c b ≤ ⌈R/h⌉ + 1, each has ≤ cellCount d h particles!
    let rad : ℕ := ⌈R / h⌉₊ + 1
    let Bnear := Finset.univ.filter fun c : Block d ν => torDist c b ≤ rad
    have hsub : Near ⊆ Bnear.biUnion fun c => occupants h (torLift c) x := by
      intro i hi
      refine Finset.mem_biUnion.mpr ⟨blk i, ?_, mem_selected.mpr (hblk_mem i)⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      -- If torDist (blk i) b > rad, then BOTH torKernel terms vanish!
      by_contra! hgt
      have hfar_c : R / h ≤ (torDist (blk i - b) 0 : ℝ) := by
        have heq : torDist (blk i - b) 0 = torDist (blk i) b := by
          have := torDist_add_right (blk i - b) 0 b
          simpa using this.symm
        rw [heq]
        have : (⌈R / h⌉₊ : ℝ) ≤ (torDist (blk i) b : ℝ) := by exact_mod_cast (by omega : ⌈R / h⌉₊ ≤ torDist (blk i) b)
        exact (Nat.le_ceil (R / h)).trans this
      have hterm2 : torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b) = 0 := by
        rw [torKernel_center_sub hR0 hh0 h2R b (blk i)]
        have hw0 := torWeight_support hR0 hh0 h2R hfar_c
        unfold torWeight at hw0
        exact (div_eq_zero_iff.mp hw0).resolve_right hnorm_pos.ne'
      have hterm1 : torKernel R ((ν : ℝ) * h) (x i - torCenter h b) = 0 := by
        -- Since |x i a - torCenter h (blk i) a| ≤ h/2 and torDist (blk i) b ≥ R/h + 2,
        -- every shifted coordinate has |x i a - torCenter h b a + k a * L| ≥ R!
        refine Finset.sum_eq_zero fun k hk => ?_
        have hgt_a : ∃ a : Fin d, rad < torCoord (blk i a - b a) := by
          by_contra! hall
          exact hgt.not_ge (torDist_le_iff.mpr hall)
        obtain ⟨a, ha⟩ := hgt_a
        refine bumpD_zero hR0 a ?_
        have hxi := hblk_mem i a (mem_univ _)
        simp only [torLift, mem_Ico, Int.cast_natCast] at hxi
        have hcent : |x i a - torCenter h (blk i) a| ≤ h / 2 := by
          simp only [torCenter]; rw [abs_le]; constructor <;> linarith
        have hdiff_c : |torCenter h (blk i) a - torCenter h b a + (k a : ℝ) * ((ν : ℝ) * h)| ≥
            (torCoord (blk i a - b a) : ℝ) * h := by
          have hdiv : ((ν : ℤ) ∣ (((blk i a).val : ℤ) - ((b a).val : ℤ)) - (((blk i a - b a).val : ℤ))) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
          obtain ⟨q, hq⟩ := hdiv
          have hqR : (((blk i a).val : ℝ) - ((b a).val : ℝ)) = ((blk i a - b a).val : ℝ) + (ν : ℝ) * (q : ℝ) := by
            have : (((blk i a).val : ℝ) - ((b a).val : ℝ)) - ((blk i a - b a).val : ℝ) = (ν : ℝ) * (q : ℝ) := by
              exact_mod_cast hq
            linarith
          have heq_coord : torCenter h (blk i) a - torCenter h b a + (k a : ℝ) * ((ν : ℝ) * h) =
              (((blk i a - b a).val : ℝ) + ((q + k a : ℤ) : ℝ) * (ν : ℝ)) * h := by
            simp only [torCenter, Int.cast_add]; nlinarith
          rw [heq_coord, abs_mul, abs_of_pos hh0]
          refine mul_le_mul_of_nonneg_right ?_ hh0.le
          set m : ℤ := q + k a
          have hvlt := (blk i a - b a).val_lt
          unfold torCoord
          by_cases hm0 : 0 ≤ m
          · have hnn : 0 ≤ ((blk i a - b a).val : ℝ) + (m : ℝ) * (ν : ℝ) := by
              have : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
              positivity
            rw [abs_of_nonneg hnn]
            have : (0 : ℝ) ≤ (m : ℝ) * (ν : ℝ) := mul_nonneg (by exact_mod_cast hm0) (Nat.cast_nonneg _)
            have hle : ((min (blk i a - b a).val (ν - (blk i a - b a).val) : ℕ) : ℝ) ≤ ((blk i a - b a).val : ℝ) := by
              exact_mod_cast min_le_left (blk i a - b a).val (ν - (blk i a - b a).val)
            linarith
          · have hm1 : m ≤ -1 := by omega
            have hnp : ((blk i a - b a).val : ℝ) + (m : ℝ) * (ν : ℝ) ≤ -((ν - (blk i a - b a).val : ℕ) : ℝ) := by
              rw [Nat.cast_sub hvlt.le]
              have : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
              nlinarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
            rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg (ν - (blk i a - b a).val) : (0 : ℝ) ≤ _)])]
            have hle : ((min (blk i a - b a).val (ν - (blk i a - b a).val) : ℕ) : ℝ) ≤ ((ν - (blk i a - b a).val : ℕ) : ℝ) := by
              exact_mod_cast min_le_right (blk i a - b a).val (ν - (blk i a - b a).val)
            linarith
        have htri : |torCenter h (blk i) a - torCenter h b a + (k a : ℝ) * ((ν : ℝ) * h)| ≤
            |x i a - torCenter h b a + (k a : ℝ) * ((ν : ℝ) * h)| + |x i a - torCenter h (blk i) a| := by
          have := abs_sub_le (torCenter h (blk i) a - torCenter h b a + (k a : ℝ) * ((ν : ℝ) * h))
            (x i a - torCenter h b a + (k a : ℝ) * ((ν : ℝ) * h)) 0
          have heq : (torCenter h (blk i) a - torCenter h b a + (k a : ℝ) * ((ν : ℝ) * h)) -
              (x i a - torCenter h b a + (k a : ℝ) * ((ν : ℝ) * h)) = -(x i a - torCenter h (blk i) a) := by ring
          rw [sub_zero, sub_zero, heq, abs_neg] at this
          linarith
        have hge_R : R + h ≤ (torCoord (blk i a - b a) : ℝ) * h := by
          have h1 : (⌈R / h⌉₊ : ℝ) + 2 ≤ (torCoord (blk i a - b a) : ℝ) := by
            have : ⌈R / h⌉₊ + 2 ≤ torCoord (blk i a - b a) := by unfold rad at ha; omega
            exact_mod_cast this
          have h2 : R / h + 1 ≤ (torCoord (blk i a - b a) : ℝ) := by linarith [Nat.le_ceil (R / h)]
          calc R + h = (R / h + 1) * h := by field_simp
            _ ≤ (torCoord (blk i a - b a) : ℝ) * h := mul_le_mul_of_nonneg_right h2 hh0.le
        simp only [Pi.add_apply, Pi.sub_apply]
        linarith
      rcases (Finset.mem_filter.mp hi).2 with h1 | h2
      · exact h1 hterm1
      · exact h2 hterm2
    -- Card of Bnear ≤ (2*rad + 1)^d, each block has ≤ cellCount d h particles!
    have hBnear : Bnear.card ≤ (2 * rad + 1) ^ d := by
      let f : Site d → Block d ν := fun s => b + torProj ν s
      have hsubB : Bnear ⊆ (radiusSet d rad).image f := by
        intro c hc
        have hd_c := (Finset.mem_filter.mp hc).2
        obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift b) c
        refine Finset.mem_image.mpr ⟨t - torLift b, ?_, ?_⟩
        · rw [mem_radius]
          intro a
          have h1 := htdist a; rw [torProj_torLift] at h1
          have h2 := torDist_le_iff.mp hd_c a
          have hsym : torCoord (c a - b a) = torCoord (b a - c a) := by rw [← neg_sub, torCoord_neg]
          simp only [Pi.sub_apply]
          rw [abs_le]; omega
        · simp only [f]
          funext a
          have := congrFun htproj a
          simp only [torProj, Pi.add_apply, Pi.sub_apply] at this ⊢
          rw [← this]; simp [torLift]
      calc Bnear.card ≤ ((radiusSet d rad).image f).card := Finset.card_le_card hsubB
        _ ≤ (radiusSet d rad).card := Finset.card_image_le
        _ = (2 * rad + 1) ^ d := by
            simp only [radiusSet, Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ,
              Fintype.card_fin]
            congr 1; omega
    have hocc_le (c : Block d ν) : ((occupants h (torLift c) x).card : ℝ) ≤ cellCount d h := by
      refine card_le_cellCount hx _ (fun a => h * ((torLift c a : ℤ) : ℝ)) hh0.le fun i hi a => ?_
      have h1 := (mem_selected.mp hi) a (mem_univ _)
      exact ⟨h1.1, h1.2.le⟩
    have hrad_le : (2 * (rad : ℝ) + 1) ≤ 5 * (R / h) := by
      have hceil : (⌈R / h⌉₊ : ℝ) < R / h + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 ≤ R / h := (le_div_iff₀ hh0).mpr hR
      have hrad_eq : (rad : ℝ) = (⌈R / h⌉₊ : ℝ) + 1 := by simp [rad]
      linarith
    calc (Near.card : ℝ)
        ≤ ((Bnear.biUnion fun c => occupants h (torLift c) x).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Bnear, ((occupants h (torLift c) x).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ Bnear, cellCount d h := Finset.sum_le_sum fun c _ => hocc_le c
      _ = (Bnear.card : ℝ) * cellCount d h := by simp
      _ ≤ ((2 * (rad : ℝ) + 1) ^ d) * cellCount d h := by
          refine mul_le_mul_of_nonneg_right ?_ (cellCount_nonneg hh0.le)
          exact_mod_cast hBnear
      _ ≤ (5 * (R / h)) ^ d * (((d : ℝ) + 3) * h) ^ d := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hrad_le d) ?_
            (cellCount_nonneg hh0.le) (by positivity)
          unfold cellCount
          exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
      _ = (5 * ((d : ℝ) + 3)) ^ d * R ^ d := by
          rw [← mul_pow, show 5 * (R / h) * (((d : ℝ) + 3) * h) = 5 * ((d : ℝ) + 3) * R by
            field_simp [hh0.ne'], mul_pow]
  -- Now bound each term in Near using torKernel_lip and |x i a - torCenter h (blk i) a| ≤ h / 2
  have hsum_le : |∑ i : Fin n, torKernel R ((ν : ℝ) * h) (x i - torCenter h b) -
      ∑ i : Fin n, torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b)| ≤
      (Near.card : ℝ) * (((radiusSet d 1).card : ℝ) * (Kb / R) * ((d : ℝ) * h)) := by
    rw [← Finset.sum_sub_distrib]
    have hfilt : ∑ i : Fin n, (torKernel R ((ν : ℝ) * h) (x i - torCenter h b) -
        torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b)) =
        ∑ i ∈ Near, (torKernel R ((ν : ℝ) * h) (x i - torCenter h b) -
          torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b)) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Near) fun i _ hi => ?_
      simp only [Near, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_ne_iff] at hi
      rw [hi.1, hi.2, sub_self]
    rw [hfilt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Near, |torKernel R ((ν : ℝ) * h) (x i - torCenter h b) -
            torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b)|
        ≤ ∑ _i ∈ Near, ((radiusSet d 1).card : ℝ) * (Kb / R) * ((d : ℝ) * h) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (torKernel_lip hR0 hKb _ _).trans ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hcoord (a : Fin d) : |(x i - torCenter h b) a - (torCenter h (blk i) - torCenter h b) a| ≤ h := by
            have hxi := hblk_mem i a (mem_univ _)
            simp only [torLift, mem_Ico, Int.cast_natCast] at hxi
            simp only [Pi.sub_apply, sub_sub_sub_cancel_right, torCenter]
            rw [abs_le]; constructor <;> linarith
          calc ∑ a : Fin d, |(x i - torCenter h b) a - (torCenter h (blk i) - torCenter h b) a|
              ≤ ∑ _a : Fin d, h := Finset.sum_le_sum fun a _ => hcoord a
            _ = (d : ℝ) * h := by simp
      _ = (Near.card : ℝ) * (((radiusSet d 1).card : ℝ) * (Kb / R) * ((d : ℝ) * h)) := by simp
  have hnorm_lo : (R / 4) ^ d ≤ h ^ d * torNorm d ν R h := by
    have h1 := mul_le_mul_of_nonneg_left (torNorm_lower (d := d) hR hh0 h2R) (by positivity : 0 ≤ h ^ d)
    refine le_trans (le_of_eq ?_) h1
    rw [← mul_pow, show h * (R / (4 * h)) = R / 4 by field_simp]
  have hinv_le : 1 / (h ^ d * torNorm d ν R h) ≤ (4 / R) ^ d := by
    rw [one_div, show (4 / R) ^ d = ((R / 4) ^ d)⁻¹ by rw [← inv_pow, inv_div]]
    exact inv_anti₀ (by positivity) hnorm_lo
  calc 1 / (h ^ d * torNorm d ν R h) *
        |∑ i : Fin n, torKernel R ((ν : ℝ) * h) (x i - torCenter h b) -
          ∑ i : Fin n, torKernel R ((ν : ℝ) * h) (torCenter h (blk i) - torCenter h b)|
      ≤ (4 / R) ^ d * ((5 * ((d : ℝ) + 3)) ^ d * R ^ d *
          (((radiusSet d 1).card : ℝ) * (Kb / R) * ((d : ℝ) * h))) := by
        refine mul_le_mul hinv_le (hsum_le.trans (mul_le_mul_of_nonneg_right hNear_card (by positivity)))
          (abs_nonneg _) (by positivity)
    _ = ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R) := by
        have hpow : (4 / R) ^ d * ((5 * ((d : ℝ) + 3)) ^ d * R ^ d) = (20 * ((d : ℝ) + 3)) ^ d := by
          rw [div_pow, show (4 : ℝ) ^ d / R ^ d * ((5 * ((d : ℝ) + 3)) ^ d * R ^ d) =
            (4 : ℝ) ^ d * (5 * ((d : ℝ) + 3)) ^ d by field_simp [hR0.ne']]
          rw [← mul_pow]
          congr 1; ring
        calc (4 / R) ^ d * ((5 * ((d : ℝ) + 3)) ^ d * R ^ d *
              (((radiusSet d 1).card : ℝ) * (Kb / R) * ((d : ℝ) * h)))
            = ((4 / R) ^ d * ((5 * ((d : ℝ) + 3)) ^ d * R ^ d)) *
              (((radiusSet d 1).card : ℝ) * (Kb / R) * ((d : ℝ) * h)) := by ring
          _ = (20 * ((d : ℝ) + 3)) ^ d * (((radiusSet d 1).card : ℝ) * (Kb / R) * ((d : ℝ) * h)) := by
              rw [hpow]
          _ = _ := by ring

lemma torKernel_eq_bumpD_rep [NeZero ν] {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (h2R : 2 * R < (ν : ℝ) * h) (a : Block d ν) :
    torKernel R ((ν : ℝ) * h) (torCenter h a - torCenter h (0 : Block d ν)) =
      bumpD R (fun i => (torRep a i : ℝ) * h) := by
  simpa using torKernel_center_sub_eq_bumpD_rep hR hh h2R 0 a

/-- **Lemma 3.1 (Lipschitz in `b`)**: `torSmooth` changes by at most `C * ((2 + s) * h / R)`
when `b` and `b'` are at torus distance at most `s`. -/
lemma torSmooth_lip [NeZero ν] {Kb R h : ℝ} (hR : 2 * h ≤ R) (hh : 1 ≤ h)
    (hKb : ∀ s, |deriv bump1D s| ≤ Kb)
    {x : Position d n} (hx : separated x) (hcube : ∀ i, x i ∈ cube d ((ν : ℝ) * h))
    {b b' : Block d ν} {s : ℕ} (hs : torDist b b' ≤ s)
    (h2R : 8 * R + 4 * ((s : ℝ) + 4) * h < (ν : ℝ) * h) :
    |torSmooth R h b x - torSmooth R h b' x| ≤
      2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d *
        ((2 + (s : ℝ)) * h / R) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hR0 : 0 < R := by linarith
  have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb 0)
  have h2R' : 2 * R < (ν : ℝ) * h := by
    have : 0 ≤ 4 * ((s : ℝ) + 4) * h := by positivity
    linarith
  have h1 := torSmooth_close hR hh h2R' hKb hx hcube b
  have h2 := torSmooth_close hR hh h2R' hKb hx hcube b'
  have hcap (c : Block d ν) : 0 ≤ torDensity h c x ∧ torDensity h c x ≤ ((d : ℝ) + 3) ^ d := by
    unfold torDensity
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have hcard : number h (torLift c) x ≤ cellCount d h :=
      card_le_cellCount hx _ (fun a => h * ((torLift c a : ℤ) : ℝ)) hh0.le fun i hi a => by
        have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
    refine hcard.trans ?_
    unfold cellCount
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
  have havg : |torAvg R h (fun c => torDensity h c x) b -
      torAvg R h (fun c => torDensity h c x) b'| ≤
      2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * ((s : ℝ) * h / R) := by
    unfold torAvg
    rw [← Finset.sum_sub_distrib]
    have hterm_eq (c : Block d ν) :
        torWeight R h (c - b) * torDensity h c x - torWeight R h (c - b') * torDensity h c x =
        (bumpD R (fun i => (torRep (c - b) i : ℝ) * h) -
         bumpD R (fun i => (torRep (c - b') i : ℝ) * h)) /
          torNorm d ν R h * torDensity h c x := by
      unfold torWeight
      rw [torKernel_eq_bumpD_rep hR0 hh0 h2R' (c - b), torKernel_eq_bumpD_rep hR0 hh0 h2R' (c - b')]
      ring
    simp_rw [hterm_eq]
    let rad : ℕ := ⌈R / h⌉₊ + 1
    let Bnear := Finset.univ.filter fun c : Block d ν => torDist c b ≤ rad ∨ torDist c b' ≤ rad
    have hfilt : ∑ c : Block d ν, (bumpD R (fun i => (torRep (c - b) i : ℝ) * h) -
          bumpD R (fun i => (torRep (c - b') i : ℝ) * h)) /
            torNorm d ν R h * torDensity h c x =
        ∑ c ∈ Bnear, (bumpD R (fun i => (torRep (c - b) i : ℝ) * h) -
          bumpD R (fun i => (torRep (c - b') i : ℝ) * h)) /
            torNorm d ν R h * torDensity h c x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ Bnear) fun c _ hc => ?_
      simp only [Bnear, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_le] at hc
      have hzero : ∀ b₀ : Block d ν, rad < torDist c b₀ →
          bumpD R (fun i => (torRep (c - b₀) i : ℝ) * h) = 0 := by
        intro b₀ hb0
        rw [← torKernel_eq_bumpD_rep hR0 hh0 h2R' (c - b₀)]
        have hfar : R / h ≤ (torDist (c - b₀) 0 : ℝ) := by
          have heq : torDist (c - b₀) 0 = torDist c b₀ := by
            have := torDist_add_right (c - b₀) 0 b₀; simpa using this.symm
          rw [heq]
          exact (Nat.le_ceil (R / h)).trans (by exact_mod_cast (by unfold rad at hb0; omega : ⌈R / h⌉₊ ≤ torDist c b₀))
        have hw0 := torWeight_support hR0 hh0 h2R' hfar
        unfold torWeight at hw0
        exact (div_eq_zero_iff.mp hw0).resolve_right (zero_lt_one.trans_le (torNorm_ge_one d ν R h)).ne'
      rw [hzero b hc.1, hzero b' hc.2, sub_self, zero_div, zero_mul]
    rw [hfilt]
    have hdiff_c : ∀ c ∈ Bnear,
        |bumpD R (fun i => (torRep (c - b) i : ℝ) * h) -
         bumpD R (fun i => (torRep (c - b') i : ℝ) * h)| ≤ (Kb / R) * ((d : ℝ) * (s : ℝ) * h) := by
      intro c hc
      refine (bumpD_lip hR0 hKb _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hnear_both : torDist c b ≤ rad + s ∧ torDist c b' ≤ rad + s := by
        rcases (Finset.mem_filter.mp hc).2 with hcb | hcb'
        · exact ⟨by omega, (torDist_triangle c b b').trans (by omega)⟩
        · exact ⟨(torDist_triangle c b' b).trans (by rw [torDist_symm b' b]; omega), by omega⟩
      have hrad_small : 4 * (rad + s) + 2 < ν := by
        have hceil : (⌈R / h⌉₊ : ℝ) * h < R + h := by
          have hlt := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ R / h by positivity)) hh0
          rwa [add_mul, div_mul_cancel₀ _ hh0.ne', one_mul] at hlt
        have h1 : (4 * ((rad + s : ℕ) : ℝ) + 2) * h < (ν : ℝ) * h := by
          have hrad_eq : (rad : ℝ) = (⌈R / h⌉₊ : ℝ) + 1 := by simp [rad]
          have hexp : (4 * ((rad + s : ℕ) : ℝ) + 2) * h =
              4 * ((⌈R / h⌉₊ : ℝ) * h) + (4 * (s : ℝ) + 6) * h := by
            rw [Nat.cast_add, hrad_eq]; ring
          rw [hexp]
          linarith
        have h2 : (4 * ((rad + s : ℕ) : ℝ) + 2) < (ν : ℝ) := lt_of_mul_lt_mul_right h1 hh0.le
        exact_mod_cast h2
      have hcoord (i : Fin d) : |(torRep (c - b) i : ℝ) * h - (torRep (c - b') i : ℝ) * h| ≤ (s : ℝ) * h := by
        rw [← sub_mul, abs_mul, abs_of_pos hh0]
        refine mul_le_mul_of_nonneg_right ?_ hh0.le
        have h1 : (torRep (c - b) i).natAbs ≤ rad + s := by
          rw [torRep_natAbs]
          exact (torDist_le_iff.mp hnear_both.1 i)
        have h2 : (torRep (c - b') i).natAbs ≤ rad + s := by
          rw [torRep_natAbs]
          exact (torDist_le_iff.mp hnear_both.2 i)
        have h3 : torCoord ((c - b) i - (c - b') i) ≤ s := by
          have heq : (c - b) i - (c - b') i = b' i - b i := by
            simp only [Pi.sub_apply]; ring
          rw [heq, ← neg_sub, torCoord_neg]
          exact (torDist_le_iff.mp hs i)
        have hcong : ((torRep (c - b) i - torRep (c - b') i : ℤ) : ZMod ν) = (c - b) i - (c - b') i := by
          have hrep_cast : ∀ u : Block d ν, ((torRep u i : ℤ) : ZMod ν) = u i := fun u => by
            unfold torRep; split_ifs <;> simp
          rw [Int.cast_sub, hrep_cast, hrep_cast]
        have habs_le : (torRep (c - b) i - torRep (c - b') i).natAbs ≤ s := by
          set z : ℤ := torRep (c - b) i - torRep (c - b') i
          have hz_bd : 2 * z.natAbs < ν := by omega
          have htc_eq : torCoord (z : ZMod ν) = z.natAbs := by
            rcases le_total 0 z with hz0 | hz0
            · have hze : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz0).symm
              have hlt : z.toNat < ν := by omega
              have hval : (z : ZMod ν).val = z.toNat := by
                conv_lhs => rw [hze, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
              unfold torCoord; rw [hval]; omega
            · have hneg : torCoord (z : ZMod ν) = torCoord ((-z : ℤ) : ZMod ν) := by
                rw [Int.cast_neg, torCoord_neg]
              rw [hneg]
              have hze : -z = ((-z).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
              have hlt : (-z).toNat < ν := by omega
              have hval : ((-z : ℤ) : ZMod ν).val = (-z).toNat := by
                conv_lhs => rw [hze, Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
              unfold torCoord; rw [hval]; omega
          rw [← htc_eq, hcong]; exact h3
        rw [← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast habs_le
      calc ∑ i : Fin d, |(torRep (c - b) i : ℝ) * h - (torRep (c - b') i : ℝ) * h|
          ≤ ∑ _i : Fin d, (s : ℝ) * h := Finset.sum_le_sum fun i _ => hcoord i
        _ = (d : ℝ) * (s : ℝ) * h := by simp [mul_assoc]
    have hBnear_card : (Bnear.card : ℝ) ≤ 2 * (5 * (R / h)) ^ d := by
      have hball (b₀ : Block d ν) : (Finset.univ.filter fun c : Block d ν => torDist c b₀ ≤ rad).card ≤
          (2 * rad + 1) ^ d := by
        let f : Site d → Block d ν := fun u => b₀ + torProj ν u
        have hsub : (Finset.univ.filter fun c : Block d ν => torDist c b₀ ≤ rad) ⊆
            (radiusSet d rad).image f := by
          intro c hc
          obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift b₀) c
          refine Finset.mem_image.mpr ⟨t - torLift b₀, ?_, ?_⟩
          · rw [mem_radius]; intro a
            have h1 := htdist a; rw [torProj_torLift] at h1
            have h2 := torDist_le_iff.mp (Finset.mem_filter.mp hc).2 a
            have hsym : torCoord (c a - b₀ a) = torCoord (b₀ a - c a) := by rw [← neg_sub, torCoord_neg]
            simp only [Pi.sub_apply]; rw [abs_le]; omega
          · funext a; have := congrFun htproj a
            simp only [f, torProj, Pi.add_apply, Pi.sub_apply] at this ⊢
            rw [← this]; simp [torLift]
        calc _ ≤ ((radiusSet d rad).image f).card := Finset.card_le_card hsub
          _ ≤ (radiusSet d rad).card := Finset.card_image_le
          _ = (2 * rad + 1) ^ d := by
              simp only [radiusSet, Pi.card_Icc, Int.card_Icc, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]; congr 1; omega
      have hsubU : Bnear ⊆ (Finset.univ.filter fun c => torDist c b ≤ rad) ∪
          (Finset.univ.filter fun c => torDist c b' ≤ rad) := by
        intro c hc
        rcases (Finset.mem_filter.mp hc).2 with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hrad_le : (2 * (rad : ℝ) + 1) ≤ 5 * (R / h) := by
        have hceil : (⌈R / h⌉₊ : ℝ) < R / h + 1 := Nat.ceil_lt_add_one (by positivity)
        have h2' : 2 ≤ R / h := (le_div_iff₀ hh0).mpr hR
        have hrad_eq : (rad : ℝ) = (⌈R / h⌉₊ : ℝ) + 1 := by simp [rad]
        linarith
      have hnat : Bnear.card ≤ 2 * (2 * rad + 1) ^ d := by
        calc Bnear.card ≤ _ := Finset.card_le_card hsubU
          _ ≤ _ := Finset.card_union_le _ _
          _ ≤ (2 * rad + 1) ^ d + (2 * rad + 1) ^ d := Nat.add_le_add (hball b) (hball b')
          _ = 2 * (2 * rad + 1) ^ d := by ring
      calc (Bnear.card : ℝ) ≤ 2 * (2 * (rad : ℝ) + 1) ^ d := by exact_mod_cast hnat
        _ ≤ 2 * (5 * (R / h)) ^ d :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad_le d) zero_le_two
    have hnorm_pos : 0 < torNorm d ν R h := zero_lt_one.trans_le (torNorm_ge_one d ν R h)
    have hinv_norm : (torNorm d ν R h)⁻¹ ≤ (4 * h / R) ^ d := by
      rw [show (4 * h / R) ^ d = ((R / (4 * h)) ^ d)⁻¹ by rw [← inv_pow, inv_div]]
      exact inv_anti₀ (by positivity) (torNorm_lower hR hh0 h2R')
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c ∈ Bnear, |(bumpD R (fun i => (torRep (c - b) i : ℝ) * h) -
            bumpD R (fun i => (torRep (c - b') i : ℝ) * h)) /
              torNorm d ν R h * torDensity h c x|
        ≤ ∑ _c ∈ Bnear, (Kb / R) * ((d : ℝ) * (s : ℝ) * h) * (4 * h / R) ^ d * ((d : ℝ) + 3) ^ d := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [abs_mul, abs_div, abs_of_pos hnorm_pos, abs_of_nonneg (hcap c).1, div_eq_mul_inv]
          refine mul_le_mul (mul_le_mul (hdiff_c c hc) hinv_norm (inv_nonneg.mpr hnorm_pos.le) (by positivity))
            (hcap c).2 (hcap c).1 (by positivity)
      _ = (Bnear.card : ℝ) * ((Kb / R) * ((d : ℝ) * (s : ℝ) * h) * (4 * h / R) ^ d * ((d : ℝ) + 3) ^ d) := by simp
      _ ≤ (2 * (5 * (R / h)) ^ d) * ((Kb / R) * ((d : ℝ) * (s : ℝ) * h) * (4 * h / R) ^ d * ((d : ℝ) + 3) ^ d) :=
          mul_le_mul_of_nonneg_right hBnear_card (by positivity)
      _ = 2 * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * ((s : ℝ) * h / R) := by
          have hpow : (5 * (R / h)) ^ d * (4 * h / R) ^ d * ((d : ℝ) + 3) ^ d = (20 * ((d : ℝ) + 3)) ^ d := by
            rw [← mul_pow, ← mul_pow]; congr 1; field_simp [hh0.ne', hR0.ne']; ring
          linear_combination ((2 * (d : ℝ) * Kb * ((s : ℝ) * h / R)) * hpow)
      _ ≤ 2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * ((s : ℝ) * h / R) := by
          have hrc1 : (1 : ℝ) ≤ ((radiusSet d 1).card : ℝ) := by
            have : (0 : Site d) ∈ radiusSet d 1 := mem_radius.mpr fun _ => by simp
            exact_mod_cast Finset.one_le_card.mpr ⟨0, this⟩
          have hrest : 0 ≤ 2 * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * ((s : ℝ) * h / R) := by positivity
          nlinarith
  have htri := abs_sub_le (torSmooth R h b x) (torAvg R h (fun c => torDensity h c x) b)
    (torSmooth R h b' x)
  have htri2 := abs_sub_le (torAvg R h (fun c => torDensity h c x) b)
    (torAvg R h (fun c => torDensity h c x) b') (torSmooth R h b' x)
  rw [abs_sub_comm (torAvg R h (fun c => torDensity h c x) b') (torSmooth R h b' x)] at htri2
  have hpos_C : 0 ≤ ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R) := by positivity
  linarith [show 2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d *
    ((2 + (s : ℝ)) * h / R) =
    4 * (((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * (h / R)) +
    2 * ((radiusSet d 1).card : ℝ) * (d : ℝ) * Kb * (20 * ((d : ℝ) + 3)) ^ d * ((s : ℝ) * h / R) by ring]

end QuantumVDW.TwoPhase
