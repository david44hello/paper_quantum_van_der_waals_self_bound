module

public import QuantumVDW.TorusCharge

/-!
# Local two-phase payment, wall price, false-label tail, and partition entropy
## version 0.10 — 20261226. Proves Lemmas 3.3, 3.7, 3.8, and 3.11 on `Block d ν`.
-/

@[expose] public section
open Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Measurement Glue Corridor Kac GridCut Packing Walls

variable {d ν : ℕ}

/-! ## Local two-phase payment `torPay` and Lemma 3.3 -/

/-- Local two-phase payment `w_b` on the discrete torus `Block d ν`. -/
def torPay (g : Gas d) (β γ h l r cW : ℝ) [NeZero ν] (u : Block d ν → ℝ) (b : Block d ν) : ℝ :=
  cW * min ((u b - l) ^ 2) ((u b - r) ^ 2) +
    (1 / 4) * ∑ k : Block d ν, (h ^ d * torLowKac g β γ h k) * (u b - u (b + k)) ^ 2

lemma torPay_nonneg (g : Gas d) {β γ h l r cW : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    (hcW : 0 ≤ cW) [NeZero ν] (u : Block d ν → ℝ) (b : Block d ν) :
    0 ≤ torPay g β γ h l r cW u b :=
  add_nonneg (mul_nonneg hcW (le_min (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (by positivity) (torLowKac_nonneg g hβ hγ hh k)) (sq_nonneg _)))

/-- Common-neighbor bound on `Block d ν`: if `w - x` lies in `radiusSet d (D0 δ)` with
`2 * D0 δ < ν`, then `linkFactor g β γ h (w - x) ≤ torLowKac g β γ h (torProj ν w - torProj ν x)`. -/
lemma linkFactor_le_torLowKac (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    [NeZero ν] {s : Site d} (hs : ∀ i, |s i| < (ν : ℤ)) :
    linkFactor g β γ h s ≤ torLowKac g β γ h (torProj ν s) := by
  -- s = torLift (torProj ν s) + ν * m for some m ∈ radiusSet d 1!
  have hex : ∀ i : Fin d, ∃ m : ℤ, |m| ≤ 1 ∧ s i = ((torProj ν s i).val : ℤ) + (ν : ℤ) * m := by
    intro i
    have hlt := (torProj ν s i).val_lt
    have hdiv : ((ν : ℤ) ∣ s i - ((torProj ν s i).val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp [torProj]
    obtain ⟨m, hm⟩ := hdiv
    have hsi := abs_le.mp (hs i).le
    have hbd : |m| ≤ 1 := by
      rw [abs_le]
      have h1 : (-(2 : ℤ)) * (ν : ℤ) < (ν : ℤ) * m := by linarith
      have h2 : (ν : ℤ) * m < (2 : ℤ) * (ν : ℤ) := by linarith
      have hνpos : (0 : ℤ) < (ν : ℤ) := by exact_mod_cast NeZero.pos ν
      constructor <;> nlinarith
    exact ⟨m, hbd, by linarith⟩
  choose m hm1 hm2 using hex
  have hmem : m ∈ radiusSet d 1 := mem_radius.mpr hm1
  have heq : torLift (torProj ν s) + (fun i => (ν : ℤ) * m i) = s := funext fun i => by
    simp only [Pi.add_apply, torLift]; exact (hm2 i).symm
  unfold torLowKac
  have hle := Finset.single_le_sum
    (f := fun k => linkFactor g β γ h (torLift (torProj ν s) + fun a => (ν : ℤ) * k a))
    (fun _ _ => (factors g hβ hγ hh _).1) hmem
  rwa [heq] at hle

/-- Common-neighbor squared-difference bound on `Block d ν`:
`b_cn * (u b - u b')^2 ≤ 8 * (torPay u b + torPay u b')` whenever `torDist b b' ≤ J`. -/
lemma tor_common_neighbor_sq (g : Gas d) {β γ h δ l r cW b_cn : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h) (hcW : 0 ≤ cW)
    [NeZero ν] {J : ℕ} (hDν : 2 * D0 δ + 2 < ν)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ),
        0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ Walls.cube x (D0 δ) ∧ K ⊆ Walls.cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g β γ h (w - x'))
    (u : Block d ν → ℝ) {b b' : Block d ν} (hbb' : torDist b b' ≤ J) :
    b_cn * (u b - u b') ^ 2 ≤ 8 * (torPay g β γ h l r cW u b + torPay g β γ h l r cW u b') := by
  obtain ⟨x', hx'_proj, hx'_dist⟩ := exists_lift_dist (torLift b) b'
  have hnear : Near J (torLift b) x' := by
    intro i
    have h1 := hx'_dist i; rw [torProj_torLift] at h1
    have h2 := torDist_le_iff.mp hbb' i
    have hsym : torCoord (b' i - b i) = torCoord (b i - b' i) := by rw [← neg_sub, torCoord_neg]
    rw [abs_le]; omega
  obtain ⟨K, lam, hlam0, hbcn, hKx, hKx', hKlam⟩ := hpatch (torLift b) x' hnear
  -- torProj ν is injective on K since K ⊆ Walls.cube (torLift b) (D0 δ) and 2*D0 δ < ν
  have hinj : Set.InjOn (torProj ν) (K : Set (Site d)) := by
    intro w₁ hw1 w₂ hw2 heq
    have h1 := (Walls.mem_cube.mp (hKx hw1))
    have h2 := (Walls.mem_cube.mp (hKx hw2))
    funext i
    have hdiv : ((ν : ℤ) ∣ w₁ i - w₂ i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hi := congrFun heq i
      simp only [torProj] at hi; simp [hi]
    have hbd : |w₁ i - w₂ i| ≤ 2 * (D0 δ : ℤ) := by
      have a1 := abs_le.mp (h1 i); have a2 := abs_le.mp (h2 i)
      rw [abs_le]; constructor <;> omega
    rcases hdiv with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_contra hne0
      have h1' := abs_le.mp hbd
      rcases lt_or_gt_of_ne hne0 with hlt | hgt <;> nlinarith
    rw [hq0, mul_zero] at hq; omega
  have hsum_side : ∀ (y : Site d) (c : Block d ν), torProj ν y = c →
      K ⊆ Walls.cube y (D0 δ) →
      (∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - y)) →
      ∑ w ∈ K, lam * (u c - u (torProj ν w)) ^ 2 ≤ 4 * torPay g β γ h l r cW u c := by
    intro y c hyc hKy hKly
    have hle_sum : ∑ w ∈ K, lam * (u c - u (torProj ν w)) ^ 2 ≤
        ∑ w ∈ K, (h ^ d * torLowKac g β γ h (torProj ν w - c)) * (u c - u (torProj ν w)) ^ 2 := by
      refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      refine (hKly w hw).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hwy : ∀ i, |(w - y) i| < (ν : ℤ) := fun i => by
        have := Walls.mem_cube.mp (hKy hw) i
        simp only [Pi.sub_apply]
        have := abs_le.mp this; rw [abs_lt]; constructor <;> omega
      have hlk := linkFactor_le_torLowKac g hβ hγ hh hwy
      have hpr : torProj ν (w - y) = torProj ν w - c := by
        funext i; simp only [torProj, Pi.sub_apply, ← hyc, Int.cast_sub]
      rwa [hpr] at hlk
    have himg : ∑ w ∈ K, (h ^ d * torLowKac g β γ h (torProj ν w - c)) * (u c - u (torProj ν w)) ^ 2 =
        ∑ k ∈ K.image (fun w => torProj ν w - c), (h ^ d * torLowKac g β γ h k) * (u c - u (c + k)) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun w _ => by rw [add_sub_cancel]
      · intro w₁ hw1 w₂ hw2 heq
        exact hinj hw1 hw2 (sub_left_inj.mp heq)
    have hsub_u : ∑ k ∈ K.image (fun w => torProj ν w - c),
          (h ^ d * torLowKac g β γ h k) * (u c - u (c + k)) ^ 2 ≤
        ∑ k : Block d ν, (h ^ d * torLowKac g β γ h k) * (u c - u (c + k)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ =>
        mul_nonneg (mul_nonneg (by positivity) (torLowKac_nonneg g hβ hγ hh k)) (sq_nonneg _)
    have hcW_nn : 0 ≤ cW * min ((u c - l) ^ 2) ((u c - r) ^ 2) :=
      mul_nonneg hcW (le_min (sq_nonneg _) (sq_nonneg _))
    have hle_tot := hle_sum.trans (himg.le.trans hsub_u)
    unfold torPay
    linarith
  have h1 := hsum_side (torLift b) b (torProj_torLift b) hKx (fun w hw => (hKlam w hw).1)
  have h2 := hsum_side x' b' hx'_proj hKx' (fun w hw => (hKlam w hw).2)
  calc b_cn * (u b - u b') ^ 2
      ≤ (lam * (K.card : ℝ)) * (u b - u b') ^ 2 := mul_le_mul_of_nonneg_right hbcn (sq_nonneg _)
    _ = ∑ _w ∈ K, lam * (u b - u b') ^ 2 := by simp; ring
    _ ≤ ∑ w ∈ K, (2 * (lam * (u b - u (torProj ν w)) ^ 2) +
          2 * (lam * (u b' - u (torProj ν w)) ^ 2)) := by
        refine Finset.sum_le_sum fun w _ => ?_
        have hsq : (u b - u b') ^ 2 ≤ 2 * (u b - u (torProj ν w)) ^ 2 + 2 * (u b' - u (torProj ν w)) ^ 2 := by
          nlinarith [sq_nonneg ((u b - u (torProj ν w)) + (u b' - u (torProj ν w)))]
        calc lam * (u b - u b') ^ 2
            ≤ lam * (2 * (u b - u (torProj ν w)) ^ 2 + 2 * (u b' - u (torProj ν w)) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq hlam0
          _ = 2 * (lam * (u b - u (torProj ν w)) ^ 2) + 2 * (lam * (u b' - u (torProj ν w)) ^ 2) := by ring
    _ = 2 * (∑ w ∈ K, lam * (u b - u (torProj ν w)) ^ 2) +
        2 * (∑ w ∈ K, lam * (u b' - u (torProj ν w)) ^ 2) := by
        rw [Finset.sum_add_distrib]; congr 1 <;> rw [← Finset.mul_sum]
    _ ≤ 8 * (torPay g β γ h l r cW u b + torPay g β γ h l r cW u b') := by linarith

/-- Variance between `u b` and its smooth weighted average `torAvg R_sm h u b`
is bounded by `(8 / b_cn) * (torPay u b + torAvg R_sm h (torPay u) b)`. -/
lemma tor_avg_sq_le (g : Gas d) {β γ h δ R_sm l r cW b_cn : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h) (hR : 0 < R_sm) (hcW : 0 ≤ cW) (hbcn : 0 < b_cn)
    [NeZero ν] {J : ℕ} (h2R : 2 * R_sm < (ν : ℝ) * h) (hRJ : R_sm / h ≤ (J : ℝ))
    (hDν : 2 * D0 δ + 2 < ν)
    (hpatch : ∀ x x' : Site d, Near J x x' →
      ∃ (K : Finset (Site d)) (lam : ℝ),
        0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
        K ⊆ Walls.cube x (D0 δ) ∧ K ⊆ Walls.cube x' (D0 δ) ∧
        ∀ w ∈ K, lam ≤ h ^ d * linkFactor g β γ h (w - x) ∧
          lam ≤ h ^ d * linkFactor g β γ h (w - x'))
    (u : Block d ν → ℝ) (b : Block d ν) :
    (u b - torAvg R_sm h u b) ^ 2 ≤
      (8 / b_cn) * (torPay g β γ h l r cW u b +
        torAvg R_sm h (torPay g β γ h l r cW u) b) := by
  -- Jensen on ∑ c, torWeight (c - b) = 1: (u b - ∑ c, w_c u c)^2 ≤ ∑ c, w_c (u b - u c)^2
  have hw_sum : ∑ c : Block d ν, torWeight (d := d) (ν := ν) R_sm h (c - b) = 1 := by
    have := torWeight_sum (d := d) (ν := ν) R_sm h
    rw [← this]
    exact Finset.sum_equiv (Equiv.subRight b) (fun _ => by simp) (fun _ _ => rfl)
  have hjensen : (u b - torAvg R_sm h u b) ^ 2 ≤
      ∑ c : Block d ν, torWeight R_sm h (c - b) * (u b - u c) ^ 2 := by
    have hdiff : u b - torAvg R_sm h u b = ∑ c : Block d ν, torWeight R_sm h (c - b) * (u b - u c) := by
      unfold torAvg
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    rw [hdiff]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Block d ν))
      (fun c => Real.sqrt (torWeight R_sm h (c - b)))
      (fun c => Real.sqrt (torWeight R_sm h (c - b)) * (u b - u c))
    have hlhs : ∑ c : Block d ν, Real.sqrt (torWeight R_sm h (c - b)) *
        (Real.sqrt (torWeight R_sm h (c - b)) * (u b - u c)) =
        ∑ c : Block d ν, torWeight R_sm h (c - b) * (u b - u c) :=
      Finset.sum_congr rfl fun c _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (torWeight_nonneg R_sm h _)]
    have hr1 : ∑ c : Block d ν, Real.sqrt (torWeight R_sm h (c - b)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (torWeight_nonneg R_sm h _)]; exact hw_sum
    have hr2 : ∑ c : Block d ν, (Real.sqrt (torWeight R_sm h (c - b)) * (u b - u c)) ^ 2 =
        ∑ c : Block d ν, torWeight R_sm h (c - b) * (u b - u c) ^ 2 :=
      Finset.sum_congr rfl fun c _ => by
        rw [mul_pow, Real.sq_sqrt (torWeight_nonneg R_sm h _)]
    rw [hlhs, hr1, hr2, one_mul] at hcs
    exact hcs
  refine hjensen.trans ?_
  have hterm : ∀ c : Block d ν,
      torWeight R_sm h (c - b) * (u b - u c) ^ 2 ≤
      torWeight R_sm h (c - b) * ((8 / b_cn) * (torPay g β γ h l r cW u b + torPay g β γ h l r cW u c)) := by
    intro c
    by_cases hdist : torDist b c ≤ J
    · refine mul_le_mul_of_nonneg_left ?_ (torWeight_nonneg R_sm h _)
      rw [div_mul_eq_mul_div, le_div_iff₀' hbcn]
      exact tor_common_neighbor_sq g hβ hγ hh hcW hDν hpatch u hdist
    · push Not at hdist
      have hfar : R_sm / h ≤ (torDist (c - b) 0 : ℝ) := by
        have heq : torDist (c - b) 0 = torDist b c := by
          rw [torDist_symm b c]; have := torDist_add_right (c - b) 0 b; simpa using this.symm
        rw [heq]
        exact hRJ.trans (by exact_mod_cast hdist.le)
      rw [torWeight_support hR hh h2R hfar, zero_mul, zero_mul]
  calc ∑ c : Block d ν, torWeight R_sm h (c - b) * (u b - u c) ^ 2
      ≤ ∑ c : Block d ν, torWeight R_sm h (c - b) *
          ((8 / b_cn) * (torPay g β γ h l r cW u b + torPay g β γ h l r cW u c)) :=
        Finset.sum_le_sum fun c _ => hterm c
    _ = (8 / b_cn) * (torPay g β γ h l r cW u b + torAvg R_sm h (torPay g β γ h l r cW u) b) := by
        unfold torAvg
        simp only [mul_add, ← mul_assoc, Finset.sum_add_distrib]
        have h1 : ∑ c : Block d ν, torWeight R_sm h (c - b) * (8 / b_cn) * torPay g β γ h l r cW u b =
            (8 / b_cn) * torPay g β γ h l r cW u b := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, hw_sum, one_mul]
        have h2 : ∑ c : Block d ν, torWeight R_sm h (c - b) * (8 / b_cn) * torPay g β γ h l r cW u c =
            (8 / b_cn) * ∑ c : Block d ν, torWeight R_sm h (c - b) * torPay g β γ h l r cW u c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [h1, h2]

/-- **Lemma 3.3(a)**: if `|m_b - ρ_i| ≤ 2 ζ` (for `ρ_i ∈ {l, r}`) and `|m_b - torAvg u b| ≤ ζ`,
then `(u b - ρ_i)^2 ≤ C₂ * (torPay u b + torAvg (torPay u) b)`. -/
lemma bad_near_phase {l r ζ cW b_cn Cap ub mb ab pb pab ρ : ℝ}
    (hlr : l < r) (hζ : ζ = (r - l) / 16) (hcW : 0 < cW) (hbcn : 0 < b_cn)
    (hCap : 0 ≤ Cap) (hρ : ρ = l ∨ ρ = r) (hub_bd : |ub - ρ| ≤ Cap)
    (hpb : 0 ≤ pb) (hpab : 0 ≤ pab)
    (hpay_min : cW * min ((ub - l) ^ 2) ((ub - r) ^ 2) ≤ pb)
    (hvar : (ub - ab) ^ 2 ≤ (8 / b_cn) * (pb + pab))
    (hm_close : |mb - ab| ≤ ζ) (hm_near : |mb - ρ| ≤ 2 * ζ) :
    (ub - ρ) ^ 2 ≤ max (1 / cW) (8 * Cap ^ 2 / (b_cn * ζ ^ 2)) * (pb + pab) := by
  have hζ0 : 0 < ζ := by linarith
  by_cases hclose : |ub - ρ| ≤ (r - l) / 2
  · have hmin : (ub - ρ) ^ 2 = min ((ub - l) ^ 2) ((ub - r) ^ 2) := by
      rcases hρ with rfl | rfl
      · refine (min_eq_left ?_).symm
        rw [← sq_abs (ub - ρ), ← sq_abs (ub - r)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have hc := abs_le.mp hclose
        rw [abs_of_nonpos (by linarith : ub - r ≤ 0)]; linarith
      · refine (min_eq_right ?_).symm
        rw [← sq_abs (ub - ρ), ← sq_abs (ub - l)]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have hc := abs_le.mp hclose
        rw [abs_of_nonneg (by linarith : 0 ≤ ub - l)]; linarith
    calc (ub - ρ) ^ 2 = (1 / cW) * (cW * min ((ub - l) ^ 2) ((ub - r) ^ 2)) := by
          rw [← hmin]; field_simp [hcW.ne']
      _ ≤ (1 / cW) * (pb + pab) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ max (1 / cW) (8 * Cap ^ 2 / (b_cn * ζ ^ 2)) * (pb + pab) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · push Not at hclose
    have hab_near : |ab - ρ| ≤ 3 * ζ := by
      have := abs_sub_le ab mb ρ; rw [abs_sub_comm ab mb] at this; linarith
    have hub_far : ζ ≤ |ub - ab| := by
      have := abs_sub_le ub ab ρ; linarith
    have hsq_ge : ζ ^ 2 ≤ (ub - ab) ^ 2 := by
      rw [← sq_abs (ub - ab)]; exact pow_le_pow_left₀ hζ0.le hub_far 2
    have h1 : (ub - ρ) ^ 2 ≤ Cap ^ 2 := by
      rw [← sq_abs (ub - ρ)]; exact pow_le_pow_left₀ (abs_nonneg _) hub_bd 2
    have h2 : 1 ≤ (8 / (b_cn * ζ ^ 2)) * (pb + pab) := by
      have hdiv := div_le_div_of_nonneg_right (hsq_ge.trans hvar) (sq_nonneg ζ)
      rw [div_self (pow_ne_zero 2 hζ0.ne')] at hdiv
      refine hdiv.trans (le_of_eq ?_)
      field_simp [hbcn.ne', hζ0.ne']
    calc (ub - ρ) ^ 2 ≤ Cap ^ 2 * 1 := by linarith
      _ ≤ Cap ^ 2 * ((8 / (b_cn * ζ ^ 2)) * (pb + pab)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg Cap)
      _ = (8 * Cap ^ 2 / (b_cn * ζ ^ 2)) * (pb + pab) := by ring
      _ ≤ max (1 / cW) (8 * Cap ^ 2 / (b_cn * ζ ^ 2)) * (pb + pab) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-- **Lemma 3.3(b) pointwise**: if `|m_b - l| ≥ 7ζ/8` and `|m_b - r| ≥ 7ζ/8`, and `|m_b - ab| ≤ ζ/8`,
then `pb + pab ≥ min (cW * (ζ/4)^2) (b_cn * (ζ/2)^2 / 8)`. -/
lemma bad_mid_point {l r ζ cW b_cn ub mb ab pb pab : ℝ}
    (hζ : 0 < ζ) (hcW : 0 < cW) (hbcn : 0 < b_cn) (hpb : 0 ≤ pb) (hpab : 0 ≤ pab)
    (hpay_min : cW * min ((ub - l) ^ 2) ((ub - r) ^ 2) ≤ pb)
    (hvar : (ub - ab) ^ 2 ≤ (8 / b_cn) * (pb + pab))
    (hm_close : |mb - ab| ≤ ζ / 8)
    (hm_l : 7 * ζ / 8 ≤ |mb - l|) (hm_r : 7 * ζ / 8 ≤ |mb - r|) :
    min (cW * (ζ / 4) ^ 2) (b_cn * (ζ / 2) ^ 2 / 8) ≤ pb + pab := by
  have hab_l : 3 * ζ / 4 ≤ |ab - l| := by
    have := abs_sub_le mb ab l; linarith
  have hab_r : 3 * ζ / 4 ≤ |ab - r| := by
    have := abs_sub_le mb ab r; linarith
  by_cases hdev : ζ / 2 ≤ |ub - ab|
  · have hsq : (ζ / 2) ^ 2 ≤ (ub - ab) ^ 2 := by
      rw [← sq_abs (ub - ab)]; exact pow_le_pow_left₀ (by positivity) hdev 2
    have h1 : b_cn * (ζ / 2) ^ 2 / 8 ≤ pb + pab := by
      have h2 := hsq.trans hvar
      have h3 : b_cn * (ζ / 2) ^ 2 ≤ 8 * (pb + pab) := by
        have hmul := mul_le_mul_of_nonneg_left h2 hbcn.le
        have heq : b_cn * (8 / b_cn * (pb + pab)) = 8 * (pb + pab) := by field_simp [hbcn.ne']
        linarith
      linarith
    exact (min_le_right _ _).trans h1
  · push Not at hdev
    have hul : ζ / 4 ≤ |ub - l| := by
      have h1 := abs_sub_le ab ub l; rw [abs_sub_comm ab ub] at h1; linarith
    have hur : ζ / 4 ≤ |ub - r| := by
      have h1 := abs_sub_le ab ub r; rw [abs_sub_comm ab ub] at h1; linarith
    have hmin : (ζ / 4) ^ 2 ≤ min ((ub - l) ^ 2) ((ub - r) ^ 2) :=
      le_min (by rw [← sq_abs (ub - l)]; exact pow_le_pow_left₀ (by positivity) hul 2)
             (by rw [← sq_abs (ub - r)]; exact pow_le_pow_left₀ (by positivity) hur 2)
    have h1 : cW * (ζ / 4) ^ 2 ≤ pb := (mul_le_mul_of_nonneg_left hmin hcW.le).trans hpay_min
    exact (min_le_left _ _).trans (by linarith)

/-- Sum of `torAvg R_sm h f` over any subset `S` is bounded by the sum of `f` over the `J`-expansion of `S`! -/
lemma sum_torAvg_le [NeZero ν] {R_sm h : ℝ} (hR : 0 < R_sm) (hh : 0 < h)
    (h2R : 2 * R_sm < (ν : ℝ) * h) {J : ℕ} (hRJ : R_sm / h ≤ (J : ℝ))
    {f : Block d ν → ℝ} (hf : ∀ b, 0 ≤ f b) (S : Finset (Block d ν)) :
    ∑ b ∈ S, torAvg R_sm h f b ≤
      ∑ z ∈ Finset.univ.filter (fun z : Block d ν => ∃ b ∈ S, torDist z b ≤ J), f z := by
  unfold torAvg
  rw [Finset.sum_comm]
  have hfilt : ∑ z : Block d ν, ∑ b ∈ S, torWeight R_sm h (z - b) * f z =
      ∑ z ∈ Finset.univ.filter (fun z : Block d ν => ∃ b ∈ S, torDist z b ≤ J),
        (∑ b ∈ S, torWeight R_sm h (z - b)) * f z := by
    simp_rw [← Finset.sum_mul]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, not_le] at hz
    have h0 : ∑ b ∈ S, torWeight R_sm h (z - b) = 0 := Finset.sum_eq_zero fun b hb => by
      have hfar : R_sm / h ≤ (torDist (z - b) 0 : ℝ) := by
        have heq : torDist (z - b) 0 = torDist z b := by
          have := torDist_add_right (z - b) 0 b; simpa using this.symm
        rw [heq]; exact hRJ.trans (by exact_mod_cast (hz b hb).le)
      exact torWeight_support hR hh h2R hfar
    rw [h0, zero_mul]
  rw [hfilt]
  refine Finset.sum_le_sum fun z _ => mul_le_of_le_one_left (hf z) ?_
  calc ∑ b ∈ S, torWeight R_sm h (z - b)
      ≤ ∑ b : Block d ν, torWeight R_sm h (z - b) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => torWeight_nonneg _ _ _
    _ = ∑ k : Block d ν, torWeight R_sm h k :=
        Finset.sum_equiv (Equiv.subLeft z) (fun _ => by simp) (fun _ _ => rfl)
    _ = 1 := torWeight_sum R_sm h

open Classical in
/-- **Lemma 3.8 (Price of a visible wall)** on `Block d ν`:
every block `b ∈ Γ` with no false label within `R` has a label-2 block `b_*` within `R`
(whose `D0`-ball lies deep in `Γ` with `wallDepth > R - D0` and pays `≥ c₁`). -/
theorem tor_wall_price [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3)
    {l r ζ c_mid : ℝ} (hlr : l < r) (hζ : ζ = (r - l) / 16) (hcmid : 0 < c_mid)
    {M D0_n J s_lip N : ℕ} (hD0 : 1 ≤ D0_n) (hsJ : s_lip + J ≤ D0_n) (hM : 1 ≤ M)
    (hν_big : 2 * ((M + 2) * D0_n + D0_n) + 4 < ν)
    {m pay : Block d ν → ℝ} (hpay_nn : ∀ b, 0 ≤ pay b)
    (hm_step : ∀ b c, TorNb b c → |m b - m c| ≤ ζ / 8)
    (hm_lip : ∀ b c, torDist b c ≤ s_lip → |m b - m c| ≤ ζ / 8)
    (hcharge : ∀ b, (∀ c, torDist c b ≤ s_lip →
        7 * ζ / 8 ≤ |m c - l| ∧ 7 * ζ / 8 ≤ |m c - r|) →
      c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d ≤
        ∑ z ∈ Finset.univ.filter (fun z : Block d ν => torDist z b ≤ D0_n), pay z) :
    let R := (M + 2) * D0_n
    let Γ := torVisWall lbl R N
    let fΓ := (Finset.univ.filter fun b : Block d ν =>
        (∃ c ∈ Γ, torDist b c ≤ R) ∧ IsFalseLabel ζ l r (m b) (lbl b)).card
    c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d / ((2 * (R + D0_n) + 1 : ℕ) : ℝ) ^ d * (Γ.card : ℝ) -
      c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d * ((2 * R + 1 : ℕ) : ℝ) ^ d /
        ((2 * (R + D0_n) + 1 : ℕ) : ℝ) ^ d * (fΓ : ℝ) ≤
      ∑ z ∈ Γ.filter (fun z => (M + 1) * D0_n < wallDepth Γ z), pay z := by
  classical
  intro R Γ fΓ
  have hζ0 : 0 < ζ := by linarith
  -- Good wall blocks: b ∈ Γ with no false label within R of b
  let Good := Γ.filter fun b => ∀ c : Block d ν, torDist c b ≤ R → ¬ IsFalseLabel ζ l r (m c) (lbl c)
  have hball_card (r0 : ℕ) (c0 : Block d ν) :
      (Finset.univ.filter fun b : Block d ν => torDist b c0 ≤ r0).card ≤ (2 * r0 + 1) ^ d := by
    let f : Site d → Block d ν := fun s => c0 + torProj ν s
    have hsub : (Finset.univ.filter fun b : Block d ν => torDist b c0 ≤ r0) ⊆
        (radiusSet d r0).image f := by
      intro b hb
      obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift c0) b
      refine Finset.mem_image.mpr ⟨t - torLift c0, ?_, ?_⟩
      · rw [mem_radius]; intro a
        have h1 := htdist a; rw [torProj_torLift] at h1
        have h2 := torDist_le_iff.mp (Finset.mem_filter.mp hb).2 a
        have hsym : torCoord (b a - c0 a) = torCoord (c0 a - b a) := by rw [← neg_sub, torCoord_neg]
        simp only [Pi.sub_apply]; rw [abs_le]; omega
      · funext a; have := congrFun htproj a
        simp only [f, torProj, Pi.add_apply, Pi.sub_apply] at this ⊢
        rw [← this]; simp [torLift]
    calc _ ≤ ((radiusSet d r0).image f).card := Finset.card_le_card hsub
      _ ≤ (radiusSet d r0).card := Finset.card_image_le
      _ = (2 * r0 + 1) ^ d := by
          simp only [radiusSet, Pi.card_Icc, Int.card_Icc, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]; congr 1; omega
  -- Every b ∈ Good has a label-2 block b_* within R!
  have hex_two : ∀ b ∈ Good, ∃ bstar : Block d ν, torDist bstar b ≤ R ∧ lbl bstar = 2 := by
    intro b hb
    obtain ⟨hbΓ, hnofalse⟩ := Finset.mem_filter.mp hb
    have hst0 : siteType lbl R (torLift b) = 0 :=
      ((mem_torVisWall_iff lbl R N (torLift b)).mp (by rwa [torProj_torLift])).1
    by_contra! hno2
    -- All blocks in ball(b, R) have lbl ∈ {0, 1}. Since siteType b = 0, both 0 and 1 appear!
    have hex0 : ∃ b₁, torDist b₁ b ≤ R ∧ lbl b₁ = 0 := by
      by_contra! hall
      have hall1 : ∀ c, torDist c (torProj ν (torLift b)) ≤ R → lbl c = 1 := fun c hc => by
        rw [torProj_torLift] at hc
        have h0 := hall c hc; have h2 := hno2 c hc
        generalize hv : lbl c = v at h0 h2 ⊢
        fin_cases v <;> simp_all
      unfold siteType at hst0
      by_cases h0' : ∀ c, torDist c (torProj ν (torLift b)) ≤ R → lbl c = 0
      · rw [ite_eq_left h0'] at hst0; omega
      · rw [ite_eq_right h0', ite_eq_left hall1] at hst0; omega
    have hex1 : ∃ b₂, torDist b₂ b ≤ R ∧ lbl b₂ = 1 := by
      by_contra! hall
      have hall0 : ∀ c, torDist c (torProj ν (torLift b)) ≤ R → lbl c = 0 := fun c hc => by
        rw [torProj_torLift] at hc
        have h1 := hall c hc; have h2 := hno2 c hc
        generalize hv : lbl c = v at h1 h2 ⊢
        fin_cases v <;> simp_all
      unfold siteType at hst0
      rw [ite_eq_left hall0] at hst0; omega
    obtain ⟨b₁, hb1_d, hb1_l⟩ := hex0
    obtain ⟨b₂, hb2_d, hb2_l⟩ := hex1
    -- Walk inside ball(b, R) from b₁ to b₂ via lifted box coordinates!
    obtain ⟨t₁, ht1_p, ht1_d⟩ := exists_lift_dist (torLift b) b₁
    obtain ⟨t₂, ht2_p, ht2_d⟩ := exists_lift_dist (torLift b) b₂
    have hwalk : ∀ (k : ℕ) (x : Site d),
        (∀ i, (x i - torLift b i).natAbs ≤ R) →
        (∑ i : Fin d, (x i - t₂ i).natAbs) ≤ k →
        lbl (torProj ν x) = 0 →
        ∃ c : Block d ν, torDist c b ≤ R ∧ 2 * ζ < |m c - l| ∧ 2 * ζ < |m c - r| := by
      intro k
      induction k with
      | zero =>
        intro x _ h0 hlx
        have hx2 : x = t₂ := funext fun i => by
          have : (x i - t₂ i).natAbs ≤ 0 := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h0
          omega
        rw [hx2, ht2_p, hb2_l] at hlx; exact absurd hlx (by decide)
      | succ k ih =>
        intro x hxR hk hlx
        by_cases hxt : x = t₂
        · rw [hxt, ht2_p, hb2_l] at hlx; exact absurd hlx (by decide)
        -- Step one coordinate of x closer to t₂ (staying inside ball(b, R)!)
        obtain ⟨i₀, hi0⟩ : ∃ i : Fin d, x i ≠ t₂ i := by
          by_contra! hall; exact hxt (funext hall)
        let x' : Site d := Function.update x i₀ (if x i₀ < t₂ i₀ then x i₀ + 1 else x i₀ - 1)
        have hx'R : ∀ i, (x' i - torLift b i).natAbs ≤ R := fun i => by
          by_cases h : i = i₀
          · subst h; simp only [x', Function.update_self]
            have h1 := hxR i
            have h2 : (t₂ i - torLift b i).natAbs ≤ R := by
              rw [ht2_d i, torProj_torLift]
              have := torDist_le_iff.mp hb2_d i
              have hsym : torCoord (b₂ i - b i) = torCoord (b i - b₂ i) := by rw [← neg_sub, torCoord_neg]
              omega
            split_ifs <;> omega
          · simp only [x', Function.update_of_ne h]; exact hxR i
        have hx'sum : (∑ i : Fin d, (x' i - t₂ i).natAbs) ≤ k := by
          have hlt_i0 : (x' i₀ - t₂ i₀).natAbs + 1 = (x i₀ - t₂ i₀).natAbs := by
            simp only [x', Function.update_self]; split_ifs <;> omega
          have heq_sum : (∑ i : Fin d, (x' i - t₂ i).natAbs) + 1 = ∑ i : Fin d, (x i - t₂ i).natAbs := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ (fun i => (x i - t₂ i).natAbs) (Finset.mem_univ i₀)]
            have hrest : ∑ i ∈ Finset.univ.erase i₀, (x' i - t₂ i).natAbs =
                ∑ i ∈ Finset.univ.erase i₀, (x i - t₂ i).natAbs :=
              Finset.sum_congr rfl fun i hi => by
                simp only [x', Function.update_of_ne (Finset.mem_erase.mp hi).1]
            rw [hrest]; omega
          omega
        have hx'd : torDist (torProj ν x') b ≤ R := by
          rw [← torProj_torLift b]
          exact (torDist_proj_le x' (torLift b)).trans (Finset.sup_le fun i _ => hx'R i)
        have hxd : torDist (torProj ν x) b ≤ R := by
          rw [← torProj_torLift b]
          exact (torDist_proj_le x (torLift b)).trans (Finset.sup_le fun i _ => hxR i)
        by_cases hlx' : lbl (torProj ν x') = 0
        · exact ih x' hx'R hx'sum hlx'
        · -- lbl (proj x) = 0 and lbl (proj x') = 1! Both are not false, so |m(proj x) - l| ≤ 2ζ and |m(proj x') - r| ≤ 2ζ!
          -- Contradicts |m(proj x) - m(proj x')| ≤ ζ/8 and r - l = 16ζ!
          have hlx'1 : lbl (torProj ν x') = 1 := by
            have h2 := hno2 (torProj ν x') hx'd
            generalize hv : lbl (torProj ν x') = v at hlx' h2 ⊢
            fin_cases v <;> simp_all
          have hnf1 : ¬ IsFalseLabel ζ l r (m (torProj ν x)) (lbl (torProj ν x)) := hnofalse _ hxd
          have hnf2 : ¬ IsFalseLabel ζ l r (m (torProj ν x')) (lbl (torProj ν x')) := hnofalse _ hx'd
          have hm1 : |m (torProj ν x) - l| ≤ 2 * ζ := by
            by_contra! hgt; exact hnf1 (Or.inl ⟨hlx, hgt⟩)
          have hm2 : |m (torProj ν x') - r| ≤ 2 * ζ := by
            by_contra! hgt; exact hnf2 (Or.inr (Or.inl ⟨hlx'1, hgt⟩))
          have hstep_m : |m (torProj ν x) - m (torProj ν x')| ≤ ζ / 8 := by
            by_cases heq : torProj ν x = torProj ν x'
            · rw [heq, sub_self, abs_zero]; linarith
            · refine hm_step _ _ ⟨heq, (torDist_proj_le x x').trans (Finset.sup_le fun i _ => ?_)⟩
              by_cases h : i = i₀
              · subst h; simp only [x', Function.update_self]; split_ifs <;> omega
              · simp [x', Function.update_of_ne h]
          have htri := abs_sub_le l (m (torProj ν x)) (m (torProj ν x'))
          have htri2 := abs_sub_le l (m (torProj ν x')) r
          rw [abs_sub_comm l (m (torProj ν x))] at htri
          rw [abs_sub_comm l r, abs_of_pos (sub_pos.mpr hlr)] at htri2
          linarith
    obtain ⟨c, hcR, hcl, hcr⟩ := hwalk (∑ i : Fin d, (t₁ i - t₂ i).natAbs) t₁
      (fun i => by
        rw [ht1_d i, torProj_torLift]
        have := torDist_le_iff.mp hb1_d i
        have hsym : torCoord (b₁ i - b i) = torCoord (b i - b₁ i) := by rw [← neg_sub, torCoord_neg]
        omega)
      le_rfl (by rwa [ht1_p])
    have hnf := hnofalse c hcR
    have h2 := hno2 c hcR
    generalize hv : lbl c = v at hnf h2
    fin_cases v
    · exact hnf (Or.inl ⟨rfl, hcl⟩)
    · exact hnf (Or.inr (Or.inl ⟨rfl, hcr⟩))
    · exact h2 rfl
  -- For each b ∈ Good, the witness b_* has D0_n-ball inside deep(Γ) and pays ≥ c_mid * (2*s_lip+1)^d!
  let Deep := Γ.filter fun z => (M + 1) * D0_n < wallDepth Γ z
  have hgood_pay : ∀ b ∈ Good, c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d ≤
      ∑ z ∈ Deep.filter (fun z => torDist z b ≤ R + D0_n), pay z := by
    intro b hb
    obtain ⟨bstar, hbst_d, hbst_l⟩ := hex_two b hb
    have hnf := (Finset.mem_filter.mp hb).2 bstar hbst_d
    have hm_far : ζ ≤ |m bstar - l| ∧ ζ ≤ |m bstar - r| := by
      constructor <;> (by_contra! hlt; exact hnf (Or.inr (Or.inr ⟨hbst_l, by tauto⟩)))
    have hball_far : ∀ c, torDist c bstar ≤ s_lip →
        7 * ζ / 8 ≤ |m c - l| ∧ 7 * ζ / 8 ≤ |m c - r| := fun c hc => by
      have h1 := hm_lip bstar c (by rwa [torDist_symm])
      constructor
      · have := abs_sub_le (m bstar) (m c) l; linarith
      · have := abs_sub_le (m bstar) (m c) r; linarith
    have hch := hcharge bstar hball_far
    -- Show every z with torDist z bstar ≤ D0_n belongs to Deep.filter (torDist · b ≤ R + D0_n)!
    refine hch.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun _ _ _ => hpay_nn _)
    have hzb : torDist z bstar ≤ D0_n := (Finset.mem_filter.mp hz).2
    have hzb_R : torDist z b ≤ R + D0_n := (torDist_triangle z bstar b).trans (by omega)
    -- Every u within R of bstar is in Z, and in fact in the same component of Z as b ∈ Γ!
    -- Specifically, since torDist bstar b ≤ R, bstar and z are connected to b inside ball(bstar, R) ⊆ Z!
    have hball_Z : ∀ u : Site d, torDist (torProj ν u) bstar ≤ R → siteType lbl R u = 0 := fun u hu => by
      unfold siteType
      have h0 : ¬ ∀ c, torDist c (torProj ν u) ≤ R → lbl c = 0 := fun h => by
        have := h bstar (by rwa [torDist_symm]); rw [hbst_l] at this; exact absurd this (by decide)
      have h1 : ¬ ∀ c, torDist c (torProj ν u) ≤ R → lbl c = 1 := fun h => by
        have := h bstar (by rwa [torDist_symm]); rw [hbst_l] at this; exact absurd this (by decide)
      rw [ite_eq_right h0, ite_eq_right h1]
    have hball_Γ : ∀ c : Block d ν, torDist c bstar ≤ R → c ∈ Γ := fun c hc => by
      -- Walk along lifted geodesic from torLift b to bstar, then to c — all inside ball(bstar, R) ⊆ Z!
      -- Since b ∈ Γ, the entire component of Z containing torLift b is disjoint from hidden Z (SmallShape d N)!
      set Z : Set (Site d) := {s | siteType lbl R s = 0}
      have hbG := (mem_torVisWall_iff lbl R N (torLift b)).mp (by rw [torProj_torLift]; exact (Finset.mem_filter.mp hb).1)
      have hR1 : 1 ≤ R := by unfold R; exact Nat.mul_pos (by omega) hD0
      have hdt1 := (domainTypes d hd (siteType lbl R) (SmallShape d N)
        (fun _ _ hnb h1 h2 => siteType_nb lbl hR1 hnb h1 h2)
        (smallShape_fin Z N)).1
      obtain ⟨t_star, hts_p, hts_d⟩ := exists_lift_dist (torLift b) bstar
      obtain ⟨t_c, htc_p, htc_d⟩ := exists_lift_dist t_star c
      have hconn1 : Conn Z (torLift b) t_star := conn_box' fun u hu => by
        refine hball_Z u ?_
        rw [← hts_p]
        refine (torDist_proj_le u t_star).trans (Finset.sup_le fun i _ => ?_)
        have h1 := hu i
        have h2 : (t_star i - torLift b i).natAbs ≤ R := by
          rw [hts_d i, torProj_torLift]
          have := torDist_le_iff.mp hbst_d i
          have hsym : torCoord (bstar i - b i) = torCoord (b i - bstar i) := by rw [← neg_sub, torCoord_neg]
          omega
        omega
      have hconn2 : Conn Z t_star t_c := conn_box' fun u hu => by
        refine hball_Z u ?_
        rw [← hts_p]
        refine (torDist_proj_le u t_star).trans (Finset.sup_le fun i _ => ?_)
        have h1 := hu i
        have h2 : (t_c i - t_star i).natAbs ≤ R := by
          rw [htc_d i, hts_p]
          have := torDist_le_iff.mp hc i
          have hsym : torCoord (c i - bstar i) = torCoord (bstar i - c i) := by rw [← neg_sub, torCoord_neg]
          omega
        omega
      have hconn := hconn1.trans hconn2
      have hnotH : t_c ∉ hidden Z (SmallShape d N) := fun hcH =>
        hbG.2 (hdt1 {s | Conn Z (torLift b) s} ⟨torLift b, hbG.1, rfl⟩ ⟨t_c, hconn, hcH⟩ (Conn.refl hbG.1))
      have hmem := (mem_torVisWall_iff lbl R N t_c).mpr ⟨hconn.right, hnotH⟩
      rwa [htc_p] at hmem
    have hR_split : R = (M + 1) * D0_n + D0_n := by unfold R; ring
    have hz_inΓ : z ∈ Γ := hball_Γ z (by omega)
    have hz_deep : (M + 1) * D0_n < wallDepth Γ z := by
      by_cases hne : (Finset.univ \ Γ).Nonempty
      · rw [wallDepth, dite_eq_left hne]
        obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hne fun x => torDist z x
        rw [ha_eq]
        have ha_notΓ : a ∉ Γ := (Finset.mem_sdiff.mp ha).2
        have ha_far : R < torDist a bstar := by
          by_contra! hle; exact ha_notΓ (hball_Γ a hle)
        have htri := torDist_triangle a z bstar
        rw [torDist_symm a z] at htri
        omega
      · rw [wallDepth, dite_eq_right hne]; omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz_inΓ, hz_deep⟩, hzb_R⟩
  -- Double count Good against Deep!
  have hdouble : (Good.card : ℝ) * (c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d) ≤
      ((2 * (R + D0_n) + 1 : ℕ) : ℝ) ^ d * ∑ z ∈ Deep, pay z := by
    calc (Good.card : ℝ) * (c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d)
        = ∑ _b ∈ Good, c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d := by simp
      _ ≤ ∑ b ∈ Good, ∑ z ∈ Deep.filter (fun z => torDist z b ≤ R + D0_n), pay z :=
          Finset.sum_le_sum hgood_pay
      _ = ∑ z ∈ Deep, ((Good.filter fun b => torDist z b ≤ R + D0_n).card : ℝ) * pay z := by
          have hrew (b : Block d ν) :
              ∑ z ∈ Deep.filter (fun z => torDist z b ≤ R + D0_n), pay z =
              ∑ z ∈ Deep, if torDist z b ≤ R + D0_n then pay z else 0 := by
            rw [Finset.sum_filter]
          simp_rw [hrew]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Deep, ((2 * (R + D0_n) + 1 : ℕ) : ℝ) ^ d * pay z := by
          refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (hpay_nn z)
          have hsub : Good.filter (fun b => torDist z b ≤ R + D0_n) ⊆
              Finset.univ.filter fun b => torDist b z ≤ R + D0_n := fun b hb =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, by rw [torDist_symm]; exact (Finset.mem_filter.mp hb).2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans (hball_card (R + D0_n) z)
      _ = ((2 * (R + D0_n) + 1 : ℕ) : ℝ) ^ d * ∑ z ∈ Deep, pay z := by rw [← Finset.mul_sum]
  -- Lower bound Good.card ≥ Γ.card - (2*R + 1)^d * fΓ!
  have hgood_card : (Γ.card : ℝ) - ((2 * R + 1 : ℕ) : ℝ) ^ d * (fΓ : ℝ) ≤ (Good.card : ℝ) := by
    let Bad := Γ \ Good
    have hsub : Bad ⊆ (Finset.univ.filter fun c : Block d ν =>
        (∃ b ∈ Γ, torDist c b ≤ R) ∧ IsFalseLabel ζ l r (m c) (lbl c)).biUnion
        fun c => Finset.univ.filter fun b : Block d ν => torDist b c ≤ R := by
      intro b hb
      obtain ⟨hbΓ, hb_notG⟩ := Finset.mem_sdiff.mp hb
      simp only [Good, Finset.mem_filter, hbΓ, true_and, not_forall, Classical.not_not] at hb_notG
      obtain ⟨c, hcb, hfc⟩ := hb_notG
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨b, hbΓ, hcb⟩, hfc⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, by rwa [torDist_symm]⟩⟩
    have hbad_le : Bad.card ≤ (2 * R + 1) ^ d * fΓ := by
      calc Bad.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ Finset.univ.filter (fun c : Block d ν =>
              (∃ b ∈ Γ, torDist c b ≤ R) ∧ IsFalseLabel ζ l r (m c) (lbl c)), (2 * R + 1) ^ d :=
            Finset.sum_le_sum fun c _ => hball_card R c
        _ = (2 * R + 1) ^ d * fΓ := by simp [fΓ, mul_comm]
    have htot : Bad.card + Good.card = Γ.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hcast1 : (Bad.card : ℝ) + (Good.card : ℝ) = (Γ.card : ℝ) := by exact_mod_cast htot
    have hcast2 : (Bad.card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) ^ d * (fΓ : ℝ) := by exact_mod_cast hbad_le
    linarith
  have hden : (0 : ℝ) < ((2 * (R + D0_n) + 1 : ℕ) : ℝ) ^ d := by positivity
  have h1 := mul_le_mul_of_nonneg_right hgood_card (show 0 ≤ c_mid * ((2 * s_lip + 1 : ℕ) : ℝ) ^ d by positivity)
  have h2 := h1.trans hdouble
  have h3 := (div_le_iff₀' hden).mpr h2
  refine (le_of_eq ?_).trans h3
  ring

end QuantumVDW.TwoPhase
