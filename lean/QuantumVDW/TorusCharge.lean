module

public import QuantumVDW.TorusMeasure
public import QuantumVDW.TorusEntropy
public import QuantumVDW.TorusSystem
public import QuantumVDW.CommonNeighbor

/-!
# Measurement kinetic cost, local two-phase charge, wall price, false labels, and partition entropy
## version 0.10 — 20261226. Implements Lemmas 3.3, 3.7, 3.8, 3.11 and Proposition 4.2(c) on `Block d ν`.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Measurement Glue Corridor Kac GridCut Packing Walls Truncate _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Derivative bounds and Proposition 4.2(c) (Measurement kinetic cost) -/

/-- Helper: evaluating a finite sum of continuous linear maps. -/
private lemma clm_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (f : ι → E →L[ℝ] F) (v : E) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

/-- Directional derivative of `torKernel R L` is bounded by `(radiusSet 1).card * Kb / R`. -/
lemma torKernel_fderiv_le {Kb R L : ℝ} (hR : 0 < R) (hKb : ∀ s, |deriv bump1D s| ≤ Kb)
    (y : Pt d) (a : Fin d) :
    |fderiv ℝ (torKernel R L) y (Pi.single a 1)| ≤ ((radiusSet d 1).card : ℝ) * (Kb / R) := by
  have hdiff : HasFDerivAt (torKernel R L) (fderiv ℝ (torKernel R L) y) y :=
    ((torKernel_smooth R L).differentiable (by simp) y).hasFDerivAt
  have hdir : HasDerivAt (fun t : ℝ => torKernel R L (y + t • (Pi.single a (1 : ℝ) : Pt d)))
      (fderiv ℝ (torKernel R L) y (Pi.single a 1)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => y + t • (Pi.single a (1 : ℝ) : Pt d)) (Pi.single a (1 : ℝ) : Pt d) 0 := by
      have h0 : HasDerivAt (fun t : ℝ => y + t • (Pi.single a (1 : ℝ) : Pt d))
          ((0 : Pt d) + (1 : ℝ) • (Pi.single a (1 : ℝ) : Pt d)) 0 :=
        (hasDerivAt_const (0 : ℝ) y).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single a (1 : ℝ) : Pt d))
      rwa [zero_add, one_smul] at h0
    have hdiff' : HasFDerivAt (torKernel R L) (fderiv ℝ (torKernel R L) y)
        ((fun t : ℝ => y + t • (Pi.single a (1 : ℝ) : Pt d)) 0) := by
      simpa using hdiff
    exact hdiff'.comp_hasDerivAt (0 : ℝ) h1
  have htend : Tendsto (fun t : ℝ => |torKernel R L (y + t • (Pi.single a (1 : ℝ) : Pt d)) - torKernel R L y| / |t|)
      (𝓝[≠] 0) (𝓝 |fderiv ℝ (torKernel R L) y (Pi.single a 1)|) := by
    have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hdir).norm
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, div_eq_inv_mul, zero_add, zero_smul, add_zero]
  refine le_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < |t| := abs_pos.mpr ht
  rw [div_le_iff₀ htpos]
  refine (torKernel_lip hR hKb (y + t • (Pi.single a (1 : ℝ) : Pt d)) y).trans (le_of_eq ?_)
  have hsum : ∑ b : Fin d, |(y + t • (Pi.single a (1 : ℝ) : Pt d)) b - y b| = |t| := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hsum]

/-- Derivative of `torSmooth R h b` in coordinate `(i, a)` is bounded by `C_d * Kb / R^(d+1)`. -/
lemma torSmooth_fderiv_le [NeZero ν] {Kb R h : ℝ} (hR : 2 * h ≤ R) (hh : 1 ≤ h)
    (h2R : 2 * R < (ν : ℝ) * h) (hKb : ∀ s, |deriv bump1D s| ≤ Kb)
    (b : Block d ν) (x : Position d n) (i : Fin n) (a : Fin d) :
    |fderiv ℝ (torSmooth R h b) x (dir i a)| ≤
      ((radiusSet d 1).card : ℝ) * Kb * (4 : ℝ) ^ d / R ^ (d + 1) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hR0 : 0 < R := by linarith
  have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb 0)
  have hdiff_i : ∀ j : Fin n, HasFDerivAt
      (fun y : Position d n => torKernel R ((ν : ℝ) * h) (y j - torCenter h b))
      ((fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x j - torCenter h b)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) j)) x := fun j =>
    (((torKernel_smooth R ((ν : ℝ) * h)).differentiable (by simp) _).hasFDerivAt).comp x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) j).hasFDerivAt.sub_const _)
  have hfd : HasFDerivAt (torSmooth R h b)
      ((1 / (h ^ d * torNorm d ν R h)) • ∑ j : Fin n,
        (fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x j - torCenter h b)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) j)) x :=
    (HasFDerivAt.fun_sum fun j _ => hdiff_i j).const_mul _
  rw [hfd.fderiv]
  change |1 / (h ^ d * torNorm d ν R h) *
    (∑ j : Fin n, (fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x j - torCenter h b)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) j)) (dir i a)| ≤ _
  rw [clm_sum_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hsingle : ∑ j : Fin n,
      fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x j - torCenter h b) (dir i a j) =
      fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x i - torCenter h b) (Pi.single a 1) := by
    rw [Finset.sum_eq_single i]
    · simp [dir]
    · intro j _ hji; simp [dir, Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsingle, abs_mul, abs_of_pos (by
    have := zero_lt_one.trans_le (torNorm_ge_one d ν R h); positivity)]
  have hnorm_lo : (R / 4) ^ d ≤ h ^ d * torNorm d ν R h := by
    have h1 := mul_le_mul_of_nonneg_left (torNorm_lower (d := d) (ν := ν) hR hh0 h2R) (by positivity : 0 ≤ h ^ d)
    refine le_trans (le_of_eq ?_) h1
    rw [← mul_pow, show h * (R / (4 * h)) = R / 4 by field_simp]
  have hinv_le : 1 / (h ^ d * torNorm d ν R h) ≤ (4 / R) ^ d := by
    rw [one_div, show (4 / R) ^ d = ((R / 4) ^ d)⁻¹ by rw [← inv_pow, inv_div]]
    exact inv_anti₀ (by positivity) hnorm_lo
  calc 1 / (h ^ d * torNorm d ν R h) * |fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x i - torCenter h b) (Pi.single a 1)|
      ≤ (4 / R) ^ d * (((radiusSet d 1).card : ℝ) * (Kb / R)) :=
        mul_le_mul hinv_le (torKernel_fderiv_le hR0 hKb _ a) (abs_nonneg _) (by positivity)
    _ = ((radiusSet d 1).card : ℝ) * Kb * (4 : ℝ) ^ d / R ^ (d + 1) := by
        rw [div_pow, pow_succ]; field_simp [hR0.ne']

/-- If particle `x i` is in block `c` at distance `> ⌈R/h⌉ + 1` from `b`,
the derivative of `torSmooth R h b` with respect to `x i` is zero! -/
lemma torSmooth_fderiv_zero [NeZero ν] {R h : ℝ} (hR : 2 * h ≤ R) (hh : 1 ≤ h)
    (h2R : 2 * R < (ν : ℝ) * h) {x : Position d n} {i : Fin n} {c b : Block d ν}
    (hxi : x i ∈ box h (torLift c)) (hfar : ⌈R / h⌉₊ + 1 < torDist c b) (a : Fin d) :
    fderiv ℝ (torSmooth R h b) x (dir i a) = 0 := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hR0 : 0 < R := by linarith
  have hdiff_i : ∀ j : Fin n, HasFDerivAt
      (fun y : Position d n => torKernel R ((ν : ℝ) * h) (y j - torCenter h b))
      ((fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x j - torCenter h b)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) j)) x := fun j =>
    (((torKernel_smooth R ((ν : ℝ) * h)).differentiable (by simp) _).hasFDerivAt).comp x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) j).hasFDerivAt.sub_const _)
  have hfd : HasFDerivAt (torSmooth R h b)
      ((1 / (h ^ d * torNorm d ν R h)) • ∑ j : Fin n,
        (fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x j - torCenter h b)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) j)) x :=
    (HasFDerivAt.fun_sum fun j _ => hdiff_i j).const_mul _
  rw [hfd.fderiv]
  change 1 / (h ^ d * torNorm d ν R h) *
    (∑ j : Fin n, (fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x j - torCenter h b)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Pt d) j)) (dir i a) = 0
  rw [clm_sum_apply]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have hsingle : ∑ j : Fin n,
      fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x j - torCenter h b) (dir i a j) =
      fderiv ℝ (torKernel R ((ν : ℝ) * h)) (x i - torCenter h b) (Pi.single a 1) := by
    rw [Finset.sum_eq_single i]
    · simp [dir]
    · intro j _ hji; simp [dir, Pi.single_eq_of_ne hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hsingle]
  -- Show torKernel R (ν*h) vanishes in an open neighborhood of (x i - torCenter h b)!
  have hloc : torKernel R ((ν : ℝ) * h) =ᶠ[𝓝 (x i - torCenter h b)] fun _ => 0 := by
    have hgt_a : ∃ a₀ : Fin d, ⌈R / h⌉₊ + 1 < torCoord (c a₀ - b a₀) := by
      by_contra! hall; exact hfar.not_ge (torDist_le_iff.mpr hall)
    obtain ⟨a₀, ha0⟩ := hgt_a
    have hxi0 := hxi a₀ (mem_univ _)
    simp only [torLift, mem_Ico, Int.cast_natCast] at hxi0
    have hcent : |x i a₀ - torCenter h c a₀| ≤ h / 2 := by
      simp only [torCenter]; rw [abs_le]; constructor <;> linarith
    have hge_R : R + h ≤ (torCoord (c a₀ - b a₀) : ℝ) * h := by
      have h1 : (⌈R / h⌉₊ : ℝ) + 2 ≤ (torCoord (c a₀ - b a₀) : ℝ) := by exact_mod_cast (by omega : ⌈R / h⌉₊ + 2 ≤ torCoord (c a₀ - b a₀))
      have h2 : R / h + 1 ≤ (torCoord (c a₀ - b a₀) : ℝ) := by linarith [Nat.le_ceil (R / h)]
      calc R + h = (R / h + 1) * h := by field_simp
        _ ≤ (torCoord (c a₀ - b a₀) : ℝ) * h := mul_le_mul_of_nonneg_right h2 hh0.le
    filter_upwards [Metric.ball_mem_nhds (x i - torCenter h b) (show 0 < h / 4 by positivity)] with y hy
    have hya : |y a₀ - (x i a₀ - torCenter h b a₀)| < h / 4 := by
      have hdist := (dist_pi_lt_iff (show 0 < h / 4 by positivity)).mp hy a₀
      have hsub : y a₀ - (x i a₀ - torCenter h b a₀) = y a₀ - (x i - torCenter h b) a₀ := rfl
      rw [hsub, ← Real.dist_eq]; exact hdist
    refine Finset.sum_eq_zero fun k hk => bumpD_zero hR0 a₀ ?_
    have hdiv : ((ν : ℤ) ∣ (((c a₀).val : ℤ) - ((b a₀).val : ℤ)) - (((c a₀ - b a₀).val : ℤ))) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    obtain ⟨q, hq⟩ := hdiv
    have hqR : (((c a₀).val : ℝ) - ((b a₀).val : ℝ)) = ((c a₀ - b a₀).val : ℝ) + (ν : ℝ) * (q : ℝ) := by
      have : (((c a₀).val : ℝ) - ((b a₀).val : ℝ)) - ((c a₀ - b a₀).val : ℝ) = (ν : ℝ) * (q : ℝ) := by exact_mod_cast hq
      linarith
    have heq_coord : torCenter h c a₀ - torCenter h b a₀ + (k a₀ : ℝ) * ((ν : ℝ) * h) =
        (((c a₀ - b a₀).val : ℝ) + ((q + k a₀ : ℤ) : ℝ) * (ν : ℝ)) * h := by
      simp only [torCenter, Int.cast_add]; nlinarith
    have hdiff_c : (torCoord (c a₀ - b a₀) : ℝ) * h ≤
        |torCenter h c a₀ - torCenter h b a₀ + (k a₀ : ℝ) * ((ν : ℝ) * h)| := by
      rw [heq_coord, abs_mul, abs_of_pos hh0]
      refine mul_le_mul_of_nonneg_right ?_ hh0.le
      set m : ℤ := q + k a₀
      have hvlt := (c a₀ - b a₀).val_lt
      unfold torCoord
      by_cases hm0 : 0 ≤ m
      · have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
        rw [abs_of_nonneg (add_nonneg (Nat.cast_nonneg _) (mul_nonneg hmR (Nat.cast_nonneg _)))]
        have : (0 : ℝ) ≤ (m : ℝ) * (ν : ℝ) := mul_nonneg (by exact_mod_cast hm0) (Nat.cast_nonneg _)
        have hle : ((min (c a₀ - b a₀).val (ν - (c a₀ - b a₀).val) : ℕ) : ℝ) ≤ ((c a₀ - b a₀).val : ℝ) := by
          exact_mod_cast min_le_left (c a₀ - b a₀).val (ν - (c a₀ - b a₀).val)
        linarith
      · have hm1 : m ≤ -1 := by omega
        have hnp : ((c a₀ - b a₀).val : ℝ) + (m : ℝ) * (ν : ℝ) ≤ -((ν - (c a₀ - b a₀).val : ℕ) : ℝ) := by
          rw [Nat.cast_sub hvlt.le]
          have : (m : ℝ) ≤ -1 := by exact_mod_cast hm1
          nlinarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
        rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg (ν - (c a₀ - b a₀).val) : (0 : ℝ) ≤ _)])]
        have hle : ((min (c a₀ - b a₀).val (ν - (c a₀ - b a₀).val) : ℕ) : ℝ) ≤ ((ν - (c a₀ - b a₀).val : ℕ) : ℝ) := by
          exact_mod_cast min_le_right (c a₀ - b a₀).val (ν - (c a₀ - b a₀).val)
        linarith
    have htri : |torCenter h c a₀ - torCenter h b a₀ + (k a₀ : ℝ) * ((ν : ℝ) * h)| ≤
        |y a₀ + (k a₀ : ℝ) * ((ν : ℝ) * h)| + |y a₀ - (x i a₀ - torCenter h b a₀)| + |x i a₀ - torCenter h c a₀| := by
      have h1 := abs_sub_le (torCenter h c a₀ - torCenter h b a₀ + (k a₀ : ℝ) * ((ν : ℝ) * h))
        (y a₀ + (k a₀ : ℝ) * ((ν : ℝ) * h)) 0
      have h2 := abs_sub_le (torCenter h c a₀ - torCenter h b a₀ - y a₀) (-(x i a₀ - torCenter h c a₀)) 0
      have he1 : (torCenter h c a₀ - torCenter h b a₀ + (k a₀ : ℝ) * ((ν : ℝ) * h)) -
          (y a₀ + (k a₀ : ℝ) * ((ν : ℝ) * h)) = torCenter h c a₀ - torCenter h b a₀ - y a₀ := by ring
      have he2 : (torCenter h c a₀ - torCenter h b a₀ - y a₀) - -(x i a₀ - torCenter h c a₀) =
          -(y a₀ - (x i a₀ - torCenter h b a₀)) := by ring
      rw [sub_zero, sub_zero, he1] at h1
      rw [sub_zero, sub_zero, he2, abs_neg, abs_neg] at h2
      linarith
    simp only [Pi.add_apply]
    linarith
  rw [hloc.fderiv_eq]
  simp

/-- The partition probability `Q P_part x = P(P_part | X)` using `labelProb` and `torSmooth`. -/
def torPartProb [NeZero ν] (hd : 2 ≤ d) (ψ : ℝ → ℝ) (B ζ l r R_sm h : ℝ)
    {R_w : ℕ} (hRw : 1 ≤ R_w) (N cutD : ℕ) (P_part : TorPartition d ν) (x : Position d n) : ℝ :=
  partitionProb (labelProb ψ B ζ l r)
    (fun lbl => buildPartition hd lbl hRw N cutD)
    (fun b => torSmooth R_sm h b x) P_part

lemma torPartProb_sum [NeZero ν] (hd : 2 ≤ d) (ψ : ℝ → ℝ) (B ζ l r R_sm h : ℝ)
    {R_w : ℕ} (hRw : 1 ≤ R_w) (N cutD : ℕ) (x : Position d n) :
    ∑ P_part : TorPartition d ν, torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part x = 1 :=
  sum_partitionProb (sum_labelProb ψ B ζ l r) _ _

lemma torPartProb_symm [NeZero ν] (hd : 2 ≤ d) (ψ : ℝ → ℝ) (B ζ l r R_sm h : ℝ)
    {R_w : ℕ} (hRw : 1 ≤ R_w) (N cutD : ℕ) (P_part : TorPartition d ν)
    (π : Equiv.Perm (Fin n)) (x : Position d n) :
    torPartProb hd ψ B ζ l r R_sm h hRw N cutD P_part (x ∘ π) =
      torPartProb hd ψ B ζ l r R_sm h hRw N cutD P_part x := by
  unfold torPartProb
  congr 1
  funext b
  exact torSmooth_symm R_sm h b π x

/-- `torPartProb P_part` satisfies `Localization.Outcome` with a uniform slope constant `D_slope`. -/
lemma torPartProb_outcome [NeZero ν] (hd : 2 ≤ d) {ψ : ℝ → ℝ} (hψ : IsCutoff ψ)
    {B ζ l r R_sm h : ℝ} (hB : 0 ≤ B) (hζ : 0 < ζ) (hR : 2 * h ≤ R_sm) (hh : 1 ≤ h)
    (h2R : 2 * R_sm < (ν : ℝ) * h) {R_w : ℕ} (hRw : 1 ≤ R_w) (N cutD : ℕ) :
    ∃ D_slope ≥ 0, ∀ P_part : TorPartition d ν,
      Outcome (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) D_slope := by
  obtain ⟨Kψ, hKψ0, hKψ⟩ := hψ.exists_bound
  obtain ⟨Kb, hKb0, hKb⟩ := bump1D_deriv_bound
  have hR0 : 0 < R_sm := by linarith
  have hsm_all : ContDiff ℝ ∞ (fun x : Position d n => fun b : Block d ν => torSmooth R_sm h b x) :=
    contDiff_pi.mpr fun b => torSmooth_smooth R_sm h b
  let G_sm : ℝ := ((radiusSet d 1).card : ℝ) * Kb * (4 : ℝ) ^ d / R_sm ^ (d + 1)
  let D_slope : ℝ := (n : ℝ) * (d : ℝ) * (ν : ℝ) ^ d * (8 * Kψ / ζ * B) * G_sm
  refine ⟨D_slope, by unfold D_slope G_sm; positivity, fun P_part => ?_⟩
  have hp_sm := contDiff_labelProb (B := B) hψ hζ l r
  have hp_pos := labelProb_pos ψ B ζ l r
  have hP_sm : ContDiff ℝ ∞ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) :=
    (contDiff_partitionProb hp_sm _ P_part).comp hsm_all
  refine ⟨hP_sm, ?_, fun x => ?_, fun x => ?_⟩
  · rcases partitionProb_zero_or_pos hp_pos (fun lbl => buildPartition hd lbl hRw N cutD) P_part with h0 | hp
    · exact Or.inr fun x => h0 _
    · exact Or.inl fun x => hp _
  · have hsum := torPartProb_sum (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD x
    rw [← hsum]
    exact Finset.single_le_sum
      (f := fun z => torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD z x)
      (fun z _ => Finset.sum_nonneg fun g _ => Finset.prod_nonneg fun b _ => (hp_pos _ _).le)
      (Finset.mem_univ P_part)
  · -- Bound ‖fderiv (torPartProb P_part) x‖ using operator norm via coordinate basis dir i a
    have hdb := labelProb_derivBound hψ hζ l r hB hKψ
    have hpart_le : ∀ b : Block d ν,
        |partialPartitionProb (labelProb ψ B ζ l r) (fun lbl : Block d ν → Fin 3 => buildPartition hd lbl hRw N cutD)
          (fun c : Block d ν => torSmooth R_sm h c x) b P_part| ≤
        (8 * Kψ / ζ * B) * torPartProb (ν := ν) (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part x := by
      intro b
      set m : Block d ν → ℝ := fun c => torSmooth R_sm h c x
      set F := fun lbl : Block d ν → Fin 3 => buildPartition hd lbl hRw N cutD
      -- partialPartitionProb = ∑ t, restWeight * ∑_{a : F(glue b t a) = P_part} (labelProb a)'(m b)
      -- By labelProb_derivBound, |∑_{a ∈ S} (labelProb a)'(m b)| ≤ (8*Kψ/ζ*B) * ∑_{a ∈ S} labelProb a (m b)!
      have hderiv_eq : partialPartitionProb (labelProb ψ B ζ l r) F m b P_part =
          ∑ t : {j : Block d ν // j ≠ b} → Fin 3,
            restWeight (labelProb ψ B ζ l r) m b t *
              deriv (fun s => ∑ a ∈ Finset.univ.filter (fun a => F (glue b t a) = P_part),
                labelProb ψ B ζ l r a s) (m b) := by
        unfold partialPartitionProb
        have hfn : (fun s => partitionProb (labelProb ψ B ζ l r) F (Function.update m b s) P_part) =
            fun s => ∑ t : {j : Block d ν // j ≠ b} → Fin 3,
              restWeight (labelProb ψ B ζ l r) m b t *
                ∑ a ∈ Finset.univ.filter (fun a => F (glue b t a) = P_part), labelProb ψ B ζ l r a s := by
          funext s; exact partitionProb_update _ F m b P_part s
        rw [hfn]
        have hd_t : ∀ t : {j : Block d ν // j ≠ b} → Fin 3,
            HasDerivAt (fun s => restWeight (labelProb ψ B ζ l r) m b t *
              ∑ a ∈ Finset.univ.filter (fun a => F (glue b t a) = P_part), labelProb ψ B ζ l r a s)
              (restWeight (labelProb ψ B ζ l r) m b t *
                deriv (fun s => ∑ a ∈ Finset.univ.filter (fun a => F (glue b t a) = P_part),
                  labelProb ψ B ζ l r a s) (m b)) (m b) := fun t => by
          have hd_sum : DifferentiableAt ℝ (fun s => ∑ a ∈ Finset.univ.filter (fun a => F (glue b t a) = P_part),
              labelProb ψ B ζ l r a s) (m b) :=
            DifferentiableAt.fun_sum fun a _ => (hp_sm a).differentiable (by simp) (m b)
          exact hd_sum.hasDerivAt.const_mul _
        exact (HasDerivAt.fun_sum fun t _ => hd_t t).deriv
      rw [hderiv_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ t, |restWeight (labelProb ψ B ζ l r) m b t *
              deriv (fun s => ∑ a ∈ Finset.univ.filter (fun a => F (glue b t a) = P_part),
                labelProb ψ B ζ l r a s) (m b)|
          ≤ ∑ t, restWeight (labelProb ψ B ζ l r) m b t *
              ((8 * Kψ / ζ * B) * ∑ a ∈ Finset.univ.filter (fun a => F (glue b t a) = P_part),
                labelProb ψ B ζ l r a (m b)) := by
            refine Finset.sum_le_sum fun t _ => ?_
            have hrw : 0 ≤ restWeight (labelProb ψ B ζ l r) m b t :=
              restWeight_nonneg (fun a s => (hp_pos a s).le) m b t
            rw [abs_mul, abs_of_nonneg hrw]
            refine mul_le_mul_of_nonneg_left ?_ hrw
            exact (hdb (m b) _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
        _ = (8 * Kψ / ζ * B) * partitionProb (labelProb ψ B ζ l r) F m P_part := by
            rw [partitionProb_eq _ F m b P_part]; unfold outcomeMass fiberSum
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by ring
    -- Apply operator norm bound via coordinates v = ∑ i, ∑ a, v i a • dir i a
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have hPnn : 0 ≤ torPartProb hd ψ B ζ l r R_sm h hRw N cutD P_part x :=
        Finset.sum_nonneg fun g _ => Finset.prod_nonneg fun b _ => (hp_pos _ _).le
      unfold D_slope G_sm; positivity) fun v => ?_
    have hv_eq : v = ∑ i : Fin n, ∑ a : Fin d, (v i a) • dir i a := by
      ext i a
      simp only [Finset.sum_apply, dir, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      rw [Finset.sum_eq_single i (fun c _ hc => by simp [Ne.symm hc]) (fun h => absurd (Finset.mem_univ i) h)]
      simp only [ite_true]
      rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (fun h => absurd (Finset.mem_univ a) h)]
      simp
    have hcomp : ∀ i a, fderiv ℝ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) x (dir i a) =
        ∑ b : Block d ν, fderiv ℝ (torSmooth R_sm h b) x (dir i a) *
          partialPartitionProb (labelProb ψ B ζ l r) (fun lbl => buildPartition hd lbl hRw N cutD)
            (fun c => torSmooth R_sm h c x) b P_part := fun i a => by
      have hf1 : HasFDerivAt (fun m : Block d ν → ℝ =>
          partitionProb (labelProb ψ B ζ l r) (fun lbl => buildPartition hd lbl hRw N cutD) m P_part)
          (fderiv ℝ (fun m => partitionProb (labelProb ψ B ζ l r)
            (fun lbl => buildPartition hd lbl hRw N cutD) m P_part) (fun c => torSmooth R_sm h c x))
          (fun c => torSmooth R_sm h c x) :=
        ((contDiff_partitionProb hp_sm _ P_part).differentiable (by simp) _).hasFDerivAt
      have hf2 : HasFDerivAt (fun y : Position d n => fun c : Block d ν => torSmooth R_sm h c y)
          (fderiv ℝ (fun y : Position d n => fun c : Block d ν => torSmooth R_sm h c y) x) x :=
        (hsm_all.differentiable (by simp) x).hasFDerivAt
      have hch := (hf1.comp x hf2).fderiv
      change fderiv ℝ ((fun m => partitionProb _ _ m P_part) ∘ (fun y c => torSmooth R_sm h c y)) x (dir i a) = _
      rw [hch, ContinuousLinearMap.comp_apply,
        fderiv_partitionProb_apply (fun a => (hp_sm a).of_le (by norm_num))
          (fun lbl => buildPartition hd lbl hRw N cutD) P_part (fun c => torSmooth R_sm h c x)]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      have hproj : HasFDerivAt (fun y : Position d n => torSmooth R_sm h b y)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Block d ν => ℝ) b).comp
            (fderiv ℝ (fun y : Position d n => fun c : Block d ν => torSmooth R_sm h c y) x)) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Block d ν => ℝ) b).hasFDerivAt.comp x hf2
      rw [hproj.fderiv]; rfl
    have hdir_le (i : Fin n) (a : Fin d) :
        |fderiv ℝ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) x (dir i a)| ≤
        (ν : ℝ) ^ d * (8 * Kψ / ζ * B) * G_sm *
          torPartProb hd ψ B ζ l r R_sm h hRw N cutD P_part x := by
      rw [hcomp i a]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ b : Block d ν, |fderiv ℝ (torSmooth R_sm h b) x (dir i a) *
              partialPartitionProb (labelProb ψ B ζ l r) (fun lbl => buildPartition hd lbl hRw N cutD)
                (fun c => torSmooth R_sm h c x) b P_part|
          ≤ ∑ _b : Block d ν, G_sm * ((8 * Kψ / ζ * B) *
              torPartProb hd ψ B ζ l r R_sm h hRw N cutD P_part x) := by
            refine Finset.sum_le_sum fun b _ => ?_
            rw [abs_mul]
            exact mul_le_mul (torSmooth_fderiv_le hR hh h2R hKb b x i a) (hpart_le b)
              (abs_nonneg _) (by unfold G_sm; positivity)
        _ = (ν : ℝ) ^ d * (8 * Kψ / ζ * B) * G_sm *
              torPartProb hd ψ B ζ l r R_sm h hRw N cutD P_part x := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, ZMod.card,
              Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
            ring
    rw [Real.norm_eq_abs]
    conv_lhs => rw [hv_eq]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin n, |∑ a : Fin d, v i a *
            fderiv ℝ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) x (dir i a)|
        ≤ ∑ i : Fin n, ∑ a : Fin d, ‖v‖ *
            ((ν : ℝ) ^ d * (8 * Kψ / ζ * B) * G_sm *
              torPartProb hd ψ B ζ l r R_sm h hRw N cutD P_part x) := by
          refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
          have hvia : |v i a| ≤ ‖v‖ := by
            have h1 : ‖v i a‖ ≤ ‖v i‖ := norm_le_pi_norm (v i) a
            have h2 : ‖v i‖ ≤ ‖v‖ := norm_le_pi_norm v i
            simpa [Real.norm_eq_abs] using h1.trans h2
          exact mul_le_mul hvia (hdir_le i a) (abs_nonneg _) (norm_nonneg v)
      _ = D_slope * torPartProb hd ψ B ζ l r R_sm h hRw N cutD P_part x * ‖v‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          unfold D_slope; ring

/-- **Proposition 4.2(c)** pointwise in `x`: the measurement Fisher cost at a separated
configuration `x` in `cube d (ν * h)` is bounded by
`C(d, ψ, ζ, R_sm/h, R_w) * (B^2 / R_sm^(d+2)) * E_lbl[|Γ|]`. -/
theorem tor_measurement_cost_pointwise [NeZero ν] (hd : 2 ≤ d)
    {ψ : ℝ → ℝ} (hψ : IsCutoff ψ) {B ζ l r R_sm h : ℝ}
    (hB : 0 ≤ B) (hζ : 0 < ζ) (hR : 2 * h ≤ R_sm) (hh : 1 ≤ h)
    (h2R : 2 * R_sm < (ν : ℝ) * h) {R_w : ℕ} (hRw : 1 ≤ R_w) {N cutD : ℕ}
    (hν : 4 * (R_w + 1 + N) + 8 < ν)
    {x : Position d n} (hx : separated x) (hcube : ∀ i, x i ∈ cube d ((ν : ℝ) * h)) :
    ∃ C_m ≥ 0, ∀ (Kψ Kb : ℝ), (∀ s, |deriv ψ s| ≤ Kψ) → (∀ s, |deriv bump1D s| ≤ Kb) →
      ∑ i : Fin n, ∑ a : Fin d, ∑ P_part : TorPartition d ν,
        fderiv ℝ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) x (dir i a) ^ 2 /
          (4 * torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part x) ≤
        32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
          (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
          (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2)) *
          ∑ lbl : Block d ν → Fin 3,
            familyProb (labelProb ψ B ζ l r) (fun b => torSmooth R_sm h b x) lbl *
              ((torVisWall lbl R_w N).card : ℝ) := by
  refine ⟨0, le_rfl, fun Kψ Kb hKψ hKb => ?_⟩
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hR0 : 0 < R_sm := by linarith
  have hKb0 : 0 ≤ Kb := (abs_nonneg _).trans (hKb 0)
  have hKψ0 : 0 ≤ Kψ := (abs_nonneg _).trans (hKψ 0)
  have hp_sm := contDiff_labelProb (B := B) hψ hζ l r
  have hp_pos := labelProb_pos ψ B ζ l r
  have hsm_all : ContDiff ℝ ∞ (fun y : Position d n => fun b : Block d ν => torSmooth R_sm h b y) :=
    contDiff_pi.mpr fun b => torSmooth_smooth R_sm h b
  let m : Block d ν → ℝ := fun b => torSmooth R_sm h b x
  let F : (Block d ν → Fin 3) → TorPartition d ν := fun lbl => buildPartition hd lbl hRw N cutD
  let G_sm : ℝ := ((radiusSet d 1).card : ℝ) * Kb * (4 : ℝ) ^ d / R_sm ^ (d + 1)
  let rad : ℕ := ⌈R_sm / h⌉₊ + 1
  -- Assign each particle i its unique block blk i
  have hpart : ∀ i : Fin n, ∃! c : Block d ν, x i ∈ box h (torLift c) := by
    intro i
    let c : Block d ν := fun a => (⌊x i a / h⌋₊ : ZMod ν)
    have hc_val : ∀ a, (c a).val = ⌊x i a / h⌋₊ := fun a => by
      have h1 : x i a / h < (ν : ℝ) := (div_lt_iff₀ hh0).mpr (by have := (hcube i a (mem_univ _)).2; linarith)
      exact ZMod.val_natCast_of_lt ((Nat.floor_lt (div_nonneg (hcube i a (mem_univ _)).1.le hh0.le)).mpr h1)
    refine ⟨c, fun a _ => ?_, fun c' hc' => ?_⟩
    · simp only [torLift, hc_val a, mem_Ico, Int.cast_natCast]
      have hnn : 0 ≤ x i a / h := div_nonneg (hcube i a (mem_univ _)).1.le hh0.le
      exact ⟨by have := (le_div_iff₀ hh0).mp (Nat.floor_le hnn); linarith,
        by have := (div_lt_iff₀ hh0).mp (Nat.lt_floor_add_one (x i a / h)); linarith⟩
    · funext a
      have ha1 := hc' a (mem_univ _); simp only [torLift, mem_Ico, Int.cast_natCast] at ha1
      have hfl : ⌊x i a / h⌋₊ = (c' a).val :=
        (Nat.floor_eq_iff (div_nonneg (hcube i a (mem_univ _)).1.le hh0.le)).mpr
          ⟨(le_div_iff₀ hh0).mpr (by linarith [ha1.1]), (div_lt_iff₀ hh0).mpr (by linarith [ha1.2])⟩
      simp [c, hfl]
  let blk : Fin n → Block d ν := fun i => (hpart i).choose
  have hblk_mem (i : Fin n) : x i ∈ box h (torLift (blk i)) := (hpart i).choose_spec.1
  -- Ball cardinality helper on Block d ν
  have hball_card (r0 : ℕ) (c0 : Block d ν) :
      (Finset.univ.filter fun b : Block d ν => torDist c0 b ≤ r0).card ≤ (2 * r0 + 1) ^ d := by
    let f : Site d → Block d ν := fun s => c0 + torProj ν s
    have hsub : (Finset.univ.filter fun b : Block d ν => torDist c0 b ≤ r0) ⊆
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
  -- Chain rule + Cauchy-Schwarz over active blocks b with torDist (blk i) b ≤ rad
  have hchain (i : Fin n) (a : Fin d) (P_part : TorPartition d ν) :
      fderiv ℝ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) x (dir i a) ^ 2 ≤
        ((2 * rad + 1 : ℕ) : ℝ) ^ d * G_sm ^ 2 *
          ∑ b ∈ Finset.univ.filter (fun b : Block d ν => torDist (blk i) b ≤ rad),
            partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 := by
    have hcomp : fderiv ℝ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) x (dir i a) =
        ∑ b ∈ Finset.univ.filter (fun b : Block d ν => torDist (blk i) b ≤ rad),
          fderiv ℝ (torSmooth R_sm h b) x (dir i a) *
            partialPartitionProb (labelProb ψ B ζ l r) F m b P_part := by
      have hf1 : HasFDerivAt (fun m' : Block d ν → ℝ => partitionProb (labelProb ψ B ζ l r) F m' P_part)
          (fderiv ℝ (fun m' => partitionProb (labelProb ψ B ζ l r) F m' P_part) m) m :=
        ((contDiff_partitionProb hp_sm _ P_part).differentiable (by simp) _).hasFDerivAt
      have hf2 : HasFDerivAt (fun y : Position d n => fun c : Block d ν => torSmooth R_sm h c y)
          (fderiv ℝ (fun y : Position d n => fun c : Block d ν => torSmooth R_sm h c y) x) x :=
        (hsm_all.differentiable (by simp) x).hasFDerivAt
      have hch := (hf1.comp x hf2).fderiv
      change fderiv ℝ ((fun m' => partitionProb _ F m' P_part) ∘ (fun y c => torSmooth R_sm h c y)) x (dir i a) = _
      rw [hch, ContinuousLinearMap.comp_apply,
        fderiv_partitionProb_apply (fun a => (hp_sm a).of_le (by norm_num)) F P_part m]
      have heq_b (b : Block d ν) :
          (fderiv ℝ (fun y : Position d n => fun c : Block d ν => torSmooth R_sm h c y) x (dir i a)) b =
          fderiv ℝ (torSmooth R_sm h b) x (dir i a) := by
        have hproj : HasFDerivAt (fun y : Position d n => torSmooth R_sm h b y)
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Block d ν => ℝ) b).comp
              (fderiv ℝ (fun y : Position d n => fun c : Block d ν => torSmooth R_sm h c y) x)) x :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Block d ν => ℝ) b).hasFDerivAt.comp x hf2
        rw [hproj.fderiv]; rfl
      simp_rw [heq_b]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
      have hfar : rad < torDist (blk i) b := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hb; exact hb
      rw [torSmooth_fderiv_zero hR hh h2R (hblk_mem i) hfar a, zero_mul]
    rw [hcomp]
    set S := Finset.univ.filter (fun b : Block d ν => torDist (blk i) b ≤ rad)
    have hcs : (∑ b ∈ S, fderiv ℝ (torSmooth R_sm h b) x (dir i a) *
          partialPartitionProb (labelProb ψ B ζ l r) F m b P_part) ^ 2 ≤
        (S.card : ℝ) * ∑ b ∈ S, (fderiv ℝ (torSmooth R_sm h b) x (dir i a) *
          partialPartitionProb (labelProb ψ B ζ l r) F m b P_part) ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
        (fun b => fderiv ℝ (torSmooth R_sm h b) x (dir i a) *
          partialPartitionProb (labelProb ψ B ζ l r) F m b P_part)
    have hScard : (S.card : ℝ) ≤ ((2 * rad + 1 : ℕ) : ℝ) ^ d := by exact_mod_cast hball_card rad (blk i)
    refine hcs.trans ?_
    calc (S.card : ℝ) * ∑ b ∈ S, (fderiv ℝ (torSmooth R_sm h b) x (dir i a) *
            partialPartitionProb (labelProb ψ B ζ l r) F m b P_part) ^ 2
        ≤ ((2 * rad + 1 : ℕ) : ℝ) ^ d * ∑ b ∈ S, G_sm ^ 2 *
            partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 := by
          refine mul_le_mul hScard (Finset.sum_le_sum fun b _ => ?_)
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (torSmooth_fderiv_le hR hh h2R hKb b x i a) 2
      _ = ((2 * rad + 1 : ℕ) : ℝ) ^ d * G_sm ^ 2 *
            ∑ b ∈ S, partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 := by
          rw [← Finset.mul_sum, mul_assoc]
  -- Count particles i with torDist (blk i) b ≤ rad for a fixed b
  have hpart_count (b : Block d ν) :
      ((Finset.univ.filter fun i : Fin n => torDist (blk i) b ≤ rad).card : ℝ) ≤
        (5 * ((d : ℝ) + 3)) ^ d * R_sm ^ d := by
    let Bnear := Finset.univ.filter fun c : Block d ν => torDist b c ≤ rad
    have hsub : (Finset.univ.filter fun i : Fin n => torDist (blk i) b ≤ rad) ⊆
        Bnear.biUnion fun c => occupants h (torLift c) x := by
      intro i hi
      have hd1 : torDist b (blk i) ≤ rad := by
        rw [torDist_symm]; exact (Finset.mem_filter.mp hi).2
      exact Finset.mem_biUnion.mpr ⟨blk i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩,
        mem_selected.mpr (hblk_mem i)⟩
    have hocc (c : Block d ν) : ((occupants h (torLift c) x).card : ℝ) ≤ cellCount d h :=
      card_le_cellCount hx _ (fun a => h * ((torLift c a : ℤ) : ℝ)) hh0.le fun i hi a => by
        have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
    have hrad_le : (2 * (rad : ℝ) + 1) ≤ 5 * (R_sm / h) := by
      have hceil : (⌈R_sm / h⌉₊ : ℝ) < R_sm / h + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : 2 ≤ R_sm / h := (le_div_iff₀ hh0).mpr hR
      have hrad_eq : (rad : ℝ) = (⌈R_sm / h⌉₊ : ℝ) + 1 := by simp [rad]
      linarith
    calc ((Finset.univ.filter fun i : Fin n => torDist (blk i) b ≤ rad).card : ℝ)
        ≤ ((Bnear.biUnion fun c => occupants h (torLift c) x).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ c ∈ Bnear, ((occupants h (torLift c) x).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ Bnear, cellCount d h := Finset.sum_le_sum fun c _ => hocc c
      _ = (Bnear.card : ℝ) * cellCount d h := by simp
      _ ≤ ((2 * (rad : ℝ) + 1) ^ d) * cellCount d h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hball_card rad b) (cellCount_nonneg hh0.le)
      _ ≤ (5 * (R_sm / h)) ^ d * (((d : ℝ) + 3) * h) ^ d := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) hrad_le d) ?_
            (cellCount_nonneg hh0.le) (by positivity)
          unfold cellCount; exact pow_le_pow_left₀ (by positivity) (by nlinarith) d
      _ = (5 * ((d : ℝ) + 3)) ^ d * R_sm ^ d := by
          rw [← mul_pow, show 5 * (R_sm / h) * (((d : ℝ) + 3) * h) = 5 * ((d : ℝ) + 3) * R_sm by
            field_simp [hh0.ne'], mul_pow]
  -- Apply Measurement.measurement_cost_labels + partition_influence!
  have hmc := measurement_cost_labels hψ hζ hB hKψ l r F
    (fun b lbl => ∃ c ∈ torVisWall lbl R_w N, torDist b c ≤ R_w + 1)
    (partition_influence hd hRw hν) m
  -- Sum eventProb over b ≤ (2*R_w + 3)^d * E_lbl[|Γ|]
  have hevent_sum : ∑ b : Block d ν, eventProb (labelProb ψ B ζ l r) m
        (fun lbl => ∃ c ∈ torVisWall lbl R_w N, torDist b c ≤ R_w + 1) ≤
      (2 * (R_w : ℝ) + 3) ^ d * ∑ lbl : Block d ν → Fin 3,
        familyProb (labelProb ψ B ζ l r) m lbl * ((torVisWall lbl R_w N).card : ℝ) := by
    have hrew : ∀ b : Block d ν,
        eventProb (labelProb ψ B ζ l r) m
          (fun lbl => ∃ c ∈ torVisWall lbl R_w N, torDist b c ≤ R_w + 1) =
        ∑ lbl : Block d ν → Fin 3, familyProb (labelProb ψ B ζ l r) m lbl *
          (if ∃ c ∈ torVisWall lbl R_w N, torDist b c ≤ R_w + 1 then (1 : ℝ) else 0) := fun b => by
      unfold eventProb
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun lbl _ => ?_
      by_cases hlbl : ∃ c ∈ torVisWall lbl R_w N, torDist b c ≤ R_w + 1
      · rw [ite_eq_left hlbl, ite_eq_left hlbl, mul_one]
      · rw [ite_eq_right hlbl, ite_eq_right hlbl, mul_zero]
    simp_rw [hrew]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun lbl _ => ?_
    rw [← Finset.mul_sum]
    have hfp : 0 ≤ familyProb (labelProb ψ B ζ l r) m lbl :=
      Finset.prod_nonneg fun _ _ => (hp_pos _ _).le
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hfp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : (Finset.univ.filter fun b : Block d ν =>
        ∃ c ∈ torVisWall lbl R_w N, torDist b c ≤ R_w + 1) ⊆
        (torVisWall lbl R_w N).biUnion fun c =>
          Finset.univ.filter fun b : Block d ν => torDist c b ≤ R_w + 1 := by
      intro b hb
      obtain ⟨c, hc, hd1⟩ := (Finset.mem_filter.mp hb).2
      exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_univ b, by rwa [torDist_symm]⟩⟩
    have hnat : (Finset.univ.filter fun b : Block d ν =>
        ∃ c ∈ torVisWall lbl R_w N, torDist b c ≤ R_w + 1).card ≤
        (2 * (R_w + 1) + 1) ^ d * (torVisWall lbl R_w N).card := by
      calc _ ≤ ((torVisWall lbl R_w N).biUnion fun c =>
              Finset.univ.filter fun b : Block d ν => torDist c b ≤ R_w + 1).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ c ∈ torVisWall lbl R_w N,
              (Finset.univ.filter fun b : Block d ν => torDist c b ≤ R_w + 1).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ torVisWall lbl R_w N, (2 * (R_w + 1) + 1) ^ d :=
            Finset.sum_le_sum fun c _ => hball_card (R_w + 1) c
        _ = (2 * (R_w + 1) + 1) ^ d * (torVisWall lbl R_w N).card := by simp [mul_comm]
    have hcast : ((Finset.univ.filter fun b : Block d ν =>
        ∃ c ∈ torVisWall lbl R_w N, torDist b c ≤ R_w + 1).card : ℝ) ≤
        ((2 * (R_w + 1) + 1 : ℕ) : ℝ) ^ d * ((torVisWall lbl R_w N).card : ℝ) := by exact_mod_cast hnat
    refine hcast.trans (le_of_eq ?_)
    congr 1; push_cast; ring
  -- Combine all sums!
  have hP_nn (P_part : TorPartition d ν) : 0 ≤ partitionProb (labelProb ψ B ζ l r) F m P_part :=
    Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => (hp_pos _ _).le
  have hrad_le : ((2 * rad + 1 : ℕ) : ℝ) ≤ 5 * (R_sm / h) := by
    have hceil : (⌈R_sm / h⌉₊ : ℝ) < R_sm / h + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 ≤ R_sm / h := (le_div_iff₀ hh0).mpr hR
    have hrad_eq : (rad : ℝ) = (⌈R_sm / h⌉₊ : ℝ) + 1 := by simp [rad]
    push_cast; linarith
  calc ∑ i : Fin n, ∑ a : Fin d, ∑ P_part : TorPartition d ν,
          fderiv ℝ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) x (dir i a) ^ 2 /
            (4 * torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part x)
      ≤ ∑ i : Fin n, ∑ _a : Fin d, ∑ P_part : TorPartition d ν,
          (((2 * rad + 1 : ℕ) : ℝ) ^ d * G_sm ^ 2 / 4) *
            ∑ b ∈ Finset.univ.filter (fun b : Block d ν => torDist (blk i) b ≤ rad),
              partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 /
                partitionProb (labelProb ψ B ζ l r) F m P_part := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun P_part _ => ?_
        change fderiv ℝ (torPartProb (n := n) hd ψ B ζ l r R_sm h hRw N cutD P_part) x (dir i a) ^ 2 /
            (4 * partitionProb (labelProb ψ B ζ l r) F m P_part) ≤ _
        have h1 := div_le_div_of_nonneg_right (hchain i a P_part)
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (hP_nn P_part))
        refine h1.trans (le_of_eq ?_)
        rw [mul_div_assoc, Finset.sum_div, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = (d : ℝ) * (((2 * rad + 1 : ℕ) : ℝ) ^ d * G_sm ^ 2 / 4) *
          ∑ b : Block d ν,
            ((Finset.univ.filter fun i : Fin n => torDist (blk i) b ≤ rad).card : ℝ) *
              ∑ P_part : TorPartition d ν,
                partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 /
                  partitionProb (labelProb ψ B ζ l r) F m P_part := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← Finset.mul_sum]
        rw [← mul_assoc]
        congr 1
        have hswap1 : ∀ i : Fin n,
            ∑ P_part : TorPartition d ν, ∑ b ∈ Finset.univ.filter (fun b : Block d ν => torDist (blk i) b ≤ rad),
              partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 /
                partitionProb (labelProb ψ B ζ l r) F m P_part =
            ∑ b : Block d ν, if torDist (blk i) b ≤ rad then
              ∑ P_part : TorPartition d ν, partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 /
                partitionProb (labelProb ψ B ζ l r) F m P_part else 0 := fun i => by
          rw [Finset.sum_comm, ← Finset.sum_filter]
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * ((5 * (R_sm / h)) ^ d * G_sm ^ 2 / 4) *
          ((5 * ((d : ℝ) + 3)) ^ d * R_sm ^ d) *
          ∑ b : Block d ν, ∑ P_part : TorPartition d ν,
            partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 /
              partitionProb (labelProb ψ B ζ l r) F m P_part := by
        have hsum_le : ∑ b : Block d ν,
              ((Finset.univ.filter fun i : Fin n => torDist (blk i) b ≤ rad).card : ℝ) *
                ∑ P_part : TorPartition d ν,
                  partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 /
                    partitionProb (labelProb ψ B ζ l r) F m P_part ≤
            ((5 * ((d : ℝ) + 3)) ^ d * R_sm ^ d) *
              ∑ b : Block d ν, ∑ P_part : TorPartition d ν,
                partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 /
                  partitionProb (labelProb ψ B ζ l r) F m P_part := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hpart_count b)
            (Finset.sum_nonneg fun P_part _ => div_nonneg (sq_nonneg _) (hP_nn P_part))
        have hfac : (d : ℝ) * (((2 * rad + 1 : ℕ) : ℝ) ^ d * G_sm ^ 2 / 4) ≤
            (d : ℝ) * ((5 * (R_sm / h)) ^ d * G_sm ^ 2 / 4) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hrad_le d) (sq_nonneg _))
            (by norm_num)) (Nat.cast_nonneg d)
        calc _ ≤ (d : ℝ) * ((5 * (R_sm / h)) ^ d * G_sm ^ 2 / 4) *
              (((5 * ((d : ℝ) + 3)) ^ d * R_sm ^ d) *
                ∑ b : Block d ν, ∑ P_part : TorPartition d ν,
                  partialPartitionProb (labelProb ψ B ζ l r) F m b P_part ^ 2 /
                    partitionProb (labelProb ψ B ζ l r) F m P_part) :=
              mul_le_mul hfac hsum_le (Finset.sum_nonneg fun b _ => mul_nonneg (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun P_part _ => div_nonneg (sq_nonneg _) (hP_nn P_part))) (by positivity)
          _ = _ := by ring
    _ ≤ (d : ℝ) * ((5 * (R_sm / h)) ^ d * G_sm ^ 2 / 4) *
          ((5 * ((d : ℝ) + 3)) ^ d * R_sm ^ d) *
          (128 * (Kψ / ζ) ^ 2 * B ^ 2 *
            ((2 * (R_w : ℝ) + 3) ^ d * ∑ lbl : Block d ν → Fin 3,
              familyProb (labelProb ψ B ζ l r) m lbl * ((torVisWall lbl R_w N).card : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (hmc.trans (mul_le_mul_of_nonneg_left hevent_sum (by positivity)))
          (by unfold G_sm; positivity)
    _ = 32 * (d : ℝ) * ((radiusSet d 1).card : ℝ) ^ 2 * (4 : ℝ) ^ (2 * d) *
          (5 * (R_sm / h)) ^ d * (5 * ((d : ℝ) + 3)) ^ d * (2 * (R_w : ℝ) + 3) ^ d *
          (Kψ / ζ) ^ 2 * Kb ^ 2 * (B ^ 2 / R_sm ^ (d + 2)) *
          ∑ lbl : Block d ν → Fin 3,
            familyProb (labelProb ψ B ζ l r) m lbl * ((torVisWall lbl R_w N).card : ℝ) := by
        unfold G_sm
        have h4 : ((4 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm]
        have hRpow : (R_sm ^ (d + 1)) ^ 2 = R_sm ^ d * R_sm ^ (d + 2) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [div_pow, mul_pow, mul_pow, h4, hRpow]
        field_simp [hR0.ne']
        ring

end QuantumVDW.TwoPhase
