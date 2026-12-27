module

public import Mathlib.Analysis.Matrix.Spectrum
public import QuantumVDW.TorusSystem
public import QuantumVDW.ModeState

/-!
# Explicit Measured Canonical States and Proposition 4.2(a)
## version 0.10 — 20261227.

For any finite-rank canonical state `u` on `cube d (ν * h)` and any smooth symmetric
partition of unity `Q : Z → Position d n → ℝ`, constructs the exact normalized
post-measurement state `ω_z : Canonical g (cube d (ν * h)) n` for each outcome `z`
with `0 < measProb u Q z` by diagonalizing the finite Hermitian positive-semidefinite
Gram matrix `M(z)_{ij} = √(p_i p_j) ⟨χ_z ψ_i, χ_z ψ_j⟩`.

Proves:
1. Exact pointwise a.e. density and gradient identities linking `ω_z` to `measMean`
   and `measKin`.
2. **Proposition 4.2(a)** (measurement entropy inequality):
   `∑ i, negMulLog (u.p i) ≤ ∑ z, negMulLog (measProb u Q z) + ∑ z, measProb u Q z * S(ω_z)`
   unconditionally from Bessel's inequality and concavity of `Real.negMulLog`.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate Matrix
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus GridCut Truncate Slice _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Finite linear combinations of `Wave`s -/

/-- Finite complex linear combination of `Wave d n m` functions. -/
def waveLinComb {ι : Type*} [Fintype ι] {m : ℕ} (c : ι → ℂ) (φ : ι → Wave d n m) :
    Wave d n m where
  val σ y := ∑ i, c i * (φ i).val σ y
  grad σ j a y := ∑ i, c i * (φ i).grad σ j a y
  square σ := by
    classical
    have h : ∀ s : Finset ι, MemLp (fun y => ∑ i ∈ s, c i * (φ i).val σ y) 2 volume := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have heq : (fun y => ∑ i ∈ insert a s, c i * (φ i).val σ y) =
            (fun y => c a * (φ a).val σ y) + (fun y => ∑ i ∈ s, c i * (φ i).val σ y) := by
          funext y; simp [Finset.sum_insert ha]
        rw [heq]; exact ((φ a).square σ).const_mul (c a) |>.add ih
    exact h Finset.univ
  gradSquare σ j a := by
    classical
    have h : ∀ s : Finset ι, MemLp (fun y => ∑ i ∈ s, c i * (φ i).grad σ j a y) 2 volume := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert k s hk ih =>
        have heq : (fun y => ∑ i ∈ insert k s, c i * (φ i).grad σ j a y) =
            (fun y => c k * (φ k).grad σ j a y) + (fun y => ∑ i ∈ s, c i * (φ i).grad σ j a y) := by
          funext y; simp [Finset.sum_insert hk]
        rw [heq]; exact ((φ k).gradSquare σ j a).const_mul (c k) |>.add ih
    exact h Finset.univ
  weak σ j a u hu hcs := by
    have hu_mem : MemLp (fun y : Position d n => (u y : ℂ)) 2 volume :=
      (Complex.continuous_ofReal.comp hu.continuous).memLp_of_hasCompactSupport
        (p := 2) (hcs.comp_left Complex.ofReal_zero) (μ := volume)
    have hdu_cont : Continuous (fun y : Position d n => (↑(fderiv ℝ u y (Pi.single j (Pi.single a 1))) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hu.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hdu_cs : HasCompactSupport (fun y : Position d n => (↑(fderiv ℝ u y (Pi.single j (Pi.single a 1))) : ℂ)) := by
      let evCLM : (Position d n →L[ℝ] ℝ) → ℂ := fun L => (L (Pi.single j (Pi.single a 1)) : ℂ)
      have hev0 : evCLM 0 = 0 := by simp [evCLM]
      exact (hcs.fderiv ℝ).comp_left hev0
    have hdu_mem : MemLp (fun y : Position d n => (↑(fderiv ℝ u y (Pi.single j (Pi.single a 1))) : ℂ)) 2 volume :=
      hdu_cont.memLp_of_hasCompactSupport hdu_cs
    have hL : ∫ y, (∑ i, c i * (φ i).grad σ j a y) * (u y : ℂ) =
        ∑ i, c i * ∫ y, (φ i).grad σ j a y * (u y : ℂ) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      have hintL (i : ι) : Integrable (fun y => c i * ((φ i).grad σ j a y * (u y : ℂ))) :=
        (((φ i).gradSquare σ j a).integrable_mul hu_mem).const_mul (c i)
      rw [integral_finsetSum Finset.univ fun i _ => hintL i]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have hR : ∫ y, (∑ i, c i * (φ i).val σ y) * (↑(fderiv ℝ u y (Pi.single j (Pi.single a 1))) : ℂ) =
        ∑ i, c i * ∫ y, (φ i).val σ y * (↑(fderiv ℝ u y (Pi.single j (Pi.single a 1))) : ℂ) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      have hintR (i : ι) :
          Integrable (fun y => c i * ((φ i).val σ y * (↑(fderiv ℝ u y (Pi.single j (Pi.single a 1))) : ℂ))) :=
        (((φ i).square σ).integrable_mul hdu_mem).const_mul (c i)
      rw [integral_finsetSum Finset.univ fun i _ => hintR i]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    rw [hL, hR, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(φ i).weak σ j a u hu hcs, mul_neg]

lemma waveLinComb_overlap {ι : Type*} [Fintype ι] {m : ℕ}
    (c₁ c₂ : ι → ℂ) (φ : ι → Wave d n m) :
    (waveLinComb c₁ φ).overlap (waveLinComb c₂ φ) =
      ∑ i, ∑ j, conj (c₁ i) * c₂ j * (φ i).overlap (φ j) := by
  unfold Wave.overlap waveLinComb
  simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have hint (σ) (i j : ι) :
      Integrable (fun y => conj (c₁ i) * conj ((φ i).val σ y) * (c₂ j * (φ j).val σ y)) := by
    have heq : (fun y => conj (c₁ i) * conj ((φ i).val σ y) * (c₂ j * (φ j).val σ y)) =
        fun y => (conj (c₁ i) * c₂ j) * (conj ((φ i).val σ y) * (φ j).val σ y) := by funext y; ring
    rw [heq]; exact (((φ i).square σ).star.integrable_mul ((φ j).square σ)).const_mul _
  have hσ (σ) :
      ∫ y, (∑ i, ∑ j, conj (c₁ i) * conj ((φ i).val σ y) * (c₂ j * (φ j).val σ y)) =
      ∑ i, ∑ j, conj (c₁ i) * c₂ j * ∫ y, conj ((φ i).val σ y) * (φ j).val σ y := by
    rw [integral_finsetSum Finset.univ fun i _ => integrable_finsetSum Finset.univ fun j _ => hint σ i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum Finset.univ fun j _ => hint σ i j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y => by ring)
  simp_rw [hσ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma overlap_waveLinComb {ι : Type*} [Fintype ι] {m : ℕ}
    (ψ : Wave d n m) (c : ι → ℂ) (φ : ι → Wave d n m) :
    ψ.overlap (waveLinComb c φ) = ∑ j, c j * ψ.overlap (φ j) := by
  unfold Wave.overlap waveLinComb
  simp_rw [Finset.mul_sum]
  have hint (σ) (j : ι) : Integrable (fun y => conj (ψ.val σ y) * (c j * (φ j).val σ y)) := by
    have heq : (fun y => conj (ψ.val σ y) * (c j * (φ j).val σ y)) =
        fun y => c j * (conj (ψ.val σ y) * (φ j).val σ y) := by funext y; ring
    rw [heq]; exact ((ψ.square σ).star.integrable_mul ((φ j).square σ)).const_mul _
  have hσ (σ) : ∫ y, (∑ j, conj (ψ.val σ y) * (c j * (φ j).val σ y)) =
      ∑ j, c j * ∫ y, conj (ψ.val σ y) * (φ j).val σ y := by
    rw [integral_finsetSum Finset.univ fun j _ => hint σ j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y => by ring)
  simp_rw [hσ]
  rw [Finset.sum_comm]

lemma overlap_conj_symm {m : ℕ} (ψ χ : Wave d n m) :
    conj (ψ.overlap χ) = χ.overlap ψ := by
  unfold Wave.overlap
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_conj]
  refine integral_congr_ae (.of_forall fun y => by simp [mul_comm])

lemma waveLinComb_mass_eq_re_overlap {ι : Type*} [Fintype ι] {m : ℕ}
    (c : ι → ℂ) (φ : ι → Wave d n m) :
    ((waveLinComb c φ).mass : ℂ) = (waveLinComb c φ).overlap (waveLinComb c φ) :=
  (Canonical.self_overlap (waveLinComb c φ)).symm

/-- Scale a `Wave` by a real constant. -/
def waveScale {m : ℕ} (r : ℝ) (ψ : Wave d n m) : Wave d n m :=
  waveLinComb (fun _ : Unit => (r : ℂ)) (fun _ => ψ)

lemma waveScale_val {m : ℕ} (r : ℝ) (ψ : Wave d n m) (σ y) :
    (waveScale r ψ).val σ y = (r : ℂ) * ψ.val σ y := by
  simp [waveScale, waveLinComb]

lemma waveScale_grad {m : ℕ} (r : ℝ) (ψ : Wave d n m) (σ j a y) :
    (waveScale r ψ).grad σ j a y = (r : ℂ) * ψ.grad σ j a y := by
  simp [waveScale, waveLinComb]

lemma waveScale_overlap {m : ℕ} (r₁ r₂ : ℝ) (ψ₁ ψ₂ : Wave d n m) :
    (waveScale r₁ ψ₁).overlap (waveScale r₂ ψ₂) = ((r₁ * r₂ : ℝ) : ℂ) * ψ₁.overlap ψ₂ := by
  unfold Wave.overlap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [waveScale_val, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

lemma overlap_waveScale {m : ℕ} (r : ℝ) (ψ₁ ψ₂ : Wave d n m) :
    ψ₁.overlap (waveScale r ψ₂) = (r : ℂ) * ψ₁.overlap ψ₂ := by
  unfold Wave.overlap
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [waveScale_val]; ring

/-! ## Explicit measured `Canonical` state & Proposition 4.2(a) -/

/-- Exact construction of the post-measurement `Canonical` state `ω_z` for each outcome `z`
with `0 < measProb u Q z`, together with pointwise a.e. density/gradient identities and
**Proposition 4.2(a)** (`ent_measure`). -/
theorem exists_measured_canonical [NeZero ν] {g : Gas d} {h D : ℝ}
    (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    {Z : Type} [Fintype Z] [DecidableEq Z]
    (Q : Z → Position d n → ℝ) (hD : 0 ≤ D) (hQ : ∀ z, Outcome (Q z) D)
    (hQsum : ∀ y, ∑ z, Q z y = 1)
    (hQsym : ∀ z (π : Equiv.Perm (Fin n)) y, Q z (y ∘ π) = Q z y) :
    ∃ (ω : ∀ z : Z, 0 < measProb u Q z → Canonical g (cube d ((ν : ℝ) * h)) n),
      (∀ z (hz : 0 < measProb u Q z) (σ : Fin (g.spin ^ n)),
        ∀ᵐ y : Position d n,
          ∑ r, (ω z hz).p r * ‖((ω z hz).wave r).val σ y‖ ^ 2 =
            (measProb u Q z)⁻¹ * ∑ i, u.p i * (Q z y * ‖(u.wave i).val σ y‖ ^ 2)) ∧
      (∀ z (hz : 0 < measProb u Q z) (σ : Fin (g.spin ^ n)) (j : Fin n) (a : Fin d),
        ∀ᵐ y : Position d n,
          ∑ r, (ω z hz).p r * ‖((ω z hz).wave r).grad σ j a y‖ ^ 2 =
            (measProb u Q z)⁻¹ * ∑ i, u.p i *
              ‖(Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).grad σ j a y‖ ^ 2) ∧
      (∑ i, Real.negMulLog (u.p i) ≤
        ∑ z, Real.negMulLog (measProb u Q z) +
        ∑ z, if hz : 0 < measProb u Q z then
          measProb u Q z * ∑ r, Real.negMulLog ((ω z hz).p r) else 0) := by
  classical
  let I := u.Index
  let ψ : Z → I → Sector g n := fun z i => Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)
  -- Partition of unity of squared amplitudes √(Q z)
  have hsq : ∀ y, ∑ z : Z, Real.sqrt (Q z y) ^ 2 = 1 := fun y => by
    simp_rw [Real.sq_sqrt ((hQ _).nonneg y)]; exact hQsum y
  have hoverlap_sum (i j : I) :
      ∑ z : Z, (ψ z i).overlap (ψ z j) = (u.wave i).overlap (u.wave j) :=
    Kac.overlap_sum (fun z => (hQ z).multiplier hD) hsq (u.wave i) (u.wave j)
  have hprob_eq (z : Z) : measProb u Q z = ∑ i : I, u.p i * (ψ z i).mass := by
    unfold measProb Slice.meanPotential Wave.mass
    refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
      integral_congr_ae (.of_forall fun y => by
        simp only [ψ, Truncate.mulSmooth, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt ((hQ z).nonneg y)]))
  have hprob_nn (z : Z) : 0 ≤ measProb u Q z := by
    rw [hprob_eq z]; exact Finset.sum_nonneg fun i _ => mul_nonneg (u.nonneg i) (Localization.mass_nonneg _)
  -- Unnormalized Gram matrix M z : Matrix I I ℂ
  let M (z : Z) : Matrix I I ℂ :=
    Matrix.of fun i j => ((Real.sqrt (u.p i) * Real.sqrt (u.p j) : ℝ) : ℂ) * (ψ z i).overlap (ψ z j)
  have hM_herm (z : Z) : (M z).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Complex.star_def, M, Matrix.of_apply, map_mul,
      Complex.conj_ofReal, Complex.ofReal_mul, overlap_conj_symm]
    ring
  -- Quadratic form identity: vᴴ (M z) v = ‖waveLinComb (v * √p) (ψ z)‖²
  have hM_quad (z : Z) (v : I → ℂ) :
      dotProduct (star v) ((M z) *ᵥ v) =
        ((waveLinComb (fun i => v i * (Real.sqrt (u.p i) : ℂ)) (ψ z)).mass : ℂ) := by
    rw [waveLinComb_mass_eq_re_overlap, waveLinComb_overlap]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum, M, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  -- Spectral data of M z
  let ev (z : Z) : I → ℝ := (hM_herm z).eigenvalues
  let U (z : Z) : Matrix I I ℂ := (hM_herm z).eigenvectorUnitary
  let Φ (z : Z) (r : I) : Sector g n :=
    waveLinComb (fun i => U z i r * (Real.sqrt (u.p i) : ℂ)) (ψ z)
  have hev_eq_mass (z : Z) (r : I) : ev z r = (Φ z r).mass := by
    have h1 := (hM_herm z).eigenvalues_eq r
    have h2 : dotProduct (star ⇑((hM_herm z).eigenvectorBasis r))
        ((M z) *ᵥ ⇑((hM_herm z).eigenvectorBasis r)) = ((Φ z r).mass : ℂ) := by
      simpa only [Φ, U, Matrix.IsHermitian.eigenvectorUnitary_apply] using
        hM_quad z ⇑((hM_herm z).eigenvectorBasis r)
    rw [h2] at h1
    simpa [ev] using h1
  have hev_nn (z : Z) (r : I) : 0 ≤ ev z r := by
    rw [hev_eq_mass z r]; exact Localization.mass_nonneg _
  have hΦ_overlap (z : Z) (r s : I) :
      (Φ z r).overlap (Φ z s) = if r = s then (ev z r : ℂ) else 0 := by
    rw [waveLinComb_overlap]
    have h1 : ∑ i, ∑ j, conj (U z i r * (Real.sqrt (u.p i) : ℂ)) *
          (U z j s * (Real.sqrt (u.p j) : ℂ)) * (ψ z i).overlap (ψ z j) =
        dotProduct (star ⇑((hM_herm z).eigenvectorBasis r))
          ((M z) *ᵥ ⇑((hM_herm z).eigenvectorBasis s)) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, Finset.mul_sum, M,
        Matrix.of_apply, U, Matrix.IsHermitian.eigenvectorUnitary_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    rw [h1, (hM_herm z).mulVec_eigenvectorBasis s, dotProduct_smul,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    have h2 : dotProduct (star ⇑((hM_herm z).eigenvectorBasis r)) ⇑((hM_herm z).eigenvectorBasis s) =
        if r = s then 1 else 0 := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
      have horth := (hM_herm z).eigenvectorBasis.orthonormal
      by_cases hrs : r = s
      · subst hrs; rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, horth.1 r]; simp
      · rw [ite_eq_right hrs, horth.2 hrs]
    rw [h2]; split_ifs with hrs
    · subst hrs; simp [ev]
    · simp
  have hev_sum (z : Z) : ∑ r : I, ev z r = measProb u Q z := by
    have htr : ((∑ r : I, ev z r : ℝ) : ℂ) = (M z).trace := by
      have hspec := (hM_herm z).spectral_theorem
      have h1 : (M z).trace = (Matrix.diagonal (RCLike.ofReal ∘ ev z)).trace := by
        conv_lhs => rw [hspec]
        rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          Unitary.coe_star_mul_self, Matrix.one_mul]
      rw [h1, Matrix.trace_diagonal]
      simp [ev]
    have htrM : (M z).trace = ((measProb u Q z : ℝ) : ℂ) := by
      rw [hprob_eq z, Matrix.trace, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ((Real.sqrt (u.p i) * Real.sqrt (u.p i) : ℝ) : ℂ) * (ψ z i).overlap (ψ z i) =
        ((u.p i * (ψ z i).mass : ℝ) : ℂ)
      rw [Real.mul_self_sqrt (u.nonneg i), Canonical.self_overlap, Complex.ofReal_mul]
    exact Complex.ofReal_injective (htr.trans htrM)
  -- Unitarity of U z: ∑ r, U z j r * conj (U z i r) = δ_{j, i}
  have hU_row_orth (z : Z) (i j : I) :
      ∑ r : I, U z j r * conj (U z i r) = if j = i then 1 else 0 := by
    have h1 := congrFun (congrFun (Unitary.coe_mul_star_self (hM_herm z).eigenvectorUnitary) j) i
    simpa only [Matrix.mul_apply, Unitary.coe_star, Matrix.star_apply, Complex.star_def,
      Matrix.one_apply, U] using h1
  -- Helper: restricting a sum over {r : I // 0 < ev z r} to all of I when f vanishes on ev = 0
  have hsum_pos_eq (z : Z) (f : I → ℝ) (hf0 : ∀ r : I, ev z r = 0 → f r = 0) :
      ∑ r : {r : I // 0 < ev z r}, f r.val = ∑ r : I, f r := by
    have h1 : ∑ r : {r : I // 0 < ev z r}, f r.val =
        ∑ r ∈ Finset.univ.filter (fun r : I => 0 < ev z r), f r := by
      simpa using (Finset.sum_subtype (Finset.univ.filter fun r : I => 0 < ev z r)
        (fun _ => by simp) f).symm
    rw [h1]
    refine Finset.sum_subset (Finset.subset_univ _) fun r _ hnot => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    exact hf0 r (le_antisymm hnot (hev_nn z r))
  -- Normalization & symmetry of Φ z r when ev z r > 0
  have hΦ_supp (z : Z) (r : I) (σ) :
      ∀ᵐ y, (Φ z r).val σ y ≠ 0 → separated y ∧ ∀ j, y j ∈ cube d ((ν : ℝ) * h) := by
    have hall : ∀ᵐ y, ∀ i : I, (u.wave i).val σ y ≠ 0 → separated y ∧ ∀ j, y j ∈ cube d ((ν : ℝ) * h) :=
      ae_all_iff.mpr fun i => (u.unit i).2.1 σ
    filter_upwards [hall] with y hy hne
    have hex : ∃ i : I, U z i r * (Real.sqrt (u.p i) : ℂ) * (ψ z i).val σ y ≠ 0 := by
      by_contra! h0; apply hne
      change ∑ i : I, U z i r * (Real.sqrt (u.p i) : ℂ) * (ψ z i).val σ y = 0
      exact Finset.sum_eq_zero fun i _ => h0 i
    obtain ⟨i, hi⟩ := hex
    have hwi : (u.wave i).val σ y ≠ 0 := by
      intro h0; apply hi; simp [ψ, Truncate.mulSmooth, h0]
    exact hy i hwi
  have hΦ_symm (z : Z) (r : I) (π : Equiv.Perm (Fin n)) (σ : Spins g.spin n) :
      ∀ᵐ y, (Φ z r).val (spinIndex g n (σ ∘ π)) (y ∘ π) =
        g.statistics.character π * (Φ z r).val (spinIndex g n σ) y := by
    have hall : ∀ᵐ y, ∀ i : I,
        (u.wave i).val (spinIndex g n (σ ∘ π)) (y ∘ π) =
          g.statistics.character π * (u.wave i).val (spinIndex g n σ) y :=
      ae_all_iff.mpr fun i => (u.unit i).2.2 π σ
    filter_upwards [hall] with y hy
    simp only [Φ, waveLinComb, ψ, Truncate.mulSmooth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hQsym z π y, hy i]; ring
  -- Construct ω z hz for 0 < measProb u Q z
  let ω (z : Z) (hz : 0 < measProb u Q z) : Canonical g (cube d ((ν : ℝ) * h)) n :=
    { Index := {r : I // 0 < ev z r}
      finite := inferInstance
      wave := fun r => waveScale (Real.sqrt (ev z r.val))⁻¹ (Φ z r.val)
      p := fun r => ev z r.val / measProb u Q z
      unit := fun r => by
        have hrp : 0 < ev z r.val := r.property
        refine ⟨?_, fun σ => ?_, fun π σ => ?_⟩
        · have h1 := waveScale_overlap (Real.sqrt (ev z r.val))⁻¹ (Real.sqrt (ev z r.val))⁻¹ (Φ z r.val) (Φ z r.val)
          rw [Canonical.self_overlap, hΦ_overlap, ite_eq_left rfl] at h1
          have h2 : (((Real.sqrt (ev z r.val))⁻¹ * (Real.sqrt (ev z r.val))⁻¹ : ℝ) : ℂ) * (ev z r.val : ℂ) = 1 := by
            rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hrp.le, inv_mul_cancel₀ hrp.ne', Complex.ofReal_one]
          exact Complex.ofReal_injective (h1.trans h2)
        · filter_upwards [hΦ_supp z r.val σ] with y hy hne
          apply hy; intro h0; apply hne; simp [waveScale_val, h0]
        · filter_upwards [hΦ_symm z r.val π σ] with y hy
          simp only [waveScale_val, hy]; ring
      orth := fun r₁ r₂ hne => by
        have h1 : r₁.val ≠ r₂.val := fun h => hne (Subtype.ext h)
        rw [waveScale_overlap, hΦ_overlap, ite_eq_right h1, mul_zero]
      nonneg := fun r => div_nonneg r.property.le hz.le
      trace := by
        rw [← Finset.sum_div, hsum_pos_eq z (ev z) (fun _ h => h), hev_sum z, div_self hz.ne'] }
  -- Pointwise norm-squared identity for any family of complex numbers f : I → ℂ:
  -- ∑ r, ‖∑ i, U z i r * f i‖² = ∑ i, ‖f i‖²
  have hunitary_sq (z : Z) (f : I → ℂ) :
      ∑ r : I, ‖∑ i : I, U z i r * f i‖ ^ 2 = ∑ i : I, ‖f i‖ ^ 2 := by
    have hC : ((∑ r : I, ‖∑ i : I, U z i r * f i‖ ^ 2 : ℝ) : ℂ) = ((∑ i : I, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul']
      simp_rw [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      calc ∑ r : I, ∑ i : I, ∑ j : I, conj (U z i r) * conj (f i) * (U z j r * f j)
          = ∑ i : I, ∑ j : I, (∑ r : I, U z j r * conj (U z i r)) * (conj (f i) * f j) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ i : I, ∑ j : I, (if j = i then (1 : ℂ) else 0) * (conj (f i) * f j) := by
            simp_rw [hU_row_orth z]
        _ = ∑ i : I, conj (f i) * f i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right hj, zero_mul]) (by simp)]
            rw [ite_eq_left rfl, one_mul]
    exact Complex.ofReal_injective hC
  -- Null eigenvectors have val = 0 a.e. and grad = 0 a.e.
  have hnull_val (z : Z) (r : I) (h0 : ev z r = 0) (σ : Fin (g.spin ^ n)) :
      ∀ᵐ y, (Φ z r).val σ y = 0 :=
    Localization.val_ae_zero (by rw [← hev_eq_mass z r, h0]) σ
  have hnull_grad (z : Z) (r : I) (h0 : ev z r = 0) (σ : Fin (g.spin ^ n)) (j : Fin n) (a : Fin d) :
      ∀ᵐ y, (Φ z r).grad σ j a y = 0 :=
    Localization.grad_ae_zero (Φ z r) (hnull_val z r h0 σ) j a
  refine ⟨ω, ?_, ?_, ?_⟩
  · -- 1. Pointwise a.e. density identity
    intro z hz σ
    have hall_null : ∀ᵐ y, ∀ r : I, ev z r = 0 → (Φ z r).val σ y = 0 :=
      ae_all_iff.mpr fun r => by
        by_cases h0 : ev z r = 0
        · filter_upwards [hnull_val z r h0 σ] with y hy _; exact hy
        · exact .of_forall fun _ h => absurd h h0
    filter_upwards [hall_null] with y hy
    have hterm (r : {r : I // 0 < ev z r}) :
        (ω z hz).p r * ‖((ω z hz).wave r).val σ y‖ ^ 2 = (measProb u Q z)⁻¹ * ‖(Φ z r.val).val σ y‖ ^ 2 := by
      have hrp : 0 < ev z r.val := r.property
      simp only [ω, waveScale_val, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt hrp.le]
      field_simp [hrp.ne', hz.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [hsum_pos_eq z (fun r => ‖(Φ z r).val σ y‖ ^ 2) (fun r h0 => by simp [hy r h0])]
    have hsq' := hunitary_sq z (fun i => (Real.sqrt (u.p i) : ℂ) * (ψ z i).val σ y)
    have hΦ_eq (r : I) : (Φ z r).val σ y = ∑ i : I, U z i r * ((Real.sqrt (u.p i) : ℂ) * (ψ z i).val σ y) := by
      simp only [Φ, waveLinComb]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hΦ_eq]
    rw [hsq']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ψ, Truncate.mulSmooth, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (u.nonneg i),
      Real.sq_sqrt ((hQ z).nonneg y)]
  · -- 2. Pointwise a.e. gradient identity
    intro z hz σ j a
    have hall_null : ∀ᵐ y, ∀ r : I, ev z r = 0 → (Φ z r).grad σ j a y = 0 :=
      ae_all_iff.mpr fun r => by
        by_cases h0 : ev z r = 0
        · filter_upwards [hnull_grad z r h0 σ j a] with y hy _; exact hy
        · exact .of_forall fun _ h => absurd h h0
    filter_upwards [hall_null] with y hy
    have hterm (r : {r : I // 0 < ev z r}) :
        (ω z hz).p r * ‖((ω z hz).wave r).grad σ j a y‖ ^ 2 =
          (measProb u Q z)⁻¹ * ‖(Φ z r.val).grad σ j a y‖ ^ 2 := by
      have hrp : 0 < ev z r.val := r.property
      simp only [ω, waveScale_grad, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt hrp.le]
      field_simp [hrp.ne', hz.ne']
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [hsum_pos_eq z (fun r => ‖(Φ z r).grad σ j a y‖ ^ 2) (fun r h0 => by simp [hy r h0])]
    have hsq' := hunitary_sq z (fun i => (Real.sqrt (u.p i) : ℂ) * (ψ z i).grad σ j a y)
    have hΦ_eq (r : I) :
        (Φ z r).grad σ j a y = ∑ i : I, U z i r * ((Real.sqrt (u.p i) : ℂ) * (ψ z i).grad σ j a y) := by
      simp only [Φ, waveLinComb]; exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [hΦ_eq]
    rw [hsq']
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (u.nonneg i)]
    rfl
  · -- 3. Proposition 4.2(a): Measurement entropy inequality via Bessel + concaveOn_negMulLog!
    have hrhs_eq :
        ∑ z, Real.negMulLog (measProb u Q z) +
        ∑ z, (if hz : 0 < measProb u Q z then
          measProb u Q z * ∑ r, Real.negMulLog ((ω z hz).p r) else 0) =
        ∑ z : Z, ∑ r : I, Real.negMulLog (ev z r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : 0 < measProb u Q z
      · rw [dite_eq_left hz]
        rw [← hsum_pos_eq z (fun r => Real.negMulLog (ev z r)) (fun r h0 => by rw [h0, Real.negMulLog_zero])]
        have hstep (r : {r : I // 0 < ev z r}) :
            Real.negMulLog (ev z r.val) =
              measProb u Q z * Real.negMulLog ((ω z hz).p r) +
              (ω z hz).p r * Real.negMulLog (measProb u Q z) := by
          have heq : ev z r.val = measProb u Q z * (ω z hz).p r := by
            change ev z r.val = measProb u Q z * (ev z r.val / measProb u Q z)
            field_simp [hz.ne']
          conv_lhs => rw [heq]
          rw [Real.negMulLog_mul]; ring
        have htr_ω : ∑ r : {r : I // 0 < ev z r}, (ω z hz).p r = 1 := (ω z hz).trace
        simp_rw [hstep]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htr_ω, one_mul]
        ring
      · rw [dite_eq_right hz, add_zero]
        have hPz : measProb u Q z = 0 := le_antisymm (not_lt.mp hz) (hprob_nn z)
        have hev0 : ∀ r : I, ev z r = 0 := fun r =>
          (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hev_nn z r').mp (by rw [hev_sum z, hPz]) r (Finset.mem_univ r)
        rw [hPz, Real.negMulLog_zero]
        symm; exact Finset.sum_eq_zero fun r _ => by rw [hev0 r, Real.negMulLog_zero]
    rw [hrhs_eq]
    let Dmat (z : Z) (r i : I) : ℝ :=
      if u.p i = 0 then 0 else (ev z r / u.p i) * ‖U z i r‖ ^ 2
    have hD_nn (z : Z) (r i : I) : 0 ≤ Dmat z r i := by
      unfold Dmat; split_ifs
      · exact le_rfl
      · exact mul_nonneg (div_nonneg (hev_nn z r) (u.nonneg i)) (sq_nonneg _)
    -- Key Bessel inequality: for every z and r with 0 < ev z r, ∑ i, Dmat z r i ≤ 1!
    have hD_row_le (z : Z) (r : I) (hrp : 0 < ev z r) : ∑ i : I, Dmat z r i ≤ 1 := by
      let w_r : Sector g n := waveScale (Real.sqrt (ev z r))⁻¹ (Φ z r)
      have hw_mass : w_r.mass = 1 := by
        have h1 := waveScale_overlap (Real.sqrt (ev z r))⁻¹ (Real.sqrt (ev z r))⁻¹ (Φ z r) (Φ z r)
        rw [Canonical.self_overlap, hΦ_overlap, ite_eq_left rfl] at h1
        have h2 : (((Real.sqrt (ev z r))⁻¹ * (Real.sqrt (ev z r))⁻¹ : ℝ) : ℂ) * (ev z r : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hrp.le, inv_mul_cancel₀ hrp.ne', Complex.ofReal_one]
        exact Complex.ofReal_injective (h1.trans h2)
      let α : I → ℂ := fun i => (ψ z i).overlap w_r
      have hα_norm (i : I) (hip : 0 < u.p i) : ‖α i‖ ^ 2 = Dmat z r i := by
        have hα_eq : (Real.sqrt (u.p i) : ℂ) * α i = (Real.sqrt (ev z r) : ℂ) * U z i r := by
          have h1 : α i = (((Real.sqrt (ev z r))⁻¹ : ℝ) : ℂ) * (ψ z i).overlap (Φ z r) :=
            overlap_waveScale (Real.sqrt (ev z r))⁻¹ (ψ z i) (Φ z r)
          rw [h1, overlap_waveLinComb]
          have hmul : (Real.sqrt (u.p i) : ℂ) * ((((Real.sqrt (ev z r))⁻¹ : ℝ) : ℂ) *
              ∑ j : I, (U z j r * (Real.sqrt (u.p j) : ℂ)) * (ψ z i).overlap (ψ z j)) =
              (((Real.sqrt (ev z r))⁻¹ : ℝ) : ℂ) * ((M z) *ᵥ ⇑((hM_herm z).eigenvectorBasis r)) i := by
            rw [← mul_assoc, mul_comm (Real.sqrt (u.p i) : ℂ), mul_assoc]; congr 1
            rw [Finset.mul_sum]
            simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, U,
              Matrix.IsHermitian.eigenvectorUnitary_apply, Complex.ofReal_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hmul, (hM_herm z).mulVec_eigenvectorBasis r]
          simp only [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul,
            U, Matrix.IsHermitian.eigenvectorUnitary_apply]
          have hsq' : (Real.sqrt (ev z r))⁻¹ * ev z r = Real.sqrt (ev z r) := by
            have hsp : 0 < Real.sqrt (ev z r) := Real.sqrt_pos.mpr hrp
            rw [inv_mul_eq_iff_eq_mul₀ hsp.ne', Real.mul_self_sqrt hrp.le]
          have hsqC : (((Real.sqrt (ev z r))⁻¹ : ℝ) : ℂ) * (ev z r : ℂ) = (Real.sqrt (ev z r) : ℂ) := by
            exact_mod_cast hsq'
          rw [← mul_assoc]
          change (((Real.sqrt (ev z r))⁻¹ : ℝ) : ℂ) * (ev z r : ℂ) * _ = _
          rw [hsqC]
        have hn := congrArg (fun c : ℂ => ‖c‖ ^ 2) hα_eq
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, Real.sq_sqrt hip.le, Real.sq_sqrt hrp.le] at hn
        unfold Dmat; rw [ite_eq_right hip.ne']
        field_simp [hip.ne']; linarith
      have hbessel : ∑ i : I, ‖α i‖ ^ 2 ≤ 1 := by
        let err (z' : Z) : Sector g n :=
          waveLinComb (fun o : Option I => match o with | none => if z' = z then 1 else 0 | some i => -α i)
            (fun o => match o with | none => w_r | some i => ψ z' i)
        have hnn : 0 ≤ ∑ z' : Z, (err z').mass := Finset.sum_nonneg fun z' _ => Localization.mass_nonneg _
        have herr_ov (z' : Z) : ((err z').mass : ℂ) =
            (if z' = z then (1 : ℂ) else 0) -
            (if z' = z then (∑ i : I, conj (α i) * α i + ∑ i : I, conj (α i) * α i) else 0) +
            ∑ i : I, ∑ j : I, conj (α i) * α j * (ψ z' i).overlap (ψ z' j) := by
          rw [waveLinComb_mass_eq_re_overlap, waveLinComb_overlap]
          simp only [Fintype.sum_option, Finset.sum_add_distrib]
          have h00 : conj (if z' = z then (1 : ℂ) else 0) * (if z' = z then (1 : ℂ) else 0) * w_r.overlap w_r =
              if z' = z then 1 else 0 := by
            split_ifs
            · rw [Canonical.self_overlap, hw_mass]; simp
            · simp
          have h01 : ∑ j : I, conj (if z' = z then (1 : ℂ) else 0) * (-α j) * w_r.overlap (ψ z' j) =
              -(if z' = z then ∑ j : I, conj (α j) * α j else 0) := by
            split_ifs with hz'
            · rw [hz', ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← overlap_conj_symm (ψ z j) w_r, map_one]
              change 1 * (-α j) * conj (α j) = -(conj (α j) * α j); ring
            · simp
          have h10 : ∑ i : I, conj (-α i) * (if z' = z then (1 : ℂ) else 0) * (ψ z' i).overlap w_r =
              -(if z' = z then ∑ i : I, conj (α i) * α i else 0) := by
            split_ifs with hz'
            · rw [hz', ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [map_neg, mul_one, neg_mul]; rfl
            · simp
          have h11 : ∑ i : I, ∑ j : I, conj (-α i) * (-α j) * (ψ z' i).overlap (ψ z' j) =
              ∑ i : I, ∑ j : I, conj (α i) * α j * (ψ z' i).overlap (ψ z' j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp
          rw [h00, h01, h10, h11]
          split_ifs <;> ring
        have hsumC : ((∑ z' : Z, (err z').mass : ℝ) : ℂ) = ((1 - ∑ i : I, ‖α i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          simp_rw [herr_ov]
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          have h1 : ∑ z' : Z, (if z' = z then (1 : ℂ) else 0) = 1 := by simp
          have h2 : ∑ z' : Z, (if z' = z then ∑ i : I, conj (α i) * α i + ∑ i : I, conj (α i) * α i else 0) =
              2 * ∑ i : I, conj (α i) * α i := by simp [two_mul]
          have h3 : ∑ z' : Z, ∑ i : I, ∑ j : I, conj (α i) * α j * (ψ z' i).overlap (ψ z' j) =
              ∑ i : I, conj (α i) * α i := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            have hinner (j : I) :
                ∑ z' : Z, conj (α i) * α j * (ψ z' i).overlap (ψ z' j) =
                conj (α i) * α j * (if i = j then 1 else 0) := by
              rw [← Finset.mul_sum, hoverlap_sum i j]
              by_cases hij : i = j
              · subst hij; rw [ite_eq_left rfl, Canonical.self_overlap, (u.unit i).1, Complex.ofReal_one]
              · rw [ite_eq_right hij, u.orth i j hij]
            simp_rw [hinner]
            rw [Finset.sum_eq_single i (fun j _ hj => by rw [ite_eq_right (Ne.symm hj), mul_zero]) (by simp)]
            rw [ite_eq_left rfl, mul_one]
          rw [h1, h2, h3, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum]
          simp_rw [Complex.ofReal_pow, ← Complex.conj_mul']; ring
        have hR : ∑ z' : Z, (err z').mass = 1 - ∑ i : I, ‖α i‖ ^ 2 := Complex.ofReal_injective hsumC
        linarith
      calc ∑ i : I, Dmat z r i
          ≤ ∑ i : I, ‖α i‖ ^ 2 := Finset.sum_le_sum fun i _ => by
            rcases (u.nonneg i).eq_or_lt with h0 | hip
            · unfold Dmat; rw [ite_eq_left h0.symm]; exact sq_nonneg _
            · rw [hα_norm i hip]
        _ ≤ 1 := hbessel
    -- Weighted row sum: ∑ i, Dmat z r i * u.p i = ev z r
    have hD_wsum (z : Z) (r : I) (hrp : 0 < ev z r) : ∑ i : I, Dmat z r i * u.p i = ev z r := by
      have hU_zero (i : I) (h0 : u.p i = 0) : U z i r = 0 := by
        have hmv := congrFun ((hM_herm z).mulVec_eigenvectorBasis r) i
        have hlhs : ((M z) *ᵥ ⇑((hM_herm z).eigenvectorBasis r)) i = 0 := by
          simp [Matrix.mulVec, dotProduct, M, h0]
        rw [hlhs] at hmv
        have h1 : (ev z r : ℂ) * U z i r = 0 := by
          simpa [Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul,
            U, Matrix.IsHermitian.eigenvectorUnitary_apply, ev] using hmv.symm
        exact (mul_eq_zero.mp h1).resolve_left (Complex.ofReal_ne_zero.mpr hrp.ne')
      have hU_col : ∑ i : I, ‖U z i r‖ ^ 2 = 1 := by
        have h1 := ((hM_herm z).eigenvectorBasis.orthonormal.1 r)
        have h2 := congrArg (fun t : ℝ => t ^ 2) h1
        rw [one_pow, EuclideanSpace.norm_sq_eq] at h2
        simpa [U, Matrix.IsHermitian.eigenvectorUnitary_apply] using h2
      calc ∑ i : I, Dmat z r i * u.p i
          = ∑ i : I, ev z r * ‖U z i r‖ ^ 2 := Finset.sum_congr rfl fun i _ => by
            unfold Dmat; split_ifs with h0
            · rw [h0, hU_zero i h0]; simp
            · field_simp [h0]
        _ = ev z r * ∑ i : I, ‖U z i r‖ ^ 2 := (Finset.mul_sum ..).symm
        _ = ev z r := by rw [hU_col, mul_one]
    -- Column sum over (z, r): for u.p i > 0, ∑ z, ∑ r, Dmat z r i = 1!
    have hD_col (i : I) (hip : 0 < u.p i) : ∑ z : Z, ∑ r : I, Dmat z r i = 1 := by
      have hinner (z : Z) : ∑ r : I, Dmat z r i = (ψ z i).mass := by
        have hspec := congrFun (congrFun (hM_herm z).spectral_theorem i) i
        have hMii : M z i i = ((u.p i * (ψ z i).mass : ℝ) : ℂ) := by
          change ((Real.sqrt (u.p i) * Real.sqrt (u.p i) : ℝ) : ℂ) * (ψ z i).overlap (ψ z i) =
            ((u.p i * (ψ z i).mass : ℝ) : ℂ)
          rw [Real.mul_self_sqrt hip.le, Canonical.self_overlap, Complex.ofReal_mul]
        have hrhs : (Unitary.conjStarAlgAut ℂ _ (hM_herm z).eigenvectorUnitary
            (Matrix.diagonal (RCLike.ofReal ∘ (hM_herm z).eigenvalues))) i i =
            ((∑ r : I, ev z r * ‖U z i r‖ ^ 2 : ℝ) : ℂ) := by
          rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply]
          simp only [Matrix.mul_diagonal, Matrix.star_apply, Complex.star_def,
            Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
          change U z i r * (ev z r : ℂ) * conj (U z i r) = (ev z r : ℂ) * (conj (U z i r) * U z i r)
          ring
        rw [hMii, hrhs] at hspec
        have heq := Complex.ofReal_injective hspec
        calc ∑ r : I, Dmat z r i
            = (u.p i)⁻¹ * ∑ r : I, ev z r * ‖U z i r‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
              unfold Dmat; rw [ite_eq_right hip.ne']; ring
          _ = (u.p i)⁻¹ * (u.p i * (ψ z i).mass) := by rw [← heq]
          _ = (ψ z i).mass := by field_simp [hip.ne']
      simp_rw [hinner]
      have h1 := hoverlap_sum i i
      rw [Canonical.self_overlap, (u.unit i).1] at h1
      have h2 : ∑ z : Z, (ψ z i).overlap (ψ z i) = ((∑ z : Z, (ψ z i).mass : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun z _ => Canonical.self_overlap _
      exact Complex.ofReal_injective (h2.symm.trans h1)
    -- Apply Real.concaveOn_negMulLog to each (z, r)!
    have hstep (z : Z) (r : I) :
        ∑ i : I, Dmat z r i * Real.negMulLog (u.p i) ≤ Real.negMulLog (ev z r) := by
      rcases (hev_nn z r).eq_or_lt with h0 | hrp
      · rw [← h0, Real.negMulLog_zero]
        have hD0 (i : I) : Dmat z r i = 0 := by
          unfold Dmat; split_ifs <;> simp [← h0]
        simp [hD0]
      · let wOpt : Option I → ℝ := fun o => match o with
          | none => 1 - ∑ i : I, Dmat z r i
          | some i => Dmat z r i
        let xOpt : Option I → ℝ := fun o => match o with
          | none => 0
          | some i => u.p i
        have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option I)), 0 ≤ wOpt o := fun o _ => by
          cases o with
          | none => exact sub_nonneg.mpr (hD_row_le z r hrp)
          | some i => exact hD_nn z r i
        have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option I)), wOpt o = 1 := by
          rw [Fintype.sum_option]; dsimp [wOpt]; ring
        have hx_mem : ∀ o ∈ (Finset.univ : Finset (Option I)), xOpt o ∈ Set.Ici (0 : ℝ) := fun o _ => by
          cases o with
          | none => exact le_rfl
          | some i => exact u.nonneg i
        have hconc := Real.concaveOn_negMulLog.le_map_sum hw_nn hw_sum hx_mem
        simp only [smul_eq_mul, Fintype.sum_option, wOpt, xOpt, mul_zero, zero_add,
          Real.negMulLog_zero] at hconc
        rwa [hD_wsum z r hrp] at hconc
    calc ∑ i : I, Real.negMulLog (u.p i)
        = ∑ i : I, (∑ z : Z, ∑ r : I, Dmat z r i) * Real.negMulLog (u.p i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases (u.nonneg i).eq_or_lt with h0 | hip
          · rw [← h0, Real.negMulLog_zero, mul_zero]
          · rw [hD_col i hip, one_mul]
      _ = ∑ z : Z, ∑ r : I, ∑ i : I, Dmat z r i * Real.negMulLog (u.p i) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_comm]
      _ ≤ ∑ z : Z, ∑ r : I, Real.negMulLog (ev z r) :=
          Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun r _ => hstep z r

end QuantumVDW.TwoPhase
