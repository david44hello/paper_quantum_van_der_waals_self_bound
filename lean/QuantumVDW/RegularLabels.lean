module

public import QuantumVDW.VisibleFisher

/-!
# Regularizing a finite measurement
## version 0.10 — 20261226. Mix with a constant positive weight before taking square roots. The squared derivative never exceeds the original information quotient, including at outcomes of probability zero.
-/

@[expose] public section
open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Walls
open Measurement
variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  {ε : ℝ}

def denom (Z : Type*) [Fintype Z] (ε : ℝ) := 1 + (Fintype.card Z:ℝ) * ε

lemma denom_ge (Z : Type*) [Fintype Z] (he : 0 < ε) : 1 ≤ denom Z ε :=
  le_add_of_nonneg_right (by positivity)

lemma denom_pos (Z : Type*) [Fintype Z] (he : 0 < ε) : 0 < denom Z ε :=
  zero_lt_one.trans_le (denom_ge Z he)

def amplitude (F : (I → Fin 2) → Z) (ε : ℝ) (z : Z) (m : I → ℝ) :=
  Real.sqrt ((partitionProb label F m z + ε) / denom Z ε)

variable (F : (I → Fin 2) → Z)

omit [Fintype Z] in
lemma prob_nn (m : I → ℝ) (z : Z) : 0 ≤ partitionProb label F m z :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => label_nn _ _

lemma prob_total (m : I → ℝ) : ∑ z, partitionProb label F m z = 1 :=
  sum_partitionProb (fun s => by rw [Fin.sum_univ_two,label_sum]) F m

lemma amplitude_square (he : 0 < ε) (z : Z) (m : I → ℝ) :
    amplitude F ε z m ^ 2 = (partitionProb label F m z + ε) / denom Z ε :=
  Real.sq_sqrt (div_nonneg (add_nonneg (prob_nn F m z) he.le) (denom_pos Z he).le)

lemma squares (he : 0 < ε) (m : I → ℝ) : ∑ z, amplitude F ε z m ^ 2 = 1 := by
  simp only [amplitude_square F he,← Finset.sum_div,Finset.sum_add_distrib,prob_total,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact div_self (denom_pos Z he).ne'

lemma smooth (he : 0 < ε) (z : Z) : ContDiff ℝ ∞ (amplitude F ε z) :=
  ((contDiff_partitionProb label_smooth F z).add contDiff_const |>.div_const _).sqrt
    (fun m => (div_pos (add_pos_of_nonneg_of_pos (prob_nn F m z) he) (denom_pos Z he)).ne')

lemma derivative_identity (he : 0 < ε) (z : Z) (m v : I → ℝ) :
    2 * amplitude F ε z m * fderiv ℝ (amplitude F ε z) m v =
      (∑ b, v b * partialPartitionProb label F m b z) / denom Z ε := by
  let a := amplitude F ε z
  let p := fun y => partitionProb label F y z
  have ha := ((smooth F he z).differentiable (by simp) m).hasFDerivAt
  have hp := ((contDiff_partitionProb label_smooth F z).differentiable (by simp) m).hasFDerivAt
  have h1 : HasFDerivAt (fun y => a y * a y)
      (a m • fderiv ℝ a m + a m • fderiv ℝ a m) m := ha.mul ha
  have h2 : HasFDerivAt (fun y => a y * a y)
      ((denom Z ε)⁻¹ • fderiv ℝ p m) m := by
    have heq : (fun y => a y * a y) = fun y => (denom Z ε)⁻¹ * (p y + ε) := by
      funext y
      rw [← sq,show a y ^ 2 = _ from amplitude_square F he z y,div_eq_inv_mul]
    rw [heq]
    exact (hp.add_const ε).const_mul _
  have h3 := congrArg (fun L : (I → ℝ) →L[ℝ] ℝ => L v) (h1.unique h2)
  change amplitude F ε z m * fderiv ℝ (amplitude F ε z) m v +
    amplitude F ε z m * fderiv ℝ (amplitude F ε z) m v =
    (denom Z ε)⁻¹ * fderiv ℝ (fun y => partitionProb label F y z) m v at h3
  rw [fderiv_partitionProb_apply (fun i => (label_smooth i).of_le (by norm_num))] at h3
  rw [div_eq_inv_mul]
  linarith

lemma derivative_le (he : 0 < ε) (z : Z) (m v : I → ℝ) :
    (fderiv ℝ (amplitude F ε z) m v)^2 ≤
      (∑ b, v b * partialPartitionProb label F m b z)^2 / partitionProb label F m z := by
  let t := fderiv ℝ (amplitude F ε z) m v
  let P := partitionProb label F m z
  let H := ∑ b, v b * partialPartitionProb label F m b z
  have hD := denom_pos Z he
  have hh : 2 * amplitude F ε z m * t * denom Z ε = H :=
    (eq_div_iff hD.ne').mp (derivative_identity F he z m v)
  have ht : H^2 = t^2 * (4*(P+ε)*denom Z ε) := by
    rw [← hh,mul_pow,mul_pow,mul_pow,amplitude_square F he]
    unfold P
    field_simp
    ring
  change t^2 ≤ H^2 / P
  rcases (prob_nn F m z).eq_or_lt with hz|hz
  · have hp : P = 0 := hz.symm
    have h0 : H = 0 :=
      sum_eq_zero fun b _ => by rw [partialPartitionProb_eq_zero label_nn F m b z hp,mul_zero]
    have hpos : 0 < 4*(P+ε)*denom Z ε := by rw [hp,zero_add]; positivity
    have hs : t^2 = 0 :=
      (mul_eq_zero.mp (ht.symm.trans (by rw [h0]; norm_num))).resolve_right hpos.ne'
    rw [hs,h0]; simp
  · have hp : 0 < P := hz
    rw [le_div_iff₀ hp,ht]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact le_trans (by linarith : P ≤ 4*(P+ε))
      (le_mul_of_one_le_right (by positivity) (denom_ge Z he))

end QuantumVDW.Walls
