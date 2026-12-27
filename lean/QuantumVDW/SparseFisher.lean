module

public import QuantumVDW.RegularLabels
public import QuantumVDW.LocalizationStates

/-!
# From the cost in label coordinates to the kinetic cost
## version 0.10 — 20261226. Row and column bounds on the derivative of the sampled field prevent factors depending on the total particle number.
-/

@[expose] public section
open Finset Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Walls
open Measurement Truncate
variable {I Z J : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  [Fintype J] {ε B C : ℝ}

omit [DecidableEq I] in
lemma schur_one (v u : I → ℝ) (hb : ∑ i, |v i| ≤ B) :
    (∑ i, v i * u i)^2 ≤ B * ∑ i, |v i| * u i ^ 2 := by
  have hi (i : I) : (v i * u i)^2 ≤ |v i| * (|v i| * u i ^ 2) := by
    rw [← mul_assoc,← sq,sq_abs,mul_pow]
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => abs_nonneg _)
    (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) (fun i _ => hi i)).trans ?_
  exact mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))

omit [DecidableEq I] in
lemma schur (v : J → I → ℝ) (u : I → ℝ) (hB : 0 ≤ B)
    (hb : ∀ j, ∑ i, |v j i| ≤ B) (hc : ∀ i, ∑ j, |v j i| ≤ C) :
    (∑ j, (∑ i, v j i * u i)^2) ≤ B * C * ∑ i, u i ^ 2 := by
  refine (sum_le_sum (s := univ) fun j _ => schur_one (v j) u (hb j)).trans ?_
  rw [← mul_sum,sum_comm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB
  rw [Finset.mul_sum]
  exact sum_le_sum fun i _ => by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)

lemma derivative_sum (he : 0 < ε) (F : (I → Fin 2) → Z) (m : I → ℝ)
    (v : J → I → ℝ) (hB : 0 ≤ B)
    (hb : ∀ j, ∑ i, |v j i| ≤ B) (hc : ∀ i, ∑ j, |v j i| ≤ C) :
    (∑ j, ∑ z, (fderiv ℝ (amplitude F ε z) m (v j))^2) ≤ B * C * fisher F m := by
  rw [sum_comm,fisher,sum_comm (s := (univ : Finset I)),mul_sum]
  refine sum_le_sum fun z _ => ?_
  refine (sum_le_sum (s := univ) fun j _ => derivative_le F he z m (v j)).trans ?_
  rw [← sum_div,← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (schur v (fun i => partialPartitionProb label F m i z)
    hB hb hc) (prob_nn F m z)

variable {n d : ℕ}

def channel (F : (I → Fin 2) → Z) (ε : ℝ) (M : Position d n → I → ℝ) (z : Z) :=
  amplitude F ε z ∘ M

def budget (M : Position d n → I → ℝ) (B C : ℝ) (x : Position d n) :=
  (∀ i j, ∑ b, |fderiv ℝ M x (dir i j) b| ≤ B) ∧
  ∀ b, ∑ i, ∑ j, |fderiv ℝ M x (dir i j) b| ≤ C

lemma channel_cost (he : 0 < ε) (F : (I → Fin 2) → Z)
    {M : Position d n → I → ℝ} (hM : ContDiff ℝ ∞ M) (x : Position d n)
    (hB : 0 ≤ B) (hb : budget M B C x) :
    (∑ i, ∑ j, ∑ z, (fderiv ℝ (channel F ε M z) x (dir i j))^2) ≤ B * C * fisher F (M x) := by
  let v := fun p : Fin n × Fin d => fderiv ℝ M x (dir p.1 p.2)
  have hc b : ∑ p, |v p b| ≤ C := by
    rw [Fintype.sum_prod_type]
    exact hb.2 b
  have ht := derivative_sum he F (M x) v hB (fun p => hb.1 p.1 p.2) hc
  rw [Fintype.sum_prod_type] at ht
  refine le_trans (le_of_eq ?_) ht
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun z _ => ?_
  rw [channel,fderiv_comp x ((smooth F he z).differentiable (by simp) _)
    (hM.differentiable (by simp) _)]
  rfl

end QuantumVDW.Walls
