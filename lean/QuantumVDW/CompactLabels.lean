module

public import QuantumVDW.Measurement.Product
public import QuantumVDW.Window
public import QuantumVDW.WallScale

/-!
# Compact transition profiles and pivotal labels
## version 0.10 — 20261226. Outside the transition interval a label is certain. If a change matters, charge the preceding visibility scale for both possible labels.
-/

@[expose] public section
open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Walls
open Measurement GridCut

variable {Z I : Type*} [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
  {K : ℝ} {p y : Fin 2 → ℝ}

omit [Fintype Z] in
lemma fiber_zero (hp : ∀ a, 0 ≤ p a) (hy : ∀ a, p a = 0 → y a = 0)
    (f : Fin 2 → Z) (z : Z) (hz : fiberSum f p z = 0) :
    fiberSum f y z = 0 := by
  unfold fiberSum at *
  exact sum_eq_zero fun a ha => hy a ((sum_eq_zero_iff_of_nonneg fun i _ => hp i).mp hz a ha)

lemma fiber_cost (hp : ∀ a, 0 ≤ p a) (hy : ∀ a, p a = 0 → y a = 0) (f : Fin 2 → Z) :
    ∑ z, fiberSum f y z ^ 2 / fiberSum f p z ≤ ∑ a, y a ^ 2 / p a := by
  rw [← sum_fiberSum f (fun a => y a ^ 2 / p a)]
  refine sum_le_sum fun z _ => ?_
  simpa only [one_mul,fiberSum] using sq_sum_div_le (univ.filter (fun a => f a = z))
    (fun _ => 1) y p (fun _ _ => zero_le_one) (fun a _ => hp a) (fun a _ => hy a)

lemma pivotal_cost (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1)
    (hy : ∀ a, p a = 0 → y a = 0) (hs : y 0 + y 1 = 0)
    (hK : 0 ≤ K) (hc : ∑ a, y a ^ 2 / p a ≤ K)
    (f : Fin 2 → Z) (V : Fin 2 → Prop) [DecidablePred V]
    (h : f 0 ≠ f 1 → (∀ a, V a) ∨ ∀ a, y a = 0) :
    ∑ z, fiberSum f y z ^ 2 / fiberSum f p z ≤ K * ∑ a with V a, p a := by
  have hn : 0 ≤ K * ∑ a with V a, p a := mul_nonneg hK (sum_nonneg fun i _ => hp i)
  by_cases he : f 0 = f 1
  · have hz (z) : fiberSum f y z = 0 := by
      rw [fiberSum_fin_two,he]
      by_cases h : f 1 = z <;> simp [h,hs]
    simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_div,sum_const_zero]
    exact hn
  rcases h he with h|h
  · rw [filter_true_of_mem (fun a _ => h a),h1,mul_one]
    exact (fiber_cost hp hy f).trans hc
  · have hz (z) : fiberSum f y z = 0 := sum_eq_zero fun a _ => h a
    simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_div,sum_const_zero]
    exact hn

theorem compact_cost {q : Fin 2 → ℝ → ℝ} (hK : 0 ≤ K)
    (hd : ∀ a, Differentiable ℝ (q a)) (hp : ∀ a s, 0 ≤ q a s)
    (hs : ∀ s, q 0 s + q 1 s = 1)
    (hc : ∀ s, ∑ a, deriv (q a) s ^ 2 / q a s ≤ K)
    (F : (I → Fin 2) → Z) (m : I → ℝ) (b : I)
    (V : (I → Fin 2) → Prop) [DecidablePred V]
    (hv : ∀ t, F (glue b t 0) ≠ F (glue b t 1) →
      (∀ a, V (glue b t a)) ∨ ∀ a, deriv (q a) (m b) = 0) :
    ∑ z, partialPartitionProb q F m b z ^ 2 / partitionProb q F m z ≤
      K * eventProb q m V := by
  have hz a (he : q a (m b) = 0) : deriv (q a) (m b) = 0 := by
    have hm : IsLocalMin (q a) (m b) := .of_forall fun x => he.le.trans (hp a x)
    exact hm.deriv_eq_zero
  have hy : deriv (q 0) (m b) + deriv (q 1) (m b) = 0 := by
    rw [← deriv_fun_add (hd 0 _) (hd 1 _)]
    simp [hs]
  unfold partialPartitionProb
  simp_rw [partitionProb_update,fun z => partitionProb_eq q F m b z,eventProb_eq q m b,
    fun z => (hasDerivAt_outcomeMass (fun a => (hd a (m b)).hasDerivAt)
      (restWeight q m b) (fun t a => F (glue b t a)) z).deriv]
  have he := averaged_le (w := restWeight q m b) (p := fun a => q a (m b))
    (y := fun a => deriv (q a) (m b)) (restWeight_nonneg hp m b) (fun a => hp a _)
    (fun t a => F (glue b t a)) (fun _ _ => fiber_zero (fun a => hp a _) hz _ _)
    (fun t => K * ∑ a with V (glue b t a), q a (m b)) (fun t =>
      pivotal_cost (fun a => hp a _) (by rw [Fin.sum_univ_two,hs]) hz hy hK (hc _)
        (fun a => F (glue b t a)) (fun a => V (glue b t a)) (hv t))
  refine he.trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end QuantumVDW.Walls
