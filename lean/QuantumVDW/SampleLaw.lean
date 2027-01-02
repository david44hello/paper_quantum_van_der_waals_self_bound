module

public import QuantumVDW.SparseFisher
public import QuantumVDW.ProductMean

/-!
# A finite law of active sites and independent labels
## version 0.10 — 20261226. Each probability is integrated in the original wave. This permits choosing the visibility threshold once, before localizing that wave.
-/

@[expose] public section
open Filter Topology MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Walls
open Measurement Truncate Slice Glue

variable {d n : ℕ} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  {g : Gas d} {ψ : Sector g n} {D : Set (Pt d)}

structure Field (d n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  loc : I → Site d
  injective : Function.Injective loc
  value : Position d n → I → ℝ
  regular : ContDiff ℝ ∞ value
  symmetric : ∀ (π : Equiv.Perm (Fin n)) x, value (x ∘ π) = value x
  bounded : ∃ C : ℝ, ∀ x, ‖value x‖ ≤ C ∧ ‖fderiv ℝ value x‖ ≤ C

abbrev Record (I : Type) := Finset I × (I → Fin 2)

namespace Field
variable (M : Field d n I)

def positive (x : Position d n) := Finset.univ.filter fun i => 0 < M.value x i

def occupied (S : Finset I) := S.image M.loc

def walls (R : ℕ) (a : Record I) := wall M.loc R a.2

def sites (a : Record I) := M.occupied a.1

def prob (a : Record I) (x : Position d n) :=
  if M.positive x = a.1 then familyProb label (M.value x) a.2 else 0

lemma positive_meas (s : Finset I) : MeasurableSet {x | M.positive x = s} := by
  have he : {x | M.positive x = s} = ⋂ i, {x | 0 < M.value x i ↔ i ∈ s} := by
    ext x
    simp [positive,Finset.ext_iff]
  rw [he]
  refine MeasurableSet.iInter fun i => ?_
  have hi : MeasurableSet {x | 0 < M.value x i} :=
    measurableSet_lt measurable_const ((measurable_pi_apply i).comp M.regular.continuous.measurable)
  by_cases hx : i ∈ s
  · simpa only [hx,iff_true] using hi
  · simp only [hx,iff_false]
    exact hi.compl

lemma family_bm (l : I → Fin 2) : BM (fun x => familyProb label (M.value x) l) := by
  refine ⟨?_,1,fun x => ?_⟩
  · unfold familyProb
    exact Finset.measurable_prod _ fun i _ =>
      (label_smooth (l i)).continuous.measurable.comp
        ((measurable_pi_apply i).comp M.regular.continuous.measurable)
  · let w := draws (M.value x)
    change |w.weight l| ≤ 1
    rw [abs_of_nonneg (w.nonneg _),← w.total]
    exact Finset.single_le_sum (fun i _ => w.nonneg i) (Finset.mem_univ l)

lemma prob_bm (a : Record I) : BM (M.prob a) :=
  BM.ite (M.positive_meas a.1) (M.family_bm a.2) (BM.const _)

lemma cond_mean (x : Position d n) (f : Record I → ℝ) :
    (∑ a, M.prob a x * f a) = (draws (M.value x)).mean fun l => f (M.positive x,l) := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [prob,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rfl

lemma prob_one (x : Position d n) : ∑ a, M.prob a x = 1 := by
  simpa using M.cond_mean x (fun _ => 1)

lemma prob_nonneg (a : Record I) (x : Position d n) : 0 ≤ M.prob a x := by
  unfold prob
  split
  · exact (draws _).nonneg _
  · exact le_rfl

lemma expectation (ψ : Sector g n) (f : Record I → ℝ) :
    (∑ a, meanPotential ψ (M.prob a) * f a) =
      meanPotential ψ (fun x => ∑ a, M.prob a x * f a) := by
  simp only [meanPotential,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hi a := Tensor.integrable_bm ψ ((M.prob_bm a).mul (BM.const (f a))) σ
  rw [integral_finsetSum _ fun a _ => hi a]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun x => by ring)

def law (hp : g.normalized D ψ) : Law (Record I) where
  weight a := meanPotential ψ (M.prob a)
  nonneg a := Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => mul_nonneg (M.prob_nonneg _ _) (sq_nonneg _)
  total := by
    simpa only [mul_one,prob_one,Tensor.mean_one,hp.1] using M.expectation ψ (fun _ => 1)

def expectedArea (R j : ℕ) (x : Position d n) :=
  area (draws (M.value x)) (wall M.loc R) (fun _ => M.occupied (M.positive x)) R j

lemma expectedArea_eq (R j : ℕ) (x : Position d n) :
    M.expectedArea R j x =
      ∑ a, M.prob a x * count (M.walls R a) (M.sites a) R j :=
  (M.cond_mean x (fun a => count (M.walls R a) (M.sites a) R j)).symm

lemma area_bm (R j : ℕ) : BM (M.expectedArea R j) := by
  rw [show M.expectedArea R j = _ from funext (M.expectedArea_eq R j)]
  exact BM.sum _ fun a _ => (M.prob_bm a).mul (BM.const _)

lemma area_eq (hp : g.normalized D ψ) (R j : ℕ) :
    area (M.law hp) (M.walls R) M.sites R j = meanPotential ψ (M.expectedArea R j) := by
  rw [show M.expectedArea R j = _ from funext (M.expectedArea_eq R j)]
  exact M.expectation ψ _

end Field
end QuantumVDW.Walls
