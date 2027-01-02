module

public import QuantumVDW.CellTangent
public import QuantumVDW.WideMask

/-!
# A pointwise price for a cell with an arbitrary number of particles
## version 0.10 — 20261226. Discarding particles cannot increase a repulsive energy. Use the simultaneous value and derivative identities for all assignments.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Slice GridCut
variable {d n : ℕ} {g : Gas d} {ψ : Sector g n} {D E : Set (Pt d)}
  {α μ r c V m k : ℝ} {w : Mask d}

lemma net_repulsive (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    {x : Position d n} (hx : separated x) {s t : Finset (Fin n)} (hst : s ⊆ t) :
    net g.φ 0 t x ≤ net g.φ 0 s x := by
  let F i j := if i < j then g.φ (x i - x j) else 0
  have hf i j : 0 ≤ F i j := by
    unfold F
    split
    next hij => exact hr _ (hx i j hij.ne)
    next => exact le_rfl
  simp only [net,zero_mul,zero_sub,neg_le_neg_iff,interaction_frame]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => ∑ j ∈ t, F i j)
    hst (fun i _ _ => Finset.sum_nonneg fun j _ => hf i j))
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg hst
    (fun j _ _ => hf i j)

def excess (g : Gas d) (V c α μ r : ℝ) (ψ : Sector g n) (σ : Fin (g.spin^n))
    (s : Finset (Fin n)) (x : Position d n) :=
  localNet g g.φ 0 ψ σ s x + floorEnergy V c α μ r s.card * ‖ψ.val σ x‖^2

def tax (g : Gas d) (V c α m B : ℝ) :=
  (α+2*c)*(m/V) + g.K * slopeCost d B

lemma local_kinetic (hf : w.Fits D E m k) (ψ : Sector g n) (σ : Fin (g.spin^n))
    (x : Position d n) :
    (∑ a, gradPart (w.piece ψ a) σ (fiber a true) x) ≤
      gradPart ψ σ (selected D x) x + ((selected D x).card * slopeCost d w.bound) *
        ‖ψ.val σ x‖^2 := by
  refine (Finset.sum_le_sum (fun a _ => Mask.inside_grad hf ψ σ a x)).trans ?_
  unfold gradPart
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool)))
    (t := (Finset.univ : Finset (Fin d))), Mask.total_grad]
  simp only [Finset.sum_add_distrib,← Finset.sum_mul]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  calc _ ≤ ∑ _j : Fin d, ∑ _z : Bool, w.bound^2 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun z _ => ?_
          rw [← sq_abs,← Real.norm_eq_abs]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
          have hn : ‖(Pi.single j 1 : Pt d)‖ ≤ 1 := by
            refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => ?_
            by_cases hk : k = j <;> simp [hk]
          exact ((fderiv ℝ (w.u z) (x i)).le_opNorm _).trans
            ((mul_le_of_le_one_right (norm_nonneg _) hn).trans (w.grad _ _))
    _ = _ := by simp [slopeCost,two_mul,mul_add]

lemma local_point (hf : w.Fits D E m k) (hr : ∀ y, 1 ≤ eucl y → 0 ≤ g.φ y)
    (ha : 0 < α) (hc : 0 < c) (hμ : c ≤ -μ) (hr' : 0 ≤ r) (hV : 0 < V)
    (ψ : Sector g n) (σ : Fin (g.spin^n)) (x : Position d n) (hx : ψ.val σ x ≠ 0 → separated x) :
    excess g V c α μ r ψ σ (selected D x) x ≤
      (∑ a, excess g V c α μ r (w.piece ψ a) σ (fiber a true) x) +
        tax g V c α m w.bound * ((selected D x).card * ‖ψ.val σ x‖^2) := by
  let F (s : Finset (Fin n)) := net g.φ 0 s x + floorEnergy V c α μ r s.card
  let t := selected D x
  let L := (α+2*c)*(m/V) * t.card
  have he : F t * ‖ψ.val σ x‖^2 ≤
      (∑ a, F (fiber a true) * ‖(w.piece ψ a).val σ x‖^2) + L * ‖ψ.val σ x‖^2 := by
    rw [← w.norm_sum ψ σ x,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h0 : (w.piece ψ a).val σ x = 0
    · simp [h0]
    have hw : w.weight a x ≠ 0 := by simpa using left_ne_zero_of_mul h0
    have hs := hx (right_ne_zero_of_mul h0)
    have hu := Mask.subset hf hw
    have h1 := net_repulsive hr hs hu
    have h2 := floor_increase hV ha hr' hc hμ (Nat.cast_nonneg (α := ℝ) (fiber a true).card)
      (Nat.cast_le.mpr (Finset.card_le_card hu)) (Mask.fewer hf hw hs)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ((add_le_add h1 h2).trans_eq (add_assoc _ _ _).symm)
      (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (local_kinetic hf ψ σ x) g.kinetic_pos.le
  simp only [F,t,L,add_mul,Finset.sum_add_distrib] at he
  simp only [excess,localNet,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,tax]
  linarith

end QuantumVDW.Corridor
