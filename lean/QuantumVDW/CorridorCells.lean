module

public import QuantumVDW.CorridorNumber

/-!
# Summing occupation errors over disjoint cells
## version 0.10 — 20261226. Each particle contributes to at most one cell. The upper bound on the total error is independent of the number of cells.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Corridor.Mask
open Slice GridCut Glue Kac
variable {d n t : ℕ} {g : Gas d} {D E U : Set (Pt d)} {k m h : ℝ} {w : Mask d}
  {ψ : Sector g n} {Z : Type*} [Fintype Z]

lemma counted_sum (ψ : Sector g n) (s : Position d n → Finset (Fin n))
    (f : Z → Pt d → ℝ)
    (hi : ∀ z σ, Integrable fun x => countIn (f z) (s x) x * ‖ψ.val σ x‖ ^ 2) :
    meanPotential ψ (fun x => countIn (fun y => ∑ z, f z y) (s x) x) =
      ∑ z, meanPotential ψ (fun x => countIn (f z) (s x) x) := by
  unfold meanPotential
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_finsetSum _ fun z _ => hi z σ]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only [countIn]
  rw [← Finset.sum_mul, Finset.sum_comm]

lemma loss_sum (hf : w.Fits D E m k) (ψ : Sector g n)
    (f : Z → Pt d → ℝ) (hb : ∀ z, BM (f z)) :
    w.lossIn ψ D (fun y => ∑ z, f z y) = ∑ z, w.lossIn ψ D (f z) := by
  have hi (z : Z) (s : Finset (Fin n)) : BM (countIn (f z) s) :=
    BM.sum s fun i _ => (hb z).comp (measurable_pi_apply i)
  have ha := counted_sum ψ (selected D) f (fun z σ => integrate_selection
    (f := fun s x => countIn (f z) s x * ‖ψ.val σ x‖^2) hf.outer
      (fun s => Tensor.integrable_bm ψ (hi z s) σ))
  have hq (a : Fin n → Bool) := counted_sum (w.piece ψ a) (fun _ => fiber a true) f
    (fun z σ => Tensor.integrable_bm _ (hi z _) σ)
  unfold lossIn
  rw [Finset.sum_sub_distrib,ha]
  congr 1
  rw [Finset.sum_comm (s := (Finset.univ : Finset Z))]
  exact Finset.sum_congr rfl fun a _ => hq a

lemma cell_range (h : ℝ) (b : Cell d t) (y : Pt d) :
    unitCell h b y ∈ Icc (0:ℝ) 1 := by
  classical
  simp only [unitCell,indicator_apply]
  split <;> simp

lemma cells_range (hh : 0 < h) (t : ℕ) (y : Pt d) :
    (∑ b : Cell d t, unitCell h b y) ∈ Icc (0:ℝ) 1 := by
  refine ⟨Finset.sum_nonneg fun b _ => (cell_range h b y).1,?_⟩
  by_cases hy : ∃ b : Cell d t, y ∈ box h (index b)
  · obtain ⟨b,hb⟩ := hy
    rw [Finset.sum_eq_single b (fun _ _ hn => unitCell_zero hh hb hn) (by simp),unitCell_one hb]
  · have hz (b : Cell d t) : unitCell h b y = 0 := indicator_of_notMem (fun hb => hy ⟨b,hb⟩) _
    simp [hz]

lemma nonneg_amount (w : Mask d) (ψ : Sector g n) (h : ℝ) (b : Cell d t) :
    0 ≤ w.amount ψ h b := by
  unfold amount particlesOn meanPotential Tensor.site
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun σ _ => integral_nonneg fun x => ?_
  exact mul_nonneg (Finset.sum_nonneg fun i _ => (cell_range _ _ _).1) (sq_nonneg _)

theorem amount_le (hf : w.Fits D E m k) (hp : g.normalized U ψ) (h : ℝ) (b : Cell d t) :
    w.amount ψ h b ≤ sharpCount ψ D h b := by
  have he := (loss_bounds hf hp (unitCell_bm h b) (cell_range h b)).1
  rwa [loss_cell,sub_nonneg] at he

theorem total_loss (hf : w.Fits D E m k) (hp : g.normalized U ψ) (hh : 0 < h) (t : ℕ) :
    (∑ b : Cell d t, (sharpCount ψ D h b - w.amount ψ h b)) ≤ m := by
  have hb : BM (fun y => ∑ b : Cell d t, unitCell h b y) :=
    BM.sum _ fun b _ => unitCell_bm h b
  have he := (loss_bounds hf hp hb (cells_range hh t)).2
  rw [loss_sum hf ψ (unitCell h) (unitCell_bm h)] at he
  simpa only [loss_cell] using he

end QuantumVDW.Corridor.Mask
