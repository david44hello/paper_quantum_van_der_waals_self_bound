module

public import QuantumVDW.CorridorEnergy

/-!
# The occupation error in a corridor
## version 0.10 — 20261226. Disjoint cells count each removed particle at most once. All occupation errors have the same sign.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Corridor.Mask
open Slice GridCut Glue
variable {d n t : ℕ} {g : Gas d} {D E U : Set (Pt d)} {k m h : ℝ} {w : Mask d}
  {ψ : Sector g n}

def countIn (f : Pt d → ℝ) (s : Finset (Fin n)) (x : Position d n) :=
  ∑ i ∈ s, f (x i)

def lossIn (w : Mask d) (ψ : Sector g n) (D : Set (Pt d)) (f : Pt d → ℝ) :=
  meanPotential ψ (fun x => countIn f (selected D x) x) -
    ∑ a, meanPotential (w.piece ψ a) (countIn f (fiber a true))

lemma loss_integral (hf : w.Fits D E m k) (ψ : Sector g n)
    {f : Pt d → ℝ} (hb : BM f) (σ : Fin (g.spin^n)) :
    Integrable fun x =>
      countIn f (selected D x) x * ‖ψ.val σ x‖^2 -
        ∑ a, countIn f (fiber a true) x * ‖(w.piece ψ a).val σ x‖^2 := by
  have hi (s : Finset (Fin n)) : BM (countIn f s) :=
    BM.sum s fun i _ => hb.comp (measurable_pi_apply i)
  exact (integrate_selection (f := fun s x => countIn f s x * ‖ψ.val σ x‖^2)
    hf.outer (fun s => Tensor.integrable_bm ψ (hi s) σ)).sub
      (integrable_finsetSum _ (fun a _ => Tensor.integrable_bm (w.piece ψ a) (hi _) σ))

lemma loss_eq (hf : w.Fits D E m k) (ψ : Sector g n)
    {f : Pt d → ℝ} (hb : BM f) :
    w.lossIn ψ D f = ∑ σ, ∫ x,
      countIn f (selected D x) x * ‖ψ.val σ x‖^2 -
        ∑ a, countIn f (fiber a true) x * ‖(w.piece ψ a).val σ x‖^2 := by
  have hi (s : Finset (Fin n)) : BM (countIn f s) :=
    BM.sum s fun i _ => hb.comp (measurable_pi_apply i)
  unfold lossIn meanPotential
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Bool))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hs := integrate_selection (f := fun s x => countIn f s x * ‖ψ.val σ x‖^2)
    hf.outer (fun s => Tensor.integrable_bm ψ (hi s) σ)
  have ha a := Tensor.integrable_bm (w.piece ψ a) (hi (fiber a true)) σ
  rw [integral_sub hs (integrable_finsetSum _ fun a _ => ha a),integral_finsetSum _ fun a _ => ha a]

lemma loss_bounds (hf : w.Fits D E m k) (hp : g.normalized U ψ)
    {f : Pt d → ℝ} (hb : BM f) (h1 : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    0 ≤ w.lossIn ψ D f ∧ w.lossIn ψ D f ≤ m := by
  let Q := fun σ (x : Position d n) =>
    countIn f (selected D x) x * ‖ψ.val σ x‖^2 -
      ∑ a, countIn f (fiber a true) x * ‖(w.piece ψ a).val σ x‖^2
  have hq (σ) : ∀ᵐ x, Q σ x ∈ Icc 0 (m * ‖ψ.val σ x‖^2) := by
    filter_upwards [hp.2.1 σ] with x hx
    unfold Q
    rw [← w.norm_sum ψ σ x,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    have ha (a : Fin n → Bool) :
        countIn f (selected D x) x * ‖(w.piece ψ a).val σ x‖^2 -
          countIn f (fiber a true) x * ‖(w.piece ψ a).val σ x‖^2 ∈
            Icc 0 (m * ‖(w.piece ψ a).val σ x‖^2) := by
      by_cases h0 : (w.piece ψ a).val σ x = 0
      · simp [h0]
      have hw : w.weight a x ≠ 0 := by simpa using left_ne_zero_of_mul h0
      have hs := subset hf hw
      have hu := fewer hf hw (hx (right_ne_zero_of_mul h0)).1
      rw [← sub_mul]
      unfold countIn
      rw [← Finset.sum_sdiff_eq_sub hs]
      refine ⟨mul_nonneg (Finset.sum_nonneg fun i _ => (h1 _).1) (sq_nonneg _),
        mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)⟩
      calc _ ≤ ∑ _i ∈ selected D x \ fiber a true, (1:ℝ) := Finset.sum_le_sum fun i _ => (h1 _).2
        _ ≤ m := by
          rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_sdiff_of_subset hs,
            Nat.cast_sub (Finset.card_le_card hs)]
          exact hu
    exact ⟨Finset.sum_nonneg fun a _ => (ha a).1,Finset.sum_le_sum fun a _ => (ha a).2⟩
  rw [loss_eq hf ψ hb]
  refine ⟨Finset.sum_nonneg fun σ _ => integral_nonneg_of_ae ((hq σ).mono fun _ h => h.1),?_⟩
  calc _ ≤ ∑ σ, ∫ x, m * ‖ψ.val σ x‖^2 := Finset.sum_le_sum fun σ _ =>
          integral_mono_ae (loss_integral hf ψ hb σ) ((Packing.integrable_norm_sq ψ σ).const_mul _)
            ((hq σ).mono fun _ h => h.2)
    _ = m := by simp only [integral_const_mul,← Finset.mul_sum]; exact (congrArg (m*·) hp.1).trans (mul_one _)

lemma loss_cell (w : Mask d) (ψ : Sector g n) (D : Set (Pt d)) (h : ℝ) (b : Cell d t) :
    w.lossIn ψ D (Kac.unitCell h b) = sharpCount ψ D h b - w.amount ψ h b := by
  unfold lossIn amount
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold Kac.particlesOn
  rw [show countIn (Kac.unitCell h b) (fiber a true) =
    (fun x => Tensor.site (Kac.unitCell h b) (x ∘ left (frame (fiber a true)))) from
      funext (localCount_eq _ _ _)]

end QuantumVDW.Corridor.Mask
