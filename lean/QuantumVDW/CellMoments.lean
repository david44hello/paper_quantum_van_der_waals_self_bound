module

public import QuantumVDW.LinkEstimate

/-!
# Occupation moments for a trial wave
## version 0.10 — 20261226. Hard-core packing controls the population of an individual cell. The mean squared error controls the deviation averaged over the whole seed.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Kac GridCut Corridor Slice Packing
variable {d n : ℕ} {g : Gas d} {h ρ s η : ℝ} {D : Set (Pt d)} {ψ : Sector g n}

def variance (ψ : Sector g n) (h ρ : ℝ) (b : Site d) :=
  meanPotential ψ (fun x => (number h b x - ρ)^2)

lemma number_bm (h : ℝ) (b : Site d) : BM (number h b : Position d n → ℝ) := by
  classical
  have he : (number h b : Position d n → ℝ) =
      fun x => ∑ i, (box h b).indicator (fun _ => (1:ℝ)) (x i) := by
    funext x
    simp only [number,occupants,selected,indicator_apply,← Finset.sum_filter,Finset.sum_const,
      nsmul_eq_mul,mul_one]
  rw [he]
  exact BM.sum _ fun i _ =>
    ((BM.const 1).indicator (measurable_box _ _)).comp (measurable_pi_apply i)

lemma var_int (ψ : Sector g n) (h ρ : ℝ) (b : Site d) :
    finitePotential ψ (fun x => (number h b x - ρ)^2) := by
  have hb := (number_bm (n := n) h b).sub (BM.const ρ)
  simp only [sq]
  exact Tensor.integrable_bm ψ (hb.mul hb)

lemma number_cap (hh : 0 < h) (b : Site d) {x : Position d n} (hx : separated x) :
    number h b x ≤ cellCount d h := by
  refine card_le_cellCount hx (occupants h b x) (fun j => h*b j) hh.le ?_
  intro i hi j
  have hb := (mem_selected.mp hi) j (mem_univ j)
  exact ⟨hb.1,hb.2.le⟩

lemma pop_range (hh : 0 < h) (hp : g.normalized D ψ) (b : Site d) :
    population ψ h b ∈ Icc 0 (cellCount d h) := by
  unfold population meanPotential
  refine ⟨Finset.sum_nonneg fun i _ => integral_nonneg
    fun x => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _),?_⟩
  have hi := Tensor.integrable_bm ψ (number_bm h b)
  calc _ ≤ ∑ σ, ∫ x, cellCount d h * ‖ψ.val σ x‖^2 := by
          refine Finset.sum_le_sum fun σ _ =>
            integral_mono_ae (hi σ) ((integrable_norm_sq ψ σ).const_mul _) ?_
          filter_upwards [hp.2.1 σ] with x hx
          by_cases h0 : ψ.val σ x = 0
          · simp [h0]
          exact mul_le_mul_of_nonneg_right (number_cap hh b (hx h0).1) (sq_nonneg _)
    _ = cellCount d h := by
        simp only [integral_const_mul,← Finset.mul_sum]
        rw [show (∑ σ, ∫ x, ‖ψ.val σ x‖^2) = 1 from hp.1,mul_one]

lemma var_nonneg (ψ : Sector g n) (h ρ : ℝ) (b : Site d) : 0 ≤ variance ψ h ρ b := by
  unfold variance meanPotential
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma affine_variance (hp : g.normalized D ψ) (h ρ s : ℝ) (b : Site d) :
    2*s * (population ψ h b - ρ) ≤ variance ψ h ρ b + s^2 := by
  let f := fun x : Position d n => number h b x
  have hi := Tensor.integrable_bm ψ (number_bm h b)
  have hv := var_int ψ h ρ b
  have he σ :
      2*s * ((∫ x, f x * ‖ψ.val σ x‖^2) - ρ * ∫ x, ‖ψ.val σ x‖^2) ≤
        (∫ x, (f x-ρ)^2 * ‖ψ.val σ x‖^2) + s^2 * ∫ x, ‖ψ.val σ x‖^2 := by
    have h1 := (integrable_norm_sq ψ σ).const_mul ρ
    have h2 := (integrable_norm_sq ψ σ).const_mul (s^2)
    have h3 : Integrable fun x => f x * ‖ψ.val σ x‖^2 - ρ * ‖ψ.val σ x‖^2 := (hi σ).sub h1
    unfold f
    rw [← integral_const_mul (r := ρ),← integral_sub (hi σ) h1,← integral_const_mul,
      ← integral_const_mul,← integral_add (hv σ) h2]
    refine integral_mono (h3.const_mul _) ((hv σ).add h2) fun x => ?_
    dsimp only [f]
    linarith [mul_nonneg (sq_nonneg (number h b x - ρ - s)) (sq_nonneg ‖ψ.val σ x‖)]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun σ _ => he σ
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    show (∑ σ, ∫ x, ‖ψ.val σ x‖^2) = 1 from hp.1,mul_one] at ht
  exact ht

variable {Ω : Type} [Fintype Ω] {N : Ω → ℕ} {χ : ∀ i, Sector g (N i)}
  {U : Ω → Set (Pt d)} {w : Law Ω} {S : Ω → Finset (Site d)}

theorem mean_error (hp : ∀ i, g.normalized (U i) (χ i)) (he : 0 < η)
    (hz : sumSeed w S (fun i => variance (χ i) h ρ) ≤ η^2 * mass w S) :
    |sumSeed w S (fun i => population (χ i) h) - ρ * mass w S| ≤ η * mass w S := by
  have hb (s : ℝ) :
      2*s * (sumSeed w S (fun i => population (χ i) h) - ρ * mass w S) ≤
        sumSeed w S (fun i => variance (χ i) h ρ) + s^2 * mass w S := by
    unfold sumSeed mass
    rw [← Law.mul,← Law.sub,← Law.mul,← Law.mul,← Law.add]
    refine w.mono fun i => ?_
    have hj := Finset.sum_le_sum (s := S i) fun b _ => affine_variance (hp i) h ρ s b
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      Finset.sum_const,nsmul_eq_mul,mul_comm _ ρ,mul_comm _ (s^2)] at hj
    exact hj
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ he
    linarith [hb (-η)]
  · apply le_of_mul_le_mul_left _ he
    linarith [hb η]

end QuantumVDW.Glue
