module

public import QuantumVDW.ChannelLimit

/-!
# Strong convergence of the measured waves
## version 0.10 — 20261226. Dominated convergence of the derivative terms gives a Sobolev limit. We identify its value almost everywhere, so all occupation observables are retained.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Walls
open Measurement Truncate Center

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
  {d n l R j : ℕ}

lemma square_cauchy {f : ℕ → Position d n → ℂ} (hf : ∀ k, MemLp (f k) 2 volume)
    (ht : ∀ x, ∃ a, Tendsto (fun k => f k x) atTop (𝓝 a))
    {B : Position d n → ℝ} (hb : Integrable B) (hd : ∀ k x, ‖f k x‖^2 ≤ B x) :
    Tendsto (fun p : ℕ × ℕ => ∫ x, ‖f p.1 x - f p.2 x‖^2) atTop (𝓝 0) := by
  have h1 : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have h2 : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
    rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have hm (p : ℕ × ℕ) : AEStronglyMeasurable (fun x => ‖f p.1 x - f p.2 x‖^2) volume :=
    (Tensor.integrable_sq ((hf p.1).sub (hf p.2))).aestronglyMeasurable
  have he : Tendsto (fun p : ℕ × ℕ => ∫ x, ‖f p.1 x - f p.2 x‖^2) atTop
      (𝓝 (∫ _ : Position d n, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 4 * B x)
      (.of_forall hm) (.of_forall fun p => .of_forall fun x => ?_) (hb.const_mul 4)
      (.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans ?_
      nlinarith [hd p.1 x,hd p.2 x,sq_nonneg (‖f p.1 x‖ - ‖f p.2 x‖)]
    · obtain ⟨a,ha⟩ := ht x
      simpa using (((ha.comp h1).sub (ha.comp h2)).norm.pow 2)
  simpa using he

lemma two_sq (a b : ℂ) : ‖a+b‖^2 ≤ 2 * ‖a‖^2 + 2 * ‖b‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma measured_limit (M : Field d n I) {F : (I → Fin 2) → Z} (hf : Reads M.loc R j F)
    (z : Z) (ψ : Wave d n l) {L : ℕ → ℝ}
    (hw : ∀ k, Multiplier (channel F (noise k) M.value z) 1 (L k)) :
    ∃ φ : Wave d n l,
      (∀ σ, ∀ᵐ x, φ.val σ x = channel F 0 M.value z x * ψ.val σ x) ∧
      Tendsto (fun k => (mulSmooth ψ (hw k)).kinetic) atTop (𝓝 φ.kinetic) := by
  let f := fun k => mulSmooth ψ (hw k)
  have hl (σ) (x) : Tendsto (fun k => (f k).val σ x) atTop
      (𝓝 ((channel F 0 M.value z x : ℂ) * ψ.val σ x)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp (root_lim F z (M.value x))).mul_const _
  have hu k σ x : ‖(f k).val σ x‖^2 ≤ ‖ψ.val σ x‖^2 := by
    have ha := (hw k).bound x
    change ‖(channel F (noise k) M.value z x : ℂ) * ψ.val σ x‖^2 ≤ _
    rw [norm_sq_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [(abs_le.mp ha).1,(abs_le.mp ha).2])
  have hmass : Tendsto (fun p : ℕ × ℕ => (Center.diff (f p.1) (f p.2)).mass) atTop (𝓝 0) := by
    have he (σ) := square_cauchy (f := fun k => (f k).val σ) (fun k => (f k).square σ)
      (fun x => ⟨_,hl σ x⟩) (Packing.integrable_norm_sq ψ σ) (fun k x => hu k σ x)
    simp only [Wave.mass,diff_val]
    simpa using tendsto_finsetSum Finset.univ (fun σ _ => he σ)
  have hg (σ) (i : Fin n) (a : Fin d) :
      Tendsto (fun p : ℕ × ℕ =>
        ∫ x, ‖(f p.1).grad σ i a x - (f p.2).grad σ i a x‖^2) atTop (𝓝 0) := by
    obtain ⟨K,hK,hb⟩ := uniform_derivative F M hf (dir i a)
    let B := fun x => 2 * ‖ψ.grad σ i a x‖^2 + 2*K * ‖ψ.val σ x‖^2
    have hi : Integrable B := ((Localization.integrable_grad_sq ψ σ i a).const_mul 2).add
      ((Packing.integrable_norm_sq ψ σ).const_mul _)
    refine square_cauchy (f := fun k => (f k).grad σ i a) (fun k => (f k).gradSquare σ i a)
      (fun x => ?_) hi ?_
    · obtain ⟨c,hc⟩ := channel_deriv_lim F M z x (dir i a)
      have h0 := Complex.continuous_ofReal.continuousAt.tendsto.comp (root_lim F z (M.value x))
      have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp hc
      exact ⟨_,(h0.mul_const (ψ.grad σ i a x)).add (h1.mul_const (ψ.val σ x))⟩
    · intro k x
      change ‖(channel F (noise k) M.value z x : ℂ) * ψ.grad σ i a x +
        (fderiv ℝ (channel F (noise k) M.value z) x (dir i a) : ℂ) * ψ.val σ x‖^2 ≤ _
      refine (two_sq _ _).trans ?_
      rw [norm_sq_mul,norm_sq_mul]
      have ha := (hw k).bound x
      have he : channel F (noise k) M.value z x ^ 2 ≤ 1 := by
        nlinarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
      unfold B
      linarith [mul_le_mul_of_nonneg_right he (sq_nonneg ‖ψ.grad σ i a x‖),
        mul_le_mul_of_nonneg_right (hb k z x) (sq_nonneg ‖ψ.val σ x‖)]
  have hkin : Tendsto (fun p : ℕ × ℕ => (Center.diff (f p.1) (f p.2)).kinetic) atTop (𝓝 0) := by
    simp only [Wave.kinetic,diff_grad]
    simpa using tendsto_finsetSum Finset.univ fun σ _ => tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun a _ => hg σ i a
  obtain ⟨φ,hφ,hφ'⟩ := wave_limit f hmass hkin
  refine ⟨φ,fun σ => ?_,?_⟩
  · obtain ⟨u,hu',ha⟩ := subseq f φ σ (hφ σ)
    filter_upwards [ha] with x hx
    exact tendsto_nhds_unique hx ((hl σ x).comp hu'.tendsto_atTop)
  · have he (ξ : Wave d n l) : ξ.kinetic = ∑ σ, ∑ i, ∑ a, ‖gradient ξ σ i a‖^2 := by
      simp only [Wave.kinetic,Center.gradient,Center.norm2]
    simp_rw [he]
    exact tendsto_finsetSum _ fun σ _ => tendsto_finsetSum _ fun i _ =>
      tendsto_finsetSum _ fun a _ => (hφ' σ i a).norm.pow 2

end QuantumVDW.Walls
