module

public import QuantumVDW.SampleLaw

/-!
# Energy cost of reading a function of the visible components
## version 0.10 — 20261226. The estimate holds for a normalized trial and includes the integration in all spatial and spin coordinates.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Walls
open Truncate Slice Measurement

variable {d n R j : ℕ} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {g : Gas d} {ψ : Sector g n} {D : Set (Pt d)} {ε B C L : ℝ}

namespace Field
variable (M : Field d n I)

lemma multipliers (F : (I → Fin 2) → Z) (he : 0 < ε) :
    ∃ L : ℝ, ∀ z, Multiplier (channel F ε M.value z) 1 L := by
  obtain ⟨A,hA⟩ := M.bounded
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0).1
  have hs (z : Z) : Continuous (fderiv ℝ (amplitude F ε z)) :=
    (smooth F he z).continuous_fderiv (by simp)
  have hc (z) := (isCompact_closedBall (0 : I → ℝ) A).exists_bound_of_continuousOn
    (hs z).continuousOn
  choose b hb using hc
  let T := ∑ z, |b z|
  have ht : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨T*A,fun z => ⟨(smooth F he z).comp M.regular,fun x => ?_,fun x => ?_⟩⟩
  · have hl := Finset.single_le_sum (f := fun z => amplitude F ε z (M.value x)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ z)
    rw [squares F he] at hl
    change |amplitude F ε z (M.value x)| ≤ 1
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  · rw [channel,fderiv_comp x ((smooth F he z).differentiable (by simp) _)
      (M.regular.differentiable (by simp) _)]
    have hm : M.value x ∈ Metric.closedBall (0 : I → ℝ) A := by
      simpa using (hA x).1
    have hb' : b z ≤ T := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun z => |b z|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((hb z _ hm).trans hb') (hA x).2 (norm_nonneg _) ht)

lemma channel_sum (F : (I → Fin 2) → Z) (he : 0 < ε) (x : Position d n) :
    ∑ z, channel F ε M.value z x ^ 2 = 1 := squares F he _

lemma channel_symm (F : (I → Fin 2) → Z) (ε : ℝ) (z : Z) (π : Equiv.Perm (Fin n))
    (x : Position d n) : channel F ε M.value z (x ∘ π) = channel F ε M.value z x := by
  simp only [channel,Function.comp_apply,M.symmetric]

lemma integral_cost {F : (I → Fin 2) → Z} (hw : ∀ z, Multiplier (channel F ε M.value z) 1 L)
    (hp : g.normalized D ψ) {T : ℝ} (R j : ℕ)
    (hs : ∀ x : Position d n, separated x →
      (∑ i, ∑ a, ∑ z, fderiv ℝ (channel F ε M.value z) x (dir i a)^2) ≤
        T * M.expectedArea R j x) :
    Localization.cost (channel F ε M.value) ψ ≤ T * area (M.law hp) (M.walls R) M.sites R j := by
  let f := channel F ε M.value
  rw [M.area_eq hp,meanPotential,Finset.mul_sum,Localization.cost]
  refine Finset.sum_le_sum fun σ _ => ?_
  let Q := fun i a x => (∑ z, fderiv ℝ (f z) x (dir i a)^2) * ‖ψ.val σ x‖^2
  have hi (i a) : Integrable (Q i a) := Localization.integrable_cost hw ψ σ _
  have hj i := integrable_finsetSum Finset.univ fun a _ => hi i a
  have hk := (Tensor.integrable_bm ψ (M.area_bm R j) σ).const_mul T
  change (∑ i, ∑ a, ∫ x, Q i a x) ≤ _
  simp_rw [← integral_finsetSum _ (fun a _ => hi _ a)]
  rw [← integral_finsetSum _ (fun i _ => hj i),← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ => hj i) hk ?_
  filter_upwards [hp.2.1 σ] with x hx
  simp only [Q,← Finset.sum_mul,← mul_assoc]
  by_cases h0 : ψ.val σ x = 0
  · simp [h0]
  exact mul_le_mul_of_nonneg_right (hs x (hx h0).1) (sq_nonneg _)

theorem visible_cost : ∃ K ≥ 0, ∀ (d n R j : ℕ)
    (I Z : Type) [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    (M : Field d n I) (F : (I → Fin 2) → Z), Reads M.loc R j F →
    ∀ B C, 0 ≤ B → 0 ≤ C → (∀ x, separated x → budget M.value B C x) →
    ∀ ε > 0, ∀ (g : Gas d) (D : Set (Pt d)) (ψ : Sector g n) (hp : g.normalized D ψ),
      Localization.cost (channel F ε M.value) ψ ≤
        B*C*K * area (M.law hp) (M.walls R) M.sites R j := by
  obtain ⟨K,hK,H⟩ := visible_fisher
  refine ⟨K,hK,?_⟩
  intro d n R j I Z _ _ _ _ M F hf B C hB hC hb ε he g D ψ hp
  obtain ⟨_,hw⟩ := M.multipliers F he
  refine M.integral_cost hw hp R j fun x hx => ?_
  have hs : ∀ i, 0 < M.value x i → M.loc i ∈ M.occupied (M.positive x) :=
    fun i hi => Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  have hk := H d R j I Z M.loc M.injective F hf (M.value x) _ hs
  rw [mul_assoc (B*C)]
  exact (channel_cost he F M.regular x hB (hb x hx)).trans
    (mul_le_mul_of_nonneg_left hk (mul_nonneg hB hC))

end Field
end QuantumVDW.Walls
