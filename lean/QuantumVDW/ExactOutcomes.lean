module

public import QuantumVDW.MeasuredLimit

/-!
# Exact outcomes of the visible-wall measurement
## version 0.10 — 20261226. Give a zero-mass outcome the original wave. All weighted observables and the kinetic estimate are unchanged by this choice.
-/

@[expose] public section
open Set MeasureTheory Filter Topology
noncomputable section
namespace QuantumVDW.Walls.Field
open Measurement Truncate Slice

variable {d n R j : ℕ} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {g : Gas d} {ψ : Sector g n} {D : Set (Pt d)}
    (M : Field d n I) (F : (I → Fin 2) → Z)

lemma raw_sum (ψ : Sector g n) {f : Position d n → ℝ} (hf : finitePotential ψ f) :
    ∑ z, M.raw F ψ z f = meanPotential ψ f := by
  have hi z σ : Integrable (fun x => partitionProb label F (M.value x) z *
      (f x * ‖ψ.val σ x‖^2)) := by
    refine (hf σ).norm.mono' ((M.prob_bound F z).meas.aestronglyMeasurable.mul (hf σ).1) ?_
    refine .of_forall fun x => ?_
    simp only [norm_mul,Real.norm_eq_abs]
    rw [abs_of_nonneg (prob_nn F _ _)]
    have he : partitionProb label F (M.value x) z ≤ 1 := by
      rw [← prob_total F (M.value x)]
      exact Finset.single_le_sum (fun a _ => prob_nn F _ a) (Finset.mem_univ z)
    exact mul_le_of_le_one_left (by positivity) he
  unfold raw meanPotential
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [mul_assoc]
  rw [← integral_finsetSum _ fun z _ => hi z σ]
  simp only [← Finset.sum_mul,prob_total,one_mul]

lemma raw_value (z : Z) {φ : Sector g n}
    (hval : ∀ σ, ∀ᵐ x, φ.val σ x = channel F 0 M.value z x * ψ.val σ x)
    (f : Position d n → ℝ) : meanPotential φ f = M.raw F ψ z f := by
  unfold raw meanPotential
  refine Finset.sum_congr rfl fun σ _ => integral_congr_ae ?_
  filter_upwards [hval σ] with x hx
  simp only [hx,norm_sq_mul,channel,Function.comp_apply,unperturbed]
  ring

lemma normalize_exact (z : Z) (hp : g.normalized D ψ) {φ : Sector g n}
    (hval : ∀ σ, ∀ᵐ x, φ.val σ x = channel F 0 M.value z x * ψ.val σ x) :
    ∃ χ : Sector g n, g.normalized D χ ∧ φ.mass * χ.kinetic = φ.kinetic ∧
      ∀ f, φ.mass * meanPotential χ f = M.raw F ψ z f := by
  rcases (Localization.mass_nonneg φ).eq_or_lt with hz|h
  · refine ⟨ψ,hp,by rw [← hz,zero_mul,Localization.kinetic_eq_zero hz.symm],fun f => ?_⟩
    rw [← M.raw_value F z hval f,← mean_normalize φ f,← hz,zero_mul,zero_mul]
  refine ⟨Localization.normalize φ,?_,Localization.mass_mul_kinetic _,fun f =>
    (mean_normalize φ f).trans (M.raw_value F z hval f)⟩
  refine ⟨Localization.mass_normalize h,fun σ => ?_,fun π σ => ?_⟩
  · filter_upwards [hval σ,hp.2.1 σ] with x hx hy hn
    have ht : φ.val σ x ≠ 0 := right_ne_zero_of_mul hn
    rw [hx] at ht
    exact hy (right_ne_zero_of_mul ht)
  · have he := Tensor.ae_perm π (hval (spinIndex g n (σ ∘ π)))
    filter_upwards [he,hval (spinIndex g n σ),hp.2.2 π σ] with x hx hy hz
    unfold Localization.normalize
    rw [scale_val,scale_val,hx,hy,hz,M.channel_symm]
    ring

def Exact (ψ : Sector g n) (P : Realization g n D Z) :=
  ∀ z, ∀ f : Position d n → ℝ, P.weight.weight z * meanPotential (P.state z) f = M.raw F ψ z f

lemma exact_assemble (hp : g.normalized D ψ) {φ : Z → Sector g n}
    (hval : ∀ z σ, ∀ᵐ x, (φ z).val σ x = channel F 0 M.value z x * ψ.val σ x) :
    ∃ P : Realization g n D Z, M.Exact F ψ P ∧
      (P.weight.mean fun z => (P.state z).kinetic) = ∑ z, (φ z).kinetic := by
  choose χ hc hk hh using fun z => M.normalize_exact F z hp (hval z)
  have hm (z) : (φ z).mass = M.raw F ψ z (fun _ => 1) := by
    rw [← Tensor.mean_one]
    exact M.raw_value F z (hval z) _
  have hsum : ∑ z, (φ z).mass = 1 := by
    simp_rw [hm]
    rw [M.raw_sum F ψ (Tensor.finite_one ψ),Tensor.mean_one,hp.1]
  let w : Law Z := ⟨fun z => (φ z).mass,fun z => Localization.mass_nonneg _,hsum⟩
  refine ⟨⟨w,χ,hc⟩,hh,?_⟩
  exact Finset.sum_congr rfl fun z _ => hk z

lemma exact_energy {P : Realization g n D Z} (he : M.Exact F ψ P)
    (hp : g.normalized D ψ) {v : Pt d → ℝ} {S : ℝ} (hv : IsShortForce v S) :
    (P.weight.mean fun z => g.energy v (P.state z)) =
      g.K * (P.weight.mean fun z => (P.state z).kinetic) + ψ.pair v := by
  have hi : finitePotential ψ (interaction v) :=
    Tensor.integrable_of_bounded hv.measurable hv.bounded hp
  have hpair : (P.weight.mean fun z => (P.state z).pair v) = ψ.pair v :=
    (Finset.sum_congr rfl (fun z _ => he z (interaction v))).trans (M.raw_sum F ψ hi)
  simp only [Gas.energy,Law.add,Law.mul,hpair]

end QuantumVDW.Walls.Field
