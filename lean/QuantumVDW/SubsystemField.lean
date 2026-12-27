module

public import QuantumVDW.LocalCharge
public import QuantumVDW.ProductMean

/-!
# Testing a subsystem by a bounded external field
## version 0.10 — 20261226. Pure-state bounds survive restriction to a subset of the particles. No regularity of the spatial support is required.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Slice
open Glue
variable {d n m N : ℕ} {g : Gas d} {v : Pt d → ℝ} {R F : ℝ} {D : Set (Pt d)}

lemma mean_scale (ψ : Sector g n) (f : Position d n → ℝ) (b : ℝ) :
    meanPotential (Truncate.scale b ψ) f = b ^ 2 * meanPotential ψ f := by
  simp only [meanPotential, Truncate.scale_val, Truncate.norm_sq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by ring)

lemma mean_normalize (ψ : Sector g n) (f : Position d n → ℝ) :
    ψ.mass * meanPotential (Localization.normalize ψ) f = meanPotential ψ f := by
  rcases (Localization.mass_nonneg ψ).eq_or_lt with hz|hp
  · rw [← hz,zero_mul]
    symm
    refine Finset.sum_eq_zero fun σ _ => integral_eq_zero_of_ae ?_
    filter_upwards [Localization.val_ae_zero hz.symm σ] with x hx
    simp [hx]
  rw [Localization.normalize,mean_scale,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel_left₀ hp.ne']

lemma supported_field {χ : Sector g n} (hc : Physical g χ)
    (hs : ∀ σ, ∀ᵐ x, χ.val σ x ≠ 0 → ∀ i, x i ∈ D)
    {f : Position d n → ℝ}
    (hf : ∀ ψ : Sector g n, g.normalized D ψ → F + meanPotential ψ f ≤ g.energy v ψ) :
    F * χ.mass + meanPotential χ f ≤ g.energy v χ := by
  rcases (Localization.mass_nonneg χ).eq_or_lt with hz|hp
  · rw [← mean_normalize χ f,← hz,mul_zero,zero_mul,Gas.energy,
      Localization.kinetic_eq_zero hz.symm,Localization.pair_eq_zero hz.symm,mul_zero]
  have hu : g.normalized D (Localization.normalize χ) := by
    refine ⟨Localization.mass_normalize hp, fun σ => ?_,fun π σ => ?_⟩
    · filter_upwards [hc.1 σ,hs σ] with x hx hy hne
      exact ⟨hx (right_ne_zero_of_mul hne),hy (right_ne_zero_of_mul hne)⟩
    · filter_upwards [hc.2 π σ] with x hx
      unfold Localization.normalize
      rw [Truncate.scale_val,hx,Truncate.scale_val]
      ring
  have hb := mul_le_mul_of_nonneg_left (hf _ hu) hp.le
  rwa [mul_add,mean_normalize,Localization.mass_mul_energy,mul_comm χ.mass F] at hb

def energyOn (g : Gas d) (v : Pt d → ℝ) (ψ : Sector g N) (a : Fin n → Fin N) :=
  (∑ σ, ∫ x, charge g v ψ a σ x) + g.bottom v n * ψ.mass

theorem subsystem_field (hv : IsShortForce v R) (e : Frame n m N) {ψ : Sector g N}
    (hr : Restricts e g ψ) {f : Position d n → ℝ} (hb : BM f)
    (hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → ∀ i, x (left e i) ∈ D)
    (hf : ∀ χ : Sector g n, g.normalized D χ → F + meanPotential χ f ≤ g.energy v χ) :
    F * ψ.mass + meanPotential ψ (fun x => f (x ∘ left e)) ≤ energyOn g v ψ (left e) := by
  let c := F - g.bottom v n
  let q := fun σ z => charge g v ψ (left e) σ z - c * ‖ψ.val σ z‖ ^ 2 -
    f (z ∘ left e) * ‖ψ.val σ z‖^2
  have hi (σ) := charge_integrable hv ψ hr.1 (left_injective e) σ
  have hj (σ) := (Packing.integrable_norm_sq ψ σ).const_mul c
  have hl : Measurable (fun x : Position d N => x ∘ left e) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (left e i)
  have hk := Tensor.integrable_bm ψ (hb.comp hl)
  have hij (σ) : Integrable fun z => charge g v ψ (left e) σ z - c * ‖ψ.val σ z‖ ^ 2 :=
    (hi σ).sub (hj σ)
  have hq (σ) : Integrable (q σ) := ((hi σ).sub (hj σ)).sub (hk σ)
  have he : (∑ σ, ∫ z, q σ z) = energyOn g v ψ (left e) -
      (F * ψ.mass + meanPotential ψ (fun x => f (x ∘ left e))) := by
    simp only [q,integral_sub (hij _) (hk _),integral_sub (hi _) (hj _),
      integral_const_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
    unfold energyOn meanPotential Wave.mass c
    ring
  rw [← sub_nonneg,← he,← Equiv.sum_comp (splitSpins g e)
    (fun σ => ∫ z, q σ z),Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun τ _ => ?_
  change 0 ≤ ∑ k, ∫ z, q (spin g e τ k) z
  simp_rw [fun σ => frame_integral e (hq σ)]
  rw [← integral_finsetSum _ (fun k _ => frame_integrable e (hq (spin g e τ k)))]
  refine integral_nonneg_of_ae ?_
  filter_upwards [exists_subsystem e ψ hr τ,ae_all_iff.mpr fun σ => ae_combine e (hs σ)]
    with y hy hy'
  obtain ⟨χ,hχ,hval,hgrad⟩ := hy
  have hsup (k) : ∀ᵐ x, χ.val k x ≠ 0 → ∀ i, x i ∈ D := by
    filter_upwards [hy' (spin g e τ k)] with x hx hne i
    rw [hval] at hne
    simpa only [combine_left] using hx hne i
  have hw := supported_field hχ hsup hf
  have heq (k : Fin (g.spin ^ n)) (x : Position d n) :
      q (spin g e τ k) (combine e x y) = charge g v χ id k x - c * ‖χ.val k x‖ ^ 2 -
        f x * ‖χ.val k x‖^2 := by
    have hx : combine e x y ∘ left e = x := by funext i; simp
    simp only [q,charge,hval,hgrad,hx,val,grad,Function.comp_id,id_eq]
  simp_rw [heq]
  have hs1 (k) := charge_integrable hv χ hχ.1 Function.injective_id k
  have hs2 (k) := (Packing.integrable_norm_sq χ k).const_mul c
  have hs3 := Tensor.integrable_bm χ hb
  have hs12 (k) : Integrable fun z => charge g v χ id k z - c * ‖χ.val k z‖^2 :=
    (hs1 k).sub (hs2 k)
  simp only [integral_sub (hs12 _) (hs3 _),integral_sub (hs1 _) (hs2 _),
    integral_const_mul,Finset.sum_sub_distrib,charge_total hv χ hχ,← Finset.mul_sum]
  change 0 ≤ g.energy v χ - g.bottom v n * χ.mass - c * χ.mass - meanPotential χ f
  unfold c
  linarith

end QuantumVDW.Slice
