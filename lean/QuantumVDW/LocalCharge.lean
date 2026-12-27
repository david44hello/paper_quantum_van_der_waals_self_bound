module

public import QuantumVDW.SplitEnergy
public import QuantumVDW.Translate

/-!
# Subsystem energy with an imposed spatial support
## version 0.10 — 20261226. The lower bound now uses a local Dirichlet trial estimate for each assigned cell.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Slice

variable {d n m N : ℕ} {g : Gas d} {v : Pt d → ℝ} {R F : ℝ} {D : Set (Pt d)}

theorem supported_energy {χ : Sector g n} (hc : Physical g χ)
    (hs : ∀ σ, ∀ᵐ x, χ.val σ x ≠ 0 → ∀ i, x i ∈ D)
    (hf : ∀ ψ : Sector g n, g.normalized D ψ → F ≤ g.energy v ψ) :
    F * χ.mass ≤ g.energy v χ := by
  rcases (Localization.mass_nonneg χ).eq_or_lt with hz|hp
  · rw [← hz,mul_zero,Gas.energy,Localization.kinetic_eq_zero hz.symm,
      Localization.pair_eq_zero hz.symm,mul_zero,zero_add]
  have hu : g.normalized D (Localization.normalize χ) := by
    refine ⟨Localization.mass_normalize hp, fun σ => ?_,fun π σ => ?_⟩
    · filter_upwards [hc.1 σ,hs σ] with x hx hy hne
      exact ⟨hx (right_ne_zero_of_mul hne),hy (right_ne_zero_of_mul hne)⟩
    · filter_upwards [hc.2 π σ] with x hx
      unfold Localization.normalize
      rw [Truncate.scale_val,hx,Truncate.scale_val]
      ring
  rw [mul_comm, ← Localization.mass_mul_energy]
  exact mul_le_mul_of_nonneg_left (hf _ hu) hp.le

theorem subsystem_charge (hv : IsShortForce v R) (e : Frame n m N) {ψ : Sector g N}
    (hr : Restricts e g ψ)
    (hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → ∀ i, x (left e i) ∈ D)
    (hf : ∀ χ : Sector g n, g.normalized D χ → F ≤ g.energy v χ) :
    (F - g.bottom v n) * ψ.mass ≤ ∑ σ, ∫ z, charge g v ψ (left e) σ z := by
  let c := F - g.bottom v n
  let q := fun σ z => charge g v ψ (left e) σ z - c * ‖ψ.val σ z‖ ^ 2
  have hi (σ) := charge_integrable hv ψ hr.1 (left_injective e) σ
  have hj (σ) := (Packing.integrable_norm_sq ψ σ).const_mul c
  have hq (σ) : Integrable (q σ) := (hi σ).sub (hj σ)
  have he : (∑ σ, ∫ z, q σ z) = (∑ σ, ∫ z, charge g v ψ (left e) σ z) - c * ψ.mass := by
    simp only [q,integral_sub (hi _) (hj _),integral_const_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum,Wave.mass]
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
  have hb := supported_energy hχ hsup hf
  have heq (k : Fin (g.spin ^ n)) (x : Position d n) :
      q (spin g e τ k) (combine e x y) = charge g v χ id k x - c * ‖χ.val k x‖ ^ 2 := by
    have hx : combine e x y ∘ left e = x := by funext i; simp
    simp only [q,charge,hval,hgrad,hx,val,grad,Function.comp_id,id_eq]
  simp_rw [heq]
  have hs1 (k) := charge_integrable hv χ hχ.1 Function.injective_id k
  have hs2 (k) := (Packing.integrable_norm_sq χ k).const_mul c
  simp only [integral_sub (hs1 _) (hs2 _),integral_const_mul,Finset.sum_sub_distrib,
    charge_total hv χ hχ,← Finset.mul_sum]
  change 0 ≤ g.energy v χ - g.bottom v n * χ.mass - c * χ.mass
  unfold c
  linarith

end QuantumVDW.Slice
