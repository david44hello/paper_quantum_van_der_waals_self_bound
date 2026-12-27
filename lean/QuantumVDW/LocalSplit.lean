module

public import QuantumVDW.LocalCharge
public import QuantumVDW.Potentials

/-!
# Energy comparison with independent Dirichlet cells
## version 0.10 — 20261226. The local reference force and the true interaction may differ on every pair.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Slice
variable {d N : ℕ} {g : Gas d} {v u : Pt d → ℝ} {R R' : ℝ}
variable {Z : Type*} [Fintype Z] [DecidableEq Z]

theorem local_split (hv : IsShortForce v R) (hu : IsShortForce u R')
    {ψ : Sector g N} {a : Fin N → Z} (hp : grouped g ψ a)
    (D : Z → Set (Pt d)) (F : Z → ℝ)
    (hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → ∀ i, x i ∈ D (a i))
    (hf : ∀ z, ∀ χ : Sector g (fiber a z).card, g.normalized (D z) χ → F z ≤ g.energy v χ)
    (c : ℝ) (hc : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → sameBox v a x - interaction u x ≤ c) :
    (∑ z, F z) * ψ.mass ≤ g.energy u ψ + c * ψ.mass := by
  let q := fun z σ => charge g v ψ (left (frame (fiber a z))) σ
  have hint (z) (σ) : Integrable (q z σ) := charge_integrable hv ψ hp.1 (left_injective _) σ
  have hl (z) : (F z - g.bottom v (fiber a z).card) * ψ.mass ≤ ∑ σ, ∫ x, q z σ x := by
    refine subsystem_charge hv _ (restricts_fiber hp z) (fun σ => ?_) (hf z)
    filter_upwards [hs σ] with x hx hne i
    have he : a (left (frame (fiber a z)) i) = z := (Finset.mem_filter.mp (left_mem _ i)).2
    simpa only [he] using hx hne (left (frame (fiber a z)) i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun z _ => hl z
  rw [← Finset.sum_mul, Finset.sum_sub_distrib,Finset.sum_comm] at hsum
  obtain ⟨_,hb⟩ := hu.finiteRange
  have hi := Localization.pairIntegrable_of_finiteRange hb hu.measurable ψ hp.1
  let E := sumBottom g v a
  have htot : (∑ σ, ∑ z, ∫ x, q z σ x) ≤ g.energy u ψ + c * ψ.mass - E * ψ.mass := by
    have hconst : finitePotential ψ (fun _ => c) := fun σ =>
      (Packing.integrable_norm_sq ψ σ).const_mul c
    have he : meanPotential ψ (fun _ => c) = c * ψ.mass := by
      simp only [meanPotential,Wave.mass,integral_const_mul,Finset.mul_sum]
    rw [← he, ← total_identity ψ hi hconst]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [← integral_finsetSum _ (fun z _ => hint z σ)]
    have h1 : Integrable (fun x => g.K * (∑ i, ∑ j, ‖ψ.grad σ i j x‖ ^ 2)) :=
      (kinetic_integrable ψ (@id (Fin N)) σ).const_mul _
    have h2 := ((hi σ).add (hconst σ)).sub ((Packing.integrable_norm_sq ψ σ).const_mul E)
    refine integral_mono_ae (integrable_finsetSum _ (fun z _ => hint z σ)) (h1.add h2) ?_
    filter_upwards [hc σ] with x hx
    simp only [q, sum_charge,E]
    by_cases h0 : ψ.val σ x = 0
    · simp [h0]
    · linarith [mul_le_mul_of_nonneg_right (hx h0) (sq_nonneg ‖ψ.val σ x‖)]
  have he := hsum.trans htot
  unfold E sumBottom at he
  linarith

end QuantumVDW.Slice
