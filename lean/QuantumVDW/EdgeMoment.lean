module

public import QuantumVDW.OutsideCost

/-!
# Completing the cut by all exposed neighbors of the retained cells
## version 0.10 — 20261226. The cross term contains only second moments of the retained cells. Completing it by further exposed neighbors can only increase it.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Kac Slice Glue Packing

variable {d n : ℕ} {g : Gas d} {ψ : Sector g n} {D T : Finset (Site d)}
  {α γ h R : ℝ} {v : Pt d → ℝ}

lemma full_net (hv : IsShortForce v R) (hp : Core ψ) (x : ℝ) :
    (∑ σ, ∫ y, localNet g v x ψ σ Finset.univ y) = x*n * ψ.mass - g.energy v ψ := by
  have he (σ) : (∫ y, localNet g v x ψ σ Finset.univ y) =
      x*n * (∫ y, ‖ψ.val σ y‖^2) - (∫ y, interaction v y * ‖ψ.val σ y‖^2) -
      g.K * ∑ i, ∑ j, ∫ y, ‖ψ.grad σ i j y‖^2 := by
    have h1 := (integrable_norm_sq ψ σ).const_mul (x*n)
    have h2 := potential_integrable hv ψ hp Function.injective_id σ
    have h3 := (kinetic_integrable ψ (@id (Fin n)) σ).const_mul g.K
    simp only [Function.comp_id,id_eq] at h2 h3
    have h4 i j := Localization.integrable_grad_sq ψ σ i j
    unfold localNet net gradPart
    have he (y : Position d n) : interaction v (y ∘ left (frame Finset.univ)) =
        interaction v y := interaction_frame _ _ _
    simp_rw [he]
    simp only [Finset.card_univ,Fintype.card_fin,sub_mul]
    rw [integral_sub (int_sub h1 h2) h3,integral_sub h1 h2,integral_const_mul,integral_const_mul]
    simp_rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h4 i j)),
      integral_finsetSum _ (fun j _ => h4 _ j)]
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,Wave.mass,Gas.energy,Wave.pair,Wave.kinetic]
  ring

lemma full_le_sharp (hv : IsShortForce v R) (hp : g.normalized (region h D) ψ) (x : ℝ) :
    x*n - g.energy v ψ ≤ sharp g v x ψ (region h D) := by
  have hc : Core ψ := fun σ => (hp.2.1 σ).mono fun _ hx hn => (hx hn).1
  have he := full_net hv hc x
  rw [hp.1,mul_one] at he
  rw [← he,sharp]
  refine Finset.sum_le_sum fun σ _ =>
    integral_mono_ae (localNet_int hv hc x σ _)
      (integrate_selection (measurable_region h D) (localNet_int hv hc x σ)) ?_
  filter_upwards [hp.2.1 σ] with y hy
  by_cases hz : ψ.val σ y = 0
  · have hl : gradPart ψ σ (selected (region h D) y) y ≤ gradPart ψ σ Finset.univ y :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp only [localNet,hz,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      mul_zero,zero_sub,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hl g.kinetic_pos.le
  · have ht : selected (region h D) y = Finset.univ :=
      Finset.eq_univ_of_forall fun i => mem_selected.mpr ((hy hz).2 i)
    simp only [ht,le_refl]

def expose (D : Finset (Site d)) (f : Site d → ℝ) (k : Site d) :=
  ∑ b ∈ D, if b+k ∉ D then f b else 0

def flux (g : Gas d) (α γ h : ℝ) (D : Finset (Site d)) (f : Site d → ℝ) :=
  ∑ k ∈ radiusSet d (reach γ h), linkFactor g α γ h k * expose D f k

lemma neighbor_complete (g : Gas d) (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h)
    (hd : Disjoint D T) {f : Site d → ℝ} (hf : ∀ i, 0 ≤ f i) (b : Site d) :
    ∑ a ∈ T, linkFactor g α γ h (b-a) * f b ≤
      ∑ k ∈ radiusSet d (reach γ h), linkFactor g α γ h k *
        (if b+k ∉ D then f b else 0) := by
  let S := T.image (fun a => a-b)
  let F := fun k => linkFactor g α γ h k * (if b+k ∉ D then f b else 0)
  have he : (∑ a ∈ T, linkFactor g α γ h (b-a) * f b) = ∑ k ∈ S, F k := by
    rw [Finset.sum_image (fun _ _ _ _ h => sub_left_inj.mp h)]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hn : a ∉ D := Finset.disjoint_left.mp hd.symm ha
    unfold F
    rw [add_sub_cancel,ite_eq_left hn,← neg_sub b a,factor_neg]
  rw [he]
  calc _ = ∑ k ∈ S ∩ radiusSet d (reach γ h), F k := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left fun k hk hn => ?_
          unfold F
          rw [linkFactor_zero g α hh hg (reach_ge hg hh)
            (fun h => hn (Finset.mem_inter.mpr ⟨hk,h⟩)),zero_mul]
    _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun k _ _ => ?_
          exact mul_nonneg (factors g ha hg hh k).1 (by split; exact hf _; exact le_rfl)

lemma cross_le (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h)
    (hd : Disjoint D T) (ψ : Sector g n) :
    crossMoment g α γ h ψ D T ≤ flux g α γ h D (second ψ h) / 2 := by
  rw [crossMoment,Finset.sum_comm,flux]
  simp only [expose,Finset.mul_sum]
  rw [Finset.sum_comm (s := radiusSet d (reach γ h)), Finset.sum_div]
  refine Finset.sum_le_sum fun b _ => ?_
  simp only [div_mul_eq_mul_div,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (neighbor_complete g ha hg hh hd (second_nn ψ h) b) (by norm_num)

end QuantumVDW.Corridor
