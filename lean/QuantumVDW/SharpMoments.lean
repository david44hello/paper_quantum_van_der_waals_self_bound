module

public import QuantumVDW.CellReference

/-!
# Sharp local occupations and their moments
## version 0.10 — 20261226. Write the cell estimate in the variables of the interaction comparison.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Kac Slice Glue Wide
variable {d n : ℕ} {g : Gas d} {ψ : Sector g n} {U : Set (Pt d)}
  {α μ r c h ε : ℝ}

def second (ψ : Sector g n) (h : ℝ) (b : Site d) := variance ψ h 0 b
def diff (ψ : Sector g n) (h : ℝ) (b a : Site d) :=
  meanPotential ψ (fun x => (number h b x - number h a x)^2)
def penalty (ψ : Sector g n) (h c r : ℝ) (b : Site d) :=
  meanPotential ψ (fun x => localCost (h^d) c r (number h b x))

lemma second_nn (ψ : Sector g n) (h : ℝ) (b : Site d) : 0 ≤ second ψ h b :=
  var_nonneg _ _ _ _

lemma second_int (ψ : Sector g n) (h : ℝ) (b : Site d) :
    finitePotential ψ (fun x => number h b x ^ 2) := by
  simpa only [sub_zero] using var_int ψ h 0 b

lemma diff_int (ψ : Sector g n) (h : ℝ) (b a : Site d) :
    finitePotential ψ (fun x => (number h b x - number h a x)^2) := by
  have hb := (number_bm (n := n) h b).sub (number_bm h a)
  simp only [sq]
  exact Tensor.integrable_bm ψ (hb.mul hb)

lemma penalty_int (ψ : Sector g n) (h c r : ℝ) (b : Site d) :
    finitePotential ψ (fun x => localCost (h^d) c r (number h b x)) := by
  intro σ
  refine integrate_selection (f := fun s x =>
    localCost (h^d) c r s.card * ‖ψ.val σ x‖^2) (measurable_box h b) fun s => ?_
  exact (Packing.integrable_norm_sq ψ σ).const_mul _

lemma variance_eq (hp : g.normalized U ψ) (h ρ : ℝ) (b : Site d) :
    variance ψ h ρ b = second ψ h b - 2*ρ * population ψ h b + ρ^2 := by
  have hi := Tensor.integrable_bm ψ (number_bm h b)
  have he σ : (∫ x, (number h b x - ρ)^2 * ‖ψ.val σ x‖^2) =
      (∫ x, (number h b x)^2 * ‖ψ.val σ x‖^2) - 2*ρ * (∫ x, number h b x * ‖ψ.val σ x‖^2) +
        ρ^2 * ∫ x, ‖ψ.val σ x‖^2 := by
    have h1 := second_int ψ h b σ
    have h2 := (hi σ).const_mul (2*ρ)
    have h3 := (Packing.integrable_norm_sq ψ σ).const_mul (ρ^2)
    have h4 : Integrable fun x => number h b x ^ 2 * ‖ψ.val σ x‖^2 -
        2*ρ * (number h b x * ‖ψ.val σ x‖^2) := h1.sub h2
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub h1 h2,← integral_add h4 h3]
    exact integral_congr_ae (.of_forall fun x => by ring)
  simp only [variance,second,population,meanPotential,sub_zero,he,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.mul_sum, show (∑ σ, ∫ x, ‖ψ.val σ x‖^2) = 1 from hp.1,mul_one]

lemma int_add {f g : Position d n → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x => f x + g x) := hf.add hg

lemma cell_formula (hp : g.normalized U ψ) (h x c α μ r : ℝ) (b : Site d) :
    cellExcess g h c α μ r ψ b =
      (one g x h ψ b + two ψ g.φ h b b / 2) +
        ((μ-x)*population ψ h b + α/(2*h^d)*second ψ h b + penalty ψ h c r b) := by
  have hc : Core ψ := fun σ => (hp.2.1 σ).mono fun _ hx hn => (hx hn).1
  have hi := Tensor.integrable_bm ψ (number_bm h b)
  have he σ :
      (∫ y, excess g (h^d) c α μ r ψ σ (occupants h b y) y) =
      ((∫ y, freePart g x h ψ σ b y) +
        (∫ y, links g.φ h b b y * ‖ψ.val σ y‖^2)/2) +
      ((μ-x) * (∫ y, number h b y * ‖ψ.val σ y‖^2) +
        α/(2*h^d) * (∫ y, number h b y ^ 2 * ‖ψ.val σ y‖^2) +
          ∫ y, localCost (h^d) c r (number h b y) * ‖ψ.val σ y‖^2) := by
    have h1 := freePart_int g x h ψ σ b
    have h2 := (links_int g.short hc h b b σ).div_const 2
    have h3 := (hi σ).const_mul (μ-x)
    have h4 := (second_int ψ h b σ).const_mul (α/(2*h^d))
    have h5 := penalty_int ψ h c r b σ
    rw [← integral_div,← integral_const_mul,← integral_const_mul,← integral_add h1 h2,
      ← integral_add h3 h4,← integral_add (int_add h3 h4) h5,← integral_add (int_add h1 h2) (int_add (int_add h3 h4) h5)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have ho := ordered g.short.even y (occupants h b y)
    change links g.φ h b b y = _ at ho
    simp only [excess,localNet,net,gradPart,floorEnergy,freePart,Finset.sum_sub_distrib,
      Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,ho,number]
    ring
  simp only [cellExcess,he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,one,two,
    second,variance,population,penalty,meanPotential,sub_zero]

end QuantumVDW.Corridor
