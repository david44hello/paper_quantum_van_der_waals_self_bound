module

public import QuantumVDW.KacPairs
public import QuantumVDW.Potentials

/-!
# Uniform attraction bounds for cells
## version 0.10 — 20261226. The upper estimate uses arbitrary occupations. The lower estimate uses the same occupation in each cell.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut

variable {d t n k m : ℕ} {h δ γ α : ℝ} {J : Pt d → ℝ} {g : Gas d}

lemma bilinear_upper (hJ : IsLongForce J) (hδ : 0 < δ) (h1 : δ ≤ 1) (a : Fin n → Cell d t) :
    bilinear true J δ a ≤ total true J δ * ∑ b, count a b ^ 2 := by
  let u := coeff (t := t) true J δ
  let F := fun b c => u b c * count a b ^ 2
  let G := fun b c => u b c * count a c ^ 2
  have hF : (∑ b, ∑ c, F b c) ≤ total true J δ * ∑ b, count a b ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    unfold F
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row_le hJ hδ h1 true b) (sq_nonneg _)
  have hG : (∑ b, ∑ c, G b c) ≤ total true J δ * ∑ b, count a b ^ 2 := by
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    unfold G
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (column_le hJ hδ h1 true c) (sq_nonneg _)
  have he : 2 * bilinear true J δ a ≤ (∑ b, ∑ c, F b c) + ∑ b, ∑ c, G b c := by
    unfold bilinear
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => ?_
    unfold F G u
    linarith [mul_nonneg (coeff_nn hJ hδ true b c) (sq_nonneg (count a b - count a c))]
  linarith

theorem upper (hJ : IsLongForce J) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h ≤ 1)
    {a : Fin n → Cell d t} {x : Position d n} (ha : ∀ i, Fits h (a i) (x i)) :
    interaction (scaled J γ) x ≤ total true J (γ*h) / (2*h^d) * ∑ b, count a b ^ 2 := by
  have he := (block_bounds hJ hg hh ha).2.trans (bilinear_upper hJ (by positivity) h1 a)
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith [show 0 ≤ h^d * (n * (γ^d * J 0)) by have := hJ.nonneg 0; positivity]

def filled (t n : ℕ) (h : ℝ) {N : ℕ} (x : Position d N) : Prop :=
  ∃ a : Fin N → Cell d t, (∀ i, Fits h (a i) (x i)) ∧ (∀ b, count a b = n)

def rebate (d t k n : ℕ) (J : Pt d → ℝ) (γ h : ℝ) : ℝ :=
  ((k:ℝ)^d * total false J (γ*h) * (n:ℝ)^2 / h^d -
    (t:ℝ)^d * n * (γ^d * J 0)) / 2

theorem lower (hJ : IsLongForce J) (hg : 0 < γ) (hh : 1 ≤ h) (h1 : γ*h ≤ 1)
    (hm : 4 / (γ*h) + 1 ≤ m) {x : Position d ((k+2*m)^d * n)}
    (ha : filled (k+2*m) n h x) :
    rebate d (k+2*m) k n J γ h ≤ interaction (scaled J γ) x := by
  obtain ⟨a,ha,hc⟩ := ha
  have he := (block_bounds hJ hg hh ha).1
  have ht := mul_le_mul_of_nonneg_right (total_lower hJ (by positivity) h1 hm false k)
    (sq_nonneg (n:ℝ))
  simp only [bilinear,hc,← sq,← Finset.sum_mul] at he
  have hs := ht.trans he
  rw [mul_comm (h^d)] at hs
  have hz := (div_le_iff₀ (by positivity : 0 < h^d)).mpr hs
  unfold rebate
  push_cast at hz ⊢
  linarith

lemma scaled_int {ψ : Sector g n} (hg : 0 < γ) (hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x) :
    Localization.PairIntegrable ψ (scaled g.J γ) := by
  obtain ⟨B,hB⟩ := g.long.bounded
  exact Localization.pairIntegrable_of_finiteRange (Packing.finiteRange_kac g.long hB hg)
    (measurable_const.mul (g.long.measurable.comp (measurable_const_smul γ))) ψ hs

theorem energy_eq {ψ : Sector g n} (hg : 0 < γ)
    (hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → separated x) (α : ℝ) :
    g.energy (g.potential α γ) ψ = g.energy g.φ ψ - α * ψ.pair (scaled g.J γ) := by
  have he : g.potential α γ = fun y => g.φ y - α * scaled g.J γ y := by
    ext y
    simp only [Gas.potential,scaled,mul_assoc]
  obtain ⟨B,hB⟩ := g.short.finiteRange
  have hi := Localization.pairIntegrable_of_finiteRange hB g.short.measurable ψ hs
  rw [Gas.energy,Gas.energy,add_sub_assoc,he]
  congr 1
  simp only [Wave.pair,Finset.mul_sum,← Finset.sum_sub_distrib,Packing.interaction_sub_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_const_mul,← integral_sub (hi σ) ((scaled_int hg hs σ).const_mul α)]
  exact integral_congr_ae (.of_forall fun x => by ring)

end QuantumVDW.Kac
