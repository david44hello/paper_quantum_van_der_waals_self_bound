module

public import QuantumVDW.ReferenceCell
public import QuantumVDW.LocalSplit
public import QuantumVDW.ShortBoundary

/-!
# Matching the attraction to the Dirichlet cell bound
## version 0.10 — 20261226. At an adjusted strength the same quadratic in the occupation occurs on both sides.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open Slice GridCut Packing Truncate

variable {d n t : ℕ} {g : Gas d} {h α γ B M : ℝ}

def adjusted (g : Gas d) (α γ h : ℝ) :=
  α * total true g.J (γ*h) * (room d g.r h / h^d)

lemma room_pos (g : Gas d) (hh : 0 < h) : 0 < room d g.r h := by
  have hr := zero_le_one.trans g.short.one_le
  unfold room
  positivity

lemma adjusted_nn (g : Gas d) (hα : 0 ≤ α) (hg : 0 < γ) (hh : 0 < h) :
    0 ≤ adjusted g α γ h := by
  have ht : 0 ≤ total true g.J (γ*h) :=
    integral_nonneg (fun _ => edge_nonneg g.long (mul_pos hg hh) _ _)
  exact mul_nonneg (mul_nonneg hα ht) (div_nonneg (room_pos g hh).le (by positivity))

lemma sum_floor (g : Gas d) (hh : 0 < h) (a : Fin n → Cell d t) (α γ μ : ℝ) :
    (∑ b, floorEnergy g h (adjusted g α γ h) μ (count a b)) =
      μ * n + α * (total true g.J (γ*h) / (2*h^d) * ∑ b, count a b ^ 2) -
        (t:ℝ)^d * (pv g.reference (adjusted g α γ h) μ * room d g.r h) := by
  have he : adjusted g α γ h / (2 * room d g.r h) = α * (total true g.J (γ*h) / (2*h^d)) := by
    have := room_pos g hh
    unfold adjusted
    field_simp
  have hc : Fintype.card (Cell d t) = t^d := by simp [Cell]
  simp only [floorEnergy, he, Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum, count_sum, Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul,Nat.cast_pow,mul_assoc]
  ring

def rawUpper (g : Gas d) (α γ h μ : ℝ) :=
  pv g.reference (adjusted g α γ h) μ * room d g.r h

def lost (d t : ℕ) (B R h : ℝ) := sizeCost d t h R⁻¹ * siteBound d B R

theorem assignment_energy (lim : Published.ThermalLimit g) (ref : Published.ThermalReference g)
    (hv : FiniteRange g.φ B g.r) (hα : 0 ≤ α) (hg : 0 < γ) (h1 : γ*h ≤ 1)
    (hh : g.r ≤ h) (ht : 1 ≤ t) (μ : ℝ)
    {ψ : Sector g n} (hp : g.normalized (cube d (t*h)) ψ)
    {a : Fin n → Cell d t} (hw : Multiplier (mask h a) 1 M) :
    (μ * n - (t:ℝ)^d * rawUpper g α γ h μ - lost d t B g.r h) * (mulSmooth ψ hw).mass ≤
      g.energy (g.potential α γ) (mulSmooth ψ hw) := by
  have hh1 := g.short.one_le.trans hh
  have hh0 := zero_lt_one.trans_le hh1
  let c := lost d t B g.r h + α * (total true g.J (γ*h) / (2*h^d) * ∑ b, count a b ^ 2)
  have hl (σ) : ∀ᵐ x, (mulSmooth ψ hw).val σ x ≠ 0 →
      separated x ∧ (∀ i, x i ∈ cube d (t*h)) ∧ ∀ i, Fits h (a i) (x i) := by
    filter_upwards [hp.2.1 σ] with x hx hne
    obtain ⟨hs,hc⟩ := hx (right_ne_zero_of_mul hne)
    have hm : mask h a x ≠ 0 := by simpa using left_ne_zero_of_mul hne
    exact ⟨hs,hc,mask_fits hc hm⟩
  obtain ⟨_,hu⟩ := g.finite_potential α hg
  have he := local_split g.short hu (grouped_mask hp hw) (fun b => {x | Fits h b x})
    (fun b => floorEnergy g h (adjusted g α γ h) μ (count a b))
    (fun σ => (hl σ).mono fun _ hx hne => (hx hne).2.2)
    (fun z _ => energy_cell ref lim (adjusted_nn g hα hg hh0) μ hh1 z)
    c (fun σ => (hl σ).mono fun _ hx hne =>
      force_cut hv hh ht hα hg h1 (hx hne).1 (hx hne).2.1 (hx hne).2.2)
  rw [sum_floor g hh0] at he
  unfold c at he
  unfold rawUpper
  linarith

end QuantumVDW.Kac
