module

public import QuantumVDW.ExactMeasurement
public import QuantumVDW.WallConstruction

/-!
# Occupation statistics of the measured domains
## version 0.10 — 20261226. All quantities in the wall inequalities are integrals against the original position law with conditional partition probabilities.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Walls.Field
open Kac Slice Corridor Glue

variable {d n : ℕ} {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z] [DecidableEq Z]
    {g : Gas d} {ψ : Sector g n} {U : Set (Pt d)}
    (M : Field d n I) (F : (I → Fin 2) → Z)

def output (hp : g.normalized U ψ) : Law Z where
  weight z := M.raw F ψ z (fun _ => 1)
  nonneg z := by
    unfold raw meanPotential
    exact Finset.sum_nonneg fun σ _ => integral_nonneg fun x =>
      mul_nonneg (mul_nonneg (prob_nn F _ _) zero_le_one) (sq_nonneg _)
  total := by rw [M.raw_sum F ψ (Tensor.finite_one _),Tensor.mean_one,hp.1]

def particles (ψ : Sector g n) (h : ℝ) (z : Z) (b : Site d) :=
  M.raw F ψ z (number h b)

def deviation (ψ : Sector g n) (h ρ : ℝ) (z : Z) (b : Site d) :=
  M.raw F ψ z (fun x => (number h b x - ρ)^2)

def gap (ψ : Sector g n) (h : ℝ) (z : Z) (b a : Site d) :=
  M.raw F ψ z (fun x => (number h b x - number h a x)^2)

def localPrice (ψ : Sector g n) (h c r : ℝ) (z : Z) (b : Site d) :=
  M.raw F ψ z (fun x => Wide.localCost (h^d) c r (number h b x))

def credit (ψ : Sector g n) (α γ h r c ε : ℝ) (z : Z) (D T : Finset (Site d)) :=
  ((∑ b ∈ T, M.localPrice F ψ h c r z b) +
    (∑ b ∈ T, ∑ a ∈ T, linkFactor g α γ h (a-b)/4 * M.gap F ψ h z b a)) -
    3*ε * (∑ b ∈ T, M.particles F ψ h z b) -
    flux g α γ h D (M.deviation F ψ h (r*h^d) z) / 2

variable {P : Realization g n U Z}

lemma output_eq (hp : g.normalized U ψ) (hP : M.Exact F ψ P) :
    P.weight = M.output F hp := by
  have he : P.weight.weight = (M.output F hp).weight := by
    funext z
    have h := hP z (fun _ => 1)
    rw [Tensor.mean_one,(P.unit z).1,mul_one] at h
    exact h
  generalize P.weight = q at he ⊢
  generalize M.output F hp = p at he ⊢
  cases q
  cases p
  simp only [Law.mk.injEq]
  exact he

lemma particles_eq (hP : M.Exact F ψ P) (h : ℝ) (z : Z) (b : Site d) :
    P.weight.weight z * population (P.state z) h b = M.particles F ψ h z b :=
  hP z (number h b)

lemma deviation_eq (hP : M.Exact F ψ P) (h ρ : ℝ) (z : Z) (b : Site d) :
    P.weight.weight z * variance (P.state z) h ρ b = M.deviation F ψ h ρ z b :=
  hP z (fun x => (number h b x - ρ)^2)

lemma gap_eq (hP : M.Exact F ψ P) (h : ℝ) (z : Z) (b a : Site d) :
    P.weight.weight z * Corridor.diff (P.state z) h b a = M.gap F ψ h z b a :=
  hP z (fun x => (number h b x - number h a x)^2)

lemma localPrice_eq (hP : M.Exact F ψ P) (h c r : ℝ) (z : Z) (b : Site d) :
    P.weight.weight z * penalty (P.state z) h c r b = M.localPrice F ψ h c r z b :=
  hP z (fun x => Wide.localCost (h^d) c r (number h b x))

lemma flux_eq (hP : M.Exact F ψ P) (α γ h r : ℝ) (z : Z) (D : Finset (Site d)) :
    P.weight.weight z * border g α γ h r (P.state z) D =
      flux g α γ h D (M.deviation F ψ h (r*h^d) z) := by
  unfold border flux expose
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  split
  · exact M.deviation_eq F hP _ _ _ _
  · exact mul_zero _

theorem credit_eq (hP : M.Exact F ψ P) (α γ h r c ε : ℝ) (z : Z) (D T : Finset (Site d)) :
    P.weight.weight z * netPayment g α γ h r c ε (P.state z) D T =
      M.credit F ψ α γ h r c ε z D T := by
  rw [netPayment,mul_sub,mul_sub,← mul_div_assoc,M.flux_eq F hP,Corridor.discard,mul_add,
    mul_left_comm (P.weight.weight z) (3*ε)]
  unfold credit outsideNumber
  simp only [Finset.mul_sum,M.particles_eq F hP,M.localPrice_eq F hP]
  have he (b a) :
      P.weight.weight z * (linkFactor g α γ h (a-b)/4 * Corridor.diff (P.state z) h b a) =
        linkFactor g α γ h (a-b)/4 * M.gap F ψ h z b a := by
    rw [mul_left_comm,M.gap_eq F hP]
  simp only [he]

end QuantumVDW.Walls.Field
