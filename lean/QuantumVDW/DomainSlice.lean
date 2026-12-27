module

public import QuantumVDW.DomainTrial
public import QuantumVDW.SubsystemField

/-!
# Occupations and energy of a restricted state
## version 0.10 — 20261226. The discarded variables and spins are integrated out. The retained particle number may differ from one assignment to another.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut Glue Slice
variable {d n m N t : ℕ} {g : Gas d} {v : Pt d → ℝ} {R h μ Q : ℝ} {D : Set (Pt d)}

def particlesOn (ψ : Sector g N) (a : Fin n → Fin N) (h : ℝ) (b : Cell d t) :=
  meanPotential ψ (fun x => Tensor.site (unitCell h b) (x ∘ a))

def field (h : ℝ) (f : Cell d t → ℝ) (x : Position d n) :=
  ∑ b, f b * Tensor.site (unitCell h b) x

lemma field_bm (h : ℝ) (f : Cell d t → ℝ) : BM (field h f : Position d n → ℝ) :=
  BM.sum _ fun b _ => (BM.const (f b)).mul (Tensor.site_bm (unitCell_bm h b))

lemma field_mean (ψ : Sector g N) (a : Fin n → Fin N) (h : ℝ) (f : Cell d t → ℝ) :
    meanPotential ψ (fun x => field h f (x ∘ a)) = test f (particlesOn ψ a h) := by
  have ha : Measurable fun x : Position d N => x ∘ a := measurable_pi_iff.mpr fun i =>
    measurable_pi_apply (a i)
  have hi b := Tensor.integrable_bm ψ ((Tensor.site_bm (unitCell_bm h (t := t) b)).comp ha)
  simp only [field,meanPotential,test,particlesOn,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Cell d t)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [mul_assoc]
  rw [integral_finsetSum _ (fun b _ => (hi b σ).const_mul (f b))]
  simp only [integral_const_mul]

lemma subbound (hv : IsShortForce v R) (e : Frame n m N) {ψ : Sector g N}
    (hr : Restricts e g ψ)
    (hs : ∀ σ, ∀ᵐ x, ψ.val σ x ≠ 0 → ∀ i, x (left e i) ∈ D)
    (f : Cell d t → ℝ)
    (hw : ∀ k, ∀ w : Canonical g D k, w.payoff v μ + test f (amount w h) ≤ Q) :
    μ * n * ψ.mass - energyOn g v ψ (left e) + test f (particlesOn ψ (left e) h)
      ≤ Q * ψ.mass := by
  have hf (χ : Sector g n) (hc : g.normalized D χ) :
      μ * n - Q + meanPotential χ (field h f) ≤ g.energy v χ := by
    have he := hw _ (Canonical.pure hc)
    rw [Canonical.pure_payoff] at he
    have ha : (amount (Canonical.pure hc) h : Cell d t → ℝ) = particlesOn χ id h := by
      funext b
      change (∑ _ : Unit, (1:ℝ) * Tensor.observed χ (unitCell h b)) = _
      simp [particlesOn,Tensor.observed]
    rw [ha, ← field_mean] at he
    simp only [Function.comp_id] at he
    linarith
  have hb := subsystem_field hv e hr (field_bm h f) hs hf
  rw [field_mean] at hb
  linarith

def share (g : Gas d) (v : Pt d → ℝ) (μ : ℝ) (ψ : Sector g N) (a : Fin n → Fin N) :=
  μ * n * ψ.mass - energyOn g v ψ a

theorem attainable_slices {Z : Type*} [Fintype Z] (hv : IsShortForce v R)
    (ψ : Z → Sector g N) {n m : Z → ℕ} (e : ∀ z, Frame (n z) (m z) N)
    (hr : ∀ z, Restricts (e z) g (ψ z))
    (hs : ∀ z σ, ∀ᵐ x, (ψ z).val σ x ≠ 0 → ∀ i, x (left (e z) i) ∈ D)
    (ht : ∑ z, (ψ z).mass = 1) (μ h : ℝ) (t : ℕ) :
    Attainable (t := t) g v μ h D (∑ z, share g v μ (ψ z) (left (e z)))
      (fun b => ∑ z, particlesOn (ψ z) (left (e z)) h b) := by
  intro f Q H
  have he := Finset.sum_le_sum (s := Finset.univ) fun z _ => subbound hv (e z) (hr z) (hs z) f H
  rw [Finset.sum_add_distrib,← Finset.mul_sum,ht,mul_one] at he
  have ht' : test f (fun b => ∑ z, particlesOn (ψ z) (left (e z)) h b) =
      ∑ z, test f (particlesOn (ψ z) (left (e z)) h) := by
    simp only [test,Finset.mul_sum]
    exact Finset.sum_comm
  rw [ht']
  exact he

end QuantumVDW.Kac
