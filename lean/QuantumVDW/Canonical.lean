module

public import QuantumVDW.Box
public import QuantumVDW.Translate

/-!
# Finite canonical states
## version 0.10 — 20261226. A fixed particle number allows independent products to be represented by a single orthonormal family.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace QuantumVDW

structure Canonical {d : ℕ} (g : Gas d) (D : Set (Pt d)) (n : ℕ) where
  Index : Type
  [finite : Fintype Index]
  wave : Index → Sector g n
  p : Index → ℝ
  unit : ∀ i, g.normalized D (wave i)
  orth : ∀ i j, i ≠ j → (wave i).overlap (wave j) = 0
  nonneg : ∀ i, 0 ≤ p i
  trace : ∑ i, p i = 1

attribute [instance] Canonical.finite

namespace Canonical
variable {d n m : ℕ} {g : Gas d} {D D' : Set (Pt d)} {v : Pt d → ℝ} {μ L : ℝ}

def payoff (w : Canonical g D n) (v : Pt d → ℝ) (μ : ℝ) :=
  ∑ i, (w.p i * (μ * n - g.energy v (w.wave i)) + g.T * Real.negMulLog (w.p i))

lemma self_overlap (ψ : Wave d n m) : ψ.overlap ψ = (ψ.mass : ℂ) := by
  unfold Wave.overlap Wave.mass
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (.of_forall fun y => by simp [Complex.conj_mul'])

theorem injective (w : Canonical g D n) : Function.Injective w.wave := by
  intro i j he
  by_contra hn
  have h := w.orth i j hn
  rw [he,self_overlap,(w.unit j).1] at h
  simp at h

def mono (w : Canonical g D n) (h : D ⊆ D') : Canonical g D' n :=
  { w with unit := fun i => normalized_mono (w.unit i) h }

def pure {ψ : Sector g n} (h : g.normalized D ψ) : Canonical g D n where
  Index := Unit
  wave _ := ψ
  p _ := 1
  unit _ := h
  orth _ _ hn := False.elim (hn (Subsingleton.elim _ _))
  nonneg _ := zero_le_one
  trace := by simp

lemma pure_payoff {ψ : Sector g n} (h : g.normalized D ψ) (v : Pt d → ℝ) (μ : ℝ) :
    (pure h).payoff v μ = μ * n - g.energy v ψ := by
  change (∑ _i : Unit, ((1:ℝ) * (μ * n - g.energy v ψ) + g.T * Real.negMulLog 1)) = _
  simp

lemma shift_overlap (ψ χ : Wave d n m) (a : Pt d) :
    (ψ.shift (shiftAll n a)).overlap (χ.shift (shiftAll n a)) = ψ.overlap χ :=
  Finset.sum_congr rfl fun σ _ =>
    integral_sub_right_eq_self (fun x => conj (ψ.val σ x) * χ.val σ x) _

def shift (w : Canonical g D n) (a : Pt d) : Canonical g (translated D a) n where
  Index := w.Index
  wave i := (w.wave i).shift (shiftAll n a)
  p := w.p
  unit i := normalized_shift (w.unit i) a
  orth i j hn := (shift_overlap _ _ _).trans (w.orth i j hn)
  nonneg := w.nonneg
  trace := w.trace

lemma shift_payoff (w : Canonical g D n) (a : Pt d) (v : Pt d → ℝ) (μ : ℝ) :
    (w.shift a).payoff v μ = w.payoff v μ := by
  simp only [payoff,shift,energy_shift]
  rfl

/-- A canonical state is an admissible competitor for the grand canonical pressure. -/
theorem payoff_le (w : Canonical g (cube d L) n) (hb : BddAbove (payoffs g v μ L)) :
    w.payoff v μ ≤ g.tot v μ L := by
  classical
  let f : Sector g n → ℝ := Function.extend w.wave w.p (fun _ => 0)
  have hf (i : w.Index) : f (w.wave i) = w.p i := w.injective.extend_apply _ _ _
  let s := Finset.univ.image w.wave
  have hs (φ : Sector g n) (h : φ ∈ s) : ∃ i, w.wave i = φ := by simpa [s] using h
  have hsum (k : Sector g n → ℝ) : ∑ φ ∈ s, k φ = ∑ i, k (w.wave i) :=
    Finset.sum_image w.injective.injOn
  let W : Mixture g L := {
    cutoff := n
    family := Fin.lastCases (motive := fun i : Fin (n+1) => Finset (Sector g i.val))
      s (fun _ => ∅)
    weight := Fin.lastCases (motive := fun i : Fin (n+1) => Sector g i.val → ℝ)
      f (fun _ _ => 0)
    nonneg := by
      intro j
      cases j using Fin.lastCases
      · simp only [Fin.lastCases_last]
        intro φ hφ
        obtain ⟨i,rfl⟩ := hs _ hφ
        rw [hf]
        exact w.nonneg i
      · simp
    trace := by
      simp only [Fin.sum_univ_castSucc,Fin.lastCases_last,Fin.lastCases_castSucc,
        Finset.sum_const_zero,zero_add]
      exact (hsum f).trans ((Finset.sum_congr rfl (fun i _ => hf i)).trans w.trace)
    vectors := by
      intro j
      cases j using Fin.lastCases
      · simp only [Fin.lastCases_last]
        intro φ hφ
        obtain ⟨i,rfl⟩ := hs _ hφ
        exact w.unit i
      · simp
    orthogonal := by
      intro j
      cases j using Fin.lastCases
      · simp only [Fin.lastCases_last]
        intro φ hφ ξ hξ hn
        obtain ⟨i,rfl⟩ := hs _ hφ
        obtain ⟨j,rfl⟩ := hs _ hξ
        exact w.orth i j (fun he => hn (congrArg w.wave he))
      · simp }
  refine le_csSup hb ⟨W,?_⟩
  simp only [Mixture.payoff,W,Fin.sum_univ_castSucc,Fin.lastCases_last,Fin.lastCases_castSucc,
    Finset.sum_empty,Finset.sum_const_zero,zero_add,Fin.val_last]
  rw [hsum]
  simp only [hf,payoff]

end Canonical
end QuantumVDW
