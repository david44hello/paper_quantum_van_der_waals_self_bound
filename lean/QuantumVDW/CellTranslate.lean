module

public import QuantumVDW.UniformOffsets

/-!
# Translating a finite trial by a lattice vector
## version 0.10 — 20261226. Number, kinetic and exact pair integrals have the translated cell indices.
-/

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace QuantumVDW.Glue
open Corridor Kac GridCut
variable {d n t : ℕ} {g : Gas d} {Ω : Type} [Fintype Ω]

def vector (h : ℝ) (z : Site d) : Pt d := fun i => h * z i

def move (ψ : Sector g n) (h : ℝ) (z : Site d) :=
  ψ.shift (shiftAll n (vector h z))

lemma box_sub (h : ℝ) (z b : Site d) (y : Pt d) :
    y - vector h z ∈ box h (b-z) ↔ y ∈ box h b := by
  simp only [box,mem_pi,mem_univ,forall_true_left,mem_Ico,Pi.sub_apply,vector,Int.cast_sub]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

lemma occupants_sub (h : ℝ) (z b : Site d) (x : Position d n) :
    occupants h (b-z) (x - shiftAll n (vector h z)) = occupants h b x := by
  ext i
  simp only [occupants,mem_selected,Pi.sub_apply,shiftAll,box_sub]

lemma population_move (ψ : Sector g n) (h : ℝ) (z b : Site d) :
    population (move ψ h z) h b = population ψ h (b-z) := by
  unfold population Slice.meanPotential
  refine Finset.sum_congr rfl fun σ _ => ?_
  simpa only [number,occupants_sub,move,Wave.shift] using
    integral_sub_right_eq_self (μ := volume) (fun x =>
      number h (b-z) x * ‖ψ.val σ x‖^2) (shiftAll n (vector h z))

lemma one_move (ψ : Sector g n) (μ h : ℝ) (z b : Site d) :
    one g μ h (move ψ h z) b = one g μ h ψ (b-z) := by
  unfold one
  refine Finset.sum_congr rfl fun σ _ => ?_
  simpa only [freePart,occupants_sub,move,Wave.shift] using
    integral_sub_right_eq_self (μ := volume) (freePart g μ h ψ σ (b-z)) (shiftAll n (vector h z))

lemma two_move (ψ : Sector g n) (v : Pt d → ℝ) (h : ℝ) (z b c : Site d) :
    two (move ψ h z) v h b c = two ψ v h (b-z) (c-z) := by
  unfold two Slice.meanPotential
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hp (x : Position d n) (i j : Fin n) :
      pairValue v (x - shiftAll n (vector h z)) i j = pairValue v x i j := by
    simp [pairValue,shiftAll]
  simpa only [links,occupants_sub,move,Wave.shift,hp] using
    integral_sub_right_eq_self (μ := volume) (fun x =>
      links v h (b-z) (c-z) x * ‖ψ.val σ x‖^2) (shiftAll n (vector h z))

def wave {N : Ω → ℕ} (ψ : ∀ i, Sector g (N i)) (h : ℝ) {D : Ω → Finset (Site d)}
    (p : Draw D t) : Sector g (N p.1) := move (ψ p.1) h p.2.val

lemma wave_normalized {N : Ω → ℕ} (ψ : ∀ i, Sector g (N i)) (h : ℝ)
    {D : Ω → Finset (Site d)} {U : Ω → Set (Pt d)} (hp : ∀ i, g.normalized (U i) (ψ i))
    (p : Draw D t) :
    g.normalized (translated (U p.1) (vector h p.2.val)) (wave ψ h p) :=
  normalized_shift (hp _) _

end QuantumVDW.Glue
