module

public import QuantumVDW.RegistryDefs
public import QuantumVDW.SharpEnergy
public import QuantumVDW.ProductRule

/-!
# A two-outcome spatial cut
## version 0.10 — 20261226. Only the retained outcome must be supported in the interior. Both the number lost and the kinetic error are bounded on separated configurations.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace QuantumVDW.Corridor
open Slice Truncate GridCut


namespace Mask
variable {d n t : ℕ} {g : Gas d} {D E U : Set (Pt d)} {k m : ℝ} {ψ : Sector g n}


lemma mass (w : Mask d) (ψ : Sector g n) : ∑ a, (w.piece ψ a).mass = ψ.mass :=
  Localization.sum_mass w.mult w.unity ψ

lemma factor (w : Mask d) (a : Fin n → Bool) (x : Position d n)
    (hw : w.weight a x ≠ 0) (i : Fin n) : w.u (a i) (x i) ≠ 0 := by
  unfold weight amplitude at hw
  exact Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ _)

lemma perm (w : Mask d) (a : Fin n → Bool) (x : Position d n) (π : Equiv.Perm (Fin n))
    (he : a ∘ π = a) : w.weight a (x ∘ π) = w.weight a x := by
  unfold weight amplitude
  calc _ = ∏ i, w.u (a (π i)) (x (π i)) :=
        Finset.prod_congr rfl fun i _ => by rw [← show a (π i) = a i from congrFun he i]; rfl
    _ = _ := Equiv.prod_comp π (fun i => w.u (a i) (x i))

lemma groups (w : Mask d) (hp : g.normalized U ψ) (a : Fin n → Bool) :
    grouped g (w.piece ψ a) a := by
  constructor
  · intro σ
    filter_upwards [hp.2.1 σ] with x hx hne
    exact (hx (right_ne_zero_of_mul hne)).1
  · intro π he σ
    filter_upwards [hp.2.2 π σ] with x hx
    simp only [piece,mulSmooth,w.perm a x π he,hx]
    ring

variable {w : Mask d}

lemma kept_mem {a : Fin n → Bool} {x : Position d n} (hf : w.Fits D E m k)
    (hw : w.weight a x ≠ 0) {i : Fin n} (hi : i ∈ fiber a true) : x i ∈ E := by
  have h := w.factor a x hw i
  rw [(Finset.mem_filter.mp hi).2] at h
  exact hf.supp _ h

lemma subset {a : Fin n → Bool} {x : Position d n} (hf : w.Fits D E m k)
    (hw : w.weight a x ≠ 0) : fiber a true ⊆ selected D x :=
  fun _ hi => mem_selected.mpr (hf.inside (kept_mem hf hw hi))

lemma fewer {a : Fin n → Bool} {x : Position d n} (hf : w.Fits D E m k)
    (hw : w.weight a x ≠ 0) (hx : separated x) :
    ((selected D x).card : ℝ) - (fiber a true).card ≤ m := by
  have h : selected D x \ fiber a true ⊆ w.lost D x := by
    intro i hi
    obtain ⟨hi,hn⟩ := Finset.mem_sdiff.mp hi
    have h0 : a i = false := by simpa [fiber] using hn
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    rw [← h0]
    exact w.factor a x hw i
  have hc : ((selected D x \ fiber a true).card : ℝ) ≤ (w.lost D x).card :=
    by exact_mod_cast Finset.card_le_card h
  rw [Finset.card_sdiff_of_subset (subset hf hw),Nat.cast_sub (Finset.card_le_card (subset hf hw))] at hc
  exact hc.trans (hf.loss _ _ hx)

def payoff (w : Mask d) (g : Gas d) (v : Pt d → ℝ) (μ : ℝ) (ψ : Sector g n) :=
  ∑ a, Kac.share g v μ (w.piece ψ a) (left (frame (fiber a true)))


theorem attainable (hf : w.Fits D E m k) (hp : g.normalized U ψ)
    {v : Pt d → ℝ} {R : ℝ} (hv : IsShortForce v R) (μ h : ℝ) (t : ℕ) :
    Kac.Attainable (t := t) g v μ h E (w.payoff g v μ ψ) (w.amount ψ h) := by
  refine Kac.attainable_slices hv (w.piece ψ) (fun a => frame (fiber a true))
    (fun a => restricts_fiber (w.groups hp a) _) (fun a σ => ?_) ((w.mass ψ).trans hp.1) μ h t
  refine .of_forall fun x hn i => ?_
  have hw : w.weight a x ≠ 0 := by simpa using left_ne_zero_of_mul hn
  exact kept_mem hf hw (left_mem _ i)

end Mask
end QuantumVDW.Corridor
