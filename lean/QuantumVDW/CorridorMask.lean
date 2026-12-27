module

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

structure Mask (d : ℕ) where
  u : Bool → Pt d → ℝ
  smooth : ∀ z, ContDiff ℝ ∞ (u z)
  squares : ∀ x, ∑ z, u z x ^ 2 = 1
  bound : ℝ
  nn : 0 ≤ bound
  grad : ∀ z y, ‖fderiv ℝ (u z) y‖ ≤ bound

namespace Mask
variable {d n t : ℕ} {g : Gas d} {D E U : Set (Pt d)} {k m : ℝ} {ψ : Sector g n}

def strain (w : Mask d) (x : Position d n) :=
  ∑ i, ∑ j : Fin d, ∑ z, fderiv ℝ (w.u z) (x i) (Pi.single j 1) ^ 2

open Classical in
def lost (w : Mask d) (D : Set (Pt d)) (x : Position d n) :=
  (selected D x).filter fun i => w.u false (x i) ≠ 0

structure Fits (w : Mask d) (D E : Set (Pt d)) (m k : ℝ) : Prop where
  outer : MeasurableSet D
  inside : E ⊆ D
  supp : ∀ y, w.u true y ≠ 0 → y ∈ E
  flat : ∀ y, y ∉ D → fderiv ℝ (w.u true) y = 0
  loss : ∀ (N : ℕ) (x : Position d N), separated x → ((w.lost D x).card:ℝ) ≤ m
  price : ∀ (N : ℕ) (x : Position d N), separated x → w.strain x ≤ k

def weight (w : Mask d) (a : Fin n → Bool) := amplitude w.u a

lemma unity (w : Mask d) (x : Position d n) : ∑ a : Fin n → Bool, w.weight a x ^ 2 = 1 :=
  amplitude_sq w.squares x

lemma mult (w : Mask d) (a : Fin n → Bool) : Multiplier (w.weight a) 1 (n*w.bound) := by
  refine ⟨smooth_amplitude w.smooth a,fun x => ?_,fun x => ?_⟩
  · have hb := Localization.sq_le_one (fun x : Position d n => w.unity x) a x
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  · simpa only [Fintype.card_fin,weight] using
      amplitude_norm_le w.smooth w.squares w.nn w.grad a x

def piece (w : Mask d) (ψ : Sector g n) (a : Fin n → Bool) := mulSmooth ψ (w.mult a)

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

def amount (w : Mask d) (ψ : Sector g n) (h : ℝ) (b : Cell d t) :=
  ∑ a, Kac.particlesOn (w.piece ψ a) (left (frame (fiber a true))) h b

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
