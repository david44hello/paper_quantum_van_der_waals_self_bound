module

public import QuantumVDW.RegionGlue

/-!
# Decomposing sharp energies by cells
## version 0.10 — 20261226. The linear term contains the number and the kinetic energy. The ordered two-cell term counts every interacting pair twice and omits self-interactions.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open GridCut Slice Kac

variable {d n t : ℕ} {g : Gas d} {h R μ : ℝ} {v : Pt d → ℝ} {ψ : Sector g n}

def occupants (h : ℝ) (b : Site d) (x : Position d n) := selected (box h b) x

def number (h : ℝ) (b : Site d) (x : Position d n) : ℝ := (occupants h b x).card

def population (ψ : Sector g n) (h : ℝ) (b : Site d) := meanPotential ψ (number h b)

lemma sharpCount_eq (hh : 0 < h) (ψ : Sector g n) (S : Finset (Site d)) (b : Cell d t) :
    sharpCount ψ (region h S) h b =
      if index b ∈ S then population ψ h (index b) else 0 := by
  classical
  split
  next hb =>
    have he (x : Position d n) :
        (selected (region h S) x).filter (fun i => x i ∈ box h (index b)) =
        occupants h (index b) x := by
      ext i
      simp only [occupants,Finset.mem_filter,mem_selected,mem_region hh,mem_box hh]
      exact ⟨And.right,fun hi => ⟨hi.symm ▸ hb,hi⟩⟩
    unfold sharpCount population
    congr 1
    funext x
    simp only [localCount,unitCell,indicator_apply,← Finset.sum_filter,he,Finset.sum_const,
      nsmul_eq_mul,mul_one,number]
  next hb => exact sharp_absent h b (region_box_disjoint hh hb) _

lemma sum_cells (hh : 0 < h) (S : Finset (Site d)) (x : Position d n) (f : Fin n → ℝ) :
    (∑ i ∈ selected (region h S) x, f i) = ∑ b ∈ S, ∑ i ∈ occupants h b x, f i := by
  have he : selected (region h S) x = S.biUnion (fun b => occupants h b x) := by
    ext i
    simp [occupants,mem_region hh,mem_box hh]
  rw [he,Finset.sum_biUnion]
  intro b _ c _ hn
  exact Finset.disjoint_left.mpr fun _ hb hc =>
    hn (((mem_box hh).mp (mem_selected.mp hb)).symm.trans ((mem_box hh).mp (mem_selected.mp hc)))

def freePart (g : Gas d) (μ h : ℝ) (ψ : Sector g n) (σ : Fin (g.spin^n))
    (b : Site d) (x : Position d n) :=
  ∑ i ∈ occupants h b x, (μ * ‖ψ.val σ x‖^2 - g.K * ∑ j, ‖ψ.grad σ i j x‖^2)

def pairValue (v : Pt d → ℝ) (x : Position d n) (i j : Fin n) :=
  if i ≠ j then -v (x i - x j) else 0

def links (v : Pt d → ℝ) (h : ℝ) (b c : Site d) (x : Position d n) :=
  ∑ i ∈ occupants h b x, ∑ j ∈ occupants h c x, pairValue v x i j

def one (g : Gas d) (μ h : ℝ) (ψ : Sector g n) (b : Site d) :=
  ∑ σ, ∫ x, freePart g μ h ψ σ b x

def two (ψ : Sector g n) (v : Pt d → ℝ) (h : ℝ) (b c : Site d) :=
  meanPotential ψ (links v h b c)

lemma ordered (he : ∀ y, v (-y) = v y) (x : Position d n) (s : Finset (Fin n)) :
    (∑ i ∈ s, ∑ j ∈ s, pairValue v x i j) =
      -(2 * interaction v (x ∘ left (frame s))) := by
  let F i j := if i < j then v (x i - x j) else 0
  have hp i j : pairValue v x i j = -(F i j + F j i) := by
    rcases lt_trichotomy i j with h|h|h
    · simp [pairValue,F,h,h.ne,h.not_gt]
    · subst i; simp [pairValue,F]
    · have hv : v (x j - x i) = v (x i - x j) := by rw [← neg_sub,he]
      simp [pairValue,F,h,h.ne',h.not_gt,hv]
  have hs : (∑ i ∈ s, ∑ j ∈ s, F j i) = ∑ i ∈ s, ∑ j ∈ s, F i j := Finset.sum_comm
  simp only [hp,Finset.sum_neg_distrib,Finset.sum_add_distrib,hs,interaction_frame,two_mul]
  rfl

lemma split_net (hh : 0 < h) (he : ∀ y, v (-y) = v y) (μ : ℝ) (ψ : Sector g n)
    (σ : Fin (g.spin^n)) (S : Finset (Site d)) (x : Position d n) :
    localNet g v μ ψ σ (selected (region h S) x) x =
      (∑ b ∈ S, freePart g μ h ψ σ b x) +
      (∑ b ∈ S, ∑ c ∈ S, links v h b c x * ‖ψ.val σ x‖^2) / 2 := by
  let s := selected (region h S) x
  have H : (∑ b ∈ S, ∑ c ∈ S, links v h b c x) =
      -(2 * interaction v (x ∘ left (frame s))) := by
    rw [← ordered he]
    unfold s
    rw [sum_cells hh S x]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold links
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (sum_cells hh S x (pairValue v x i)).symm
  simp only [freePart,← Finset.sum_mul]
  rw [H,← sum_cells hh S x (fun i => μ * ‖ψ.val σ x‖^2 - g.K * ∑ j, ‖ψ.grad σ i j x‖^2)]
  simp only [localNet,net,gradPart,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum,s]
  ring

end QuantumVDW.Corridor
