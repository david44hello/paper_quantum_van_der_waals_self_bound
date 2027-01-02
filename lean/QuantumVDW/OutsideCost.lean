module

public import QuantumVDW.RowLink
public import QuantumVDW.SplitSums

/-!
# Cost of the discarded cells
## version 0.10 — 20261226. Summing the sharp reference estimates against the actual interaction leaves an error per discarded particle and a boundary term involving retained cells.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Corridor
open Kac Slice Glue Packing
variable {d n : ℕ} {g : Gas d} {ψ : Sector g n} {U : Set (Pt d)}
  {α γ h μ r x c ε : ℝ} {D T : Finset (Site d)}

lemma band_neg {δ : ℝ} {k : Site d} {x : Pt d} (hx : x ∈ band δ k) :
    -x ∈ band δ (-k) := by
  intro i
  rw [Pi.neg_apply,Pi.neg_apply,Int.cast_neg,mul_neg,neg_sub_neg,abs_sub_comm]
  exact hx i

lemma edge_neg (g : Gas d) (δ : ℝ) (k : Site d) :
    edge false g.J δ (-k) = edge false g.J δ k := by
  have he : g.J '' band δ (-k) = g.J '' band δ k := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨-x,by simpa using band_neg hx,g.long.even _⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨-x,band_neg hx,g.long.even _⟩
  simp [edge,he]

lemma factor_neg (g : Gas d) (α γ h : ℝ) (k : Site d) :
    linkFactor g α γ h (-k) = linkFactor g α γ h k := by
  simp only [linkFactor,weight,edge_neg]

def outerError (g : Gas d) (α γ h : ℝ) :=
  α * (oscillation g (γ*h) / h^d) * cellCount d h

lemma site_row (g : Gas d) (ha : 0 < α) (hg : 0 < γ) (hh : 0 < h) (h1 : γ*h ≤ 1)
    (S : Finset (Site d)) (b : Site d) :
    (∑ a ∈ S, linkFactor g α γ h (a-b)) ≤ α / h^d ∧
    (∑ a ∈ S, spread g α γ h (a-b) * cellCount d h) ≤ outerError g α γ h := by
  let L := S.image (fun a => a-b)
  have hi : Set.InjOn (fun a => a-b) S := fun _ _ _ _ he => sub_left_inj.mp he
  have hs := sum_factor g ha hg hh h1 L
  have he := sum_spread g ha hg hh h1 L
  unfold L at hs he
  rw [Finset.sum_image hi] at hs he
  rw [← Finset.sum_mul]
  exact ⟨hs,mul_le_mul_of_nonneg_right he (cellCount_nonneg hh.le)⟩

def discard (g : Gas d) (α γ h r c : ℝ) (ψ : Sector g n) (T : Finset (Site d)) :=
  (∑ b ∈ T, penalty ψ h c r b) +
    ∑ b ∈ T, ∑ a ∈ T, linkFactor g α γ h (a-b)/4 * diff ψ h b a

def crossMoment (g : Gas d) (α γ h : ℝ) (ψ : Sector g n) (D T : Finset (Site d)) :=
  ∑ b ∈ T, ∑ a ∈ D, linkFactor g α γ h (a-b)/2 * second ψ h a

lemma diff_nn (ψ : Sector g n) (h : ℝ) (b a : Site d) : 0 ≤ diff ψ h b a := by
  unfold diff meanPotential
  exact Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem outside_cost (data : SelfBoundData g α μ r)
    (hg : 0 < γ) (hh : 0 < h) (h1 : γ*h ≤ 1) (hp : g.normalized U ψ)
    (x : ℝ) (hd : Disjoint D T) (hl : ∀ b ∈ T, cellExcess g h c α μ r ψ b ≤ ε * population ψ h b) :
    sharp g (g.potential α γ) x ψ (region h (D ∪ T)) +
      discard g α γ h r c ψ T ≤
      sharp g (g.potential α γ) x ψ (region h D) +
      (ε + (x-μ) + outerError g α γ h) * (∑ b ∈ T, population ψ h b) +
      crossMoment g α γ h ψ D T := by
  have hcore : Core ψ := fun σ => (hp.2.1 σ).mono fun _ hx hn => (hx hn).1
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  have ha := data.strength
  let a := fun b t => linkFactor g α γ h (t-b)
  let e := fun b t => spread g α γ h (t-b) * cellCount d h
  let H := fun b => two ψ g.φ h b b
  let F := two ψ (g.potential α γ) h
  have has (b t) : a b t = a t b := by unfold a; rw [← neg_sub,factor_neg]
  have hej b t : 0 ≤ e b t :=
    mul_nonneg (sub_nonneg.mpr (factors g ha hg hh _).2) (cellCount_nonneg hh.le)
  have hc (b) (hb : b ∈ T) :
      one g x h ψ b + H b/2 + α/h^d/2 * second ψ h b + penalty ψ h c r b ≤
        (ε+(x-μ))*population ψ h b := by
    have ht := hl b hb
    rw [cell_formula hp h x] at ht
    rw [show α/h^d/2 = α/(2*h^d) by ring]
    unfold H
    linarith
  have hf (b t) : remainder H F b t ≤ a b t / 2 *
      (second ψ h b + second ψ h t - diff ψ h b t) + e b t * population ψ h b := by
    unfold remainder H F a e
    linarith [row_link data.repulsive ha hg hh hp b t]
  have he := split_sums hd has (fun b t => (factors g ha hg hh (t-b)).1) hej
    (diff_nn ψ h) (second_nn ψ h) (fun b => (pop_range hh hp b).1)
    (fun b => (site_row g ha hg hh h1 (T ∪ D) b).1)
    (fun b => (site_row g ha hg hh h1 (T ∪ D) b).2) hc hf
  rw [sharp_disjoint hh hv hcore x hd]
  unfold discard crossMoment
  unfold a F at he
  linarith

end QuantumVDW.Corridor
