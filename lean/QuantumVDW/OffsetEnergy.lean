module

public import QuantumVDW.CoverageMean
public import QuantumVDW.CellTranslate

/-!
# The gluing terms depend on displacement alone
## version 0.10 — 20261226. The volume occupied by the random offsets cancels. The remaining volume is the mean number of cells in one seed.
-/

@[expose] public section
open Set MeasureTheory
noncomputable section
namespace QuantumVDW.Glue
open Corridor Kac GridCut
variable {d t : ℕ} {Ω : Type} [Fintype Ω]
  {g : Gas d} {N : Ω → ℕ}

def meanPair (w : Law Ω) (D : Ω → Finset (Site d)) (k : Site d)
    (F : Ω → Site d → Site d → ℝ) (a : ℝ) (u : Ω → Site d → ℝ) :=
  (linked w D k F + a * miss w D k u * (sumSeed w D u / mass w D) +
    miss w D (-k) u * (a * sumSeed w D u / mass w D)) / (mass w D + holes w D k)

def linkFactor (g : Gas d) (α γ h : ℝ) (k : Site d) :=
  α * (weight false g.J (γ*h) (-k) / h^d)

def averagePair (g : Gas d) (α γ h : ℝ) (ψ : ∀ i, Sector g (N i))
    (w : Law Ω) (D : Ω → Finset (Site d)) (k : Site d) :=
  meanPair w D k (fun i => two (ψ i) (g.potential α γ) h)
    (linkFactor g α γ h k) (fun i => population (ψ i) h)

def averageOne (g : Gas d) (μ h : ℝ) (ψ : ∀ i, Sector g (N i))
    (w : Law Ω) (D : Ω → Finset (Site d)) :=
  sumSeed w D (fun i => one g μ h (ψ i)) / mass w D

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

lemma pair_average_eq (w : Law Ω) (D : Ω → Finset (Site d)) (b c : Cell d t)
    (F : Ω → Site d → Site d → ℝ) (a : ℝ) (u : Ω → Site d → ℝ) :
    pairAverage (distribution w D t) (cover D b) (cover D c)
        (fun p => F p.1 (index b - p.2.val) (index c - p.2.val)) a
        (fun p => u p.1 (index b - p.2.val)) (fun p => u p.1 (index c - p.2.val)) =
      meanPair w D (index c - index b) F a u := by
  have h1 i := draw_cover w D (t := t) i (fun p => u p.1 (index i - p.2.val)) u
    (fun _ _ => rfl)
  have h2 i j := draw_diff w D (t := t) i j (fun p => u p.1 (index i - p.2.val)) u
    (fun _ => rfl)
  have h3 := draw_joint w D b c (fun p => F p.1 (index b - p.2.val) (index c - p.2.val))
    F (fun _ => rfl)
  unfold pairAverage
  rw [integral_const_mul,integral_const_mul,h3,h1 c,h1 b,h2 b c,h2 c b,
    prob_cover,prob_cover,prob_union]
  have hs := (size_pos D t).ne'
  change (linked w D (index c-index b) F / size D t + a * (miss w D (index c-index b) u / size D t) *
    (sumSeed w D u / size D t / (mass w D / size D t)) +
    miss w D (index b-index c) u / size D t * (a * (sumSeed w D u / size D t) /
      (mass w D / size D t))) / ((mass w D + holes w D (index c-index b)) / size D t) = _
  rw [meanPair,neg_sub]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring_nf
  field_simp

theorem expected_eq (g : Gas d) (α γ h μ : ℝ) (ψ : ∀ i, Sector g (N i))
    (w : Law Ω) (D : Ω → Finset (Site d)) (t : ℕ) :
    expected g α γ h μ (wave (D := D) ψ h) (distribution w D t) (cover D) =
      (t:ℝ)^d * averageOne g μ h ψ w D +
      (∑ b : Cell d t, ∑ c : Cell d t, averagePair g α γ h ψ w D (index c - index b)) / 2 := by
  unfold expected average
  congr 1
  · rw [show (t:ℝ)^d * averageOne g μ h ψ w D =
        ∑ _b : Cell d t, averageOne g μ h ψ w D by simp [Cell]]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only [wave]
    rw [draw_cover w D b _ (fun i => one g μ h (ψ i)) (fun p _ => one_move _ _ _ _ _),
      prob_cover,div_div_div_cancel_right₀ (size_pos D t).ne']
    rfl
  · refine congrArg (· / (2:ℝ)) (Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_)
    simp only [wave,population_move,two_move,averagePair,linkFactor,neg_sub]
    exact pair_average_eq w D b c (fun i => two (ψ i) (g.potential α γ) h)
      (factor g α γ h b c) (fun i => population (ψ i) h)

end QuantumVDW.Glue
