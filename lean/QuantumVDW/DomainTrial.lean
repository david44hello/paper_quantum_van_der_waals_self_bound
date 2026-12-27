module

public import QuantumVDW.KacProduct

/-!
# Local trials tested by arbitrary block fields
## version 0.10 — 20261226. A bound valid for every canonical trial extends to averages and subsystems. The interaction remains bilinear in the occupations.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section
namespace QuantumVDW.Kac
open GridCut
variable {d t n m : ℕ} {g : Gas d} {A B : Set (Pt d)} {h γ α L μ p q : ℝ}
  {u v : Cell d t → ℝ}

def test (f u : Cell d t → ℝ) := ∑ b, f b * u b

def Attainable (g : Gas d) (V : Pt d → ℝ) (μ h : ℝ) (A : Set (Pt d))
    (p : ℝ) (u : Cell d t → ℝ) : Prop :=
  ∀ f : Cell d t → ℝ, ∀ Q : ℝ, (∀ n, ∀ w : Canonical g A n,
    w.payoff V μ + test f (amount w h) ≤ Q) → p + test f u ≤ Q

lemma test_add (f u v : Cell d t → ℝ) :
    test f (u + v) = test f u + test f v := by
  simp [test,mul_add,Finset.sum_add_distrib]

def bonusPair (g : Gas d) (α γ h : ℝ) (u v : Cell d t → ℝ) :=
  (between g α γ h u v + between g α γ h v u)/2

lemma bonus_comm (g : Gas d) (α γ h : ℝ) (u v : Cell d t → ℝ) :
    bonusPair g α γ h u v = bonusPair g α γ h v u := by unfold bonusPair; rw [add_comm]

def price (g : Gas d) (α γ h : ℝ) (v : Cell d t → ℝ) (b : Cell d t) :=
  ∑ c, (α * (coeff false g.J (γ*h) b c / h^d) + α * (coeff false g.J (γ*h) c b / h^d))/2 * v c

lemma reprice (g : Gas d) (α γ h : ℝ) (u v f : Cell d t → ℝ) :
    test (f + price g α γ h v) u = test f u + bonusPair g α γ h u v := by
  unfold test
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  unfold bonusPair between
  rw [Finset.sum_comm (f := fun b c => α * (coeff false g.J (γ*h) b c / h^d) * (v b * u c))]
  simp only [price, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

theorem attainable_product (hα : 0 < α) (hg : 0 < γ) (hh : 1 ≤ h)
    (hD : Canonical.Apart A B g.r)
    (hp : Attainable g (g.potential α γ) μ h A p u)
    (hq : Attainable g (g.potential α γ) μ h B q v) :
    Attainable g (g.potential α γ) μ h (A ∪ B) (p + q + bonusPair g α γ h u v) (u + v) := by
  intro f Q H
  rw [test_add]
  suffices hp' : p + test (f + price g α γ h v) u ≤ Q - q - test f v by
    rw [reprice] at hp'
    linarith
  refine hp _ _ (fun n w => ?_)
  rw [reprice]
  let a : Cell d t → ℝ := amount w h
  suffices hq' : q + test (f + price g α γ h a) v ≤
      Q - w.payoff (g.potential α γ) μ - test f a by
    rw [reprice,bonus_comm] at hq'
    unfold a at hq'
    linarith
  refine hq _ _ (fun m z => ?_)
  rw [reprice,bonus_comm]
  let W := w.product z g.short.one_le hD
  have ha : (amount W h : Cell d t → ℝ) = a + amount z h := by
    funext b
    exact Canonical.product_count _ _ _ _ (unitCell_bm h b)
  have hb := H _ W
  rw [ha,test_add] at hb
  obtain ⟨_,hv⟩ := g.finite_potential α hg
  have he := Canonical.symmetric_gain (blockKernel g t α γ h) w z g.short.one_le hD hv μ
    (fun x hx y hy => block_force hα hg hh t _ _ (hD x hx y hy))
    (fun y hy x hx => block_force hα hg hh t _ _ (by rw [eucl_sub_comm]; exact hD x hx y hy))
  rw [gain_eq,gain_eq] at he
  change w.payoff _ μ + z.payoff _ μ + bonusPair g α γ h a (amount z h) ≤ W.payoff _ μ at he
  linarith

lemma attainable_zero (g : Gas d) (V : Pt d → ℝ) (μ h : ℝ) (A : Set (Pt d)) :
    Attainable g V μ h A 0 (0 : Cell d t → ℝ) := by
  intro f Q H
  have he := H 0 (Canonical.pure (vacuum_unit g A))
  rw [Canonical.pure_payoff,vacuum_energy] at he
  simpa [amount,Canonical.count,Canonical.pure,Tensor.observed,Slice.meanPotential,
    Tensor.site,test] using he

end QuantumVDW.Kac
