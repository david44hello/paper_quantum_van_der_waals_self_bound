module

public import QuantumVDW.MeanBoundary
public import QuantumVDW.VacuumSlope

/-!
# An arbitrary low-energy finite cluster in a large ambient torus
## version 0.10 — 20261226. The splitting and gluing comparisons need only hold up to arbitrary absolute errors as the ambient box grows.

The trial has fixed particle number and bounded support. In the intended
construction, averaging its translations gives a state on the torus.
The construction of the domains and the two comparisons is an outstanding
step. The estimates below extract both the pressure and the surface terms
from the same data.
-/

@[expose] public section
open Set Filter Topology
noncomputable section
namespace QuantumVDW.Domains
open Torus

variable {d n ν : ℕ} {g : Gas d} {α μ r γ l q C c x E p a η : ℝ}

structure Observation (d ν : ℕ) where
  count : ℕ
  law : Law (Fin count)
  domain : Fin count → Finset (Block d ν)
  good : Fin count → Finset (Block d ν)
  wall : Fin count → Finset (Block d ν)
  keptVolume : ℝ
  domainEnergy : ℝ

def Observation.wallVolume (w : Observation d ν) (l : ℝ) :=
  l^d * w.law.mean (fun i => ((w.wall i).card:ℝ))

/-- A is the dense region including filled holes, G its genuinely dense part,
and Γ the layer of walls charged in the splitting estimate. -/
structure Estimate (w : Observation d ν) (n : ℕ) (l a q C c E p η : ℝ) : Prop where
  sub : ∀ i, w.good i ⊆ w.domain i
  small : ∀ i, ((w.good i).card : ℝ) ≤ C * (n / l^d)
  edge : ∀ i, ∀ b ∈ w.domain i, ∀ j, along b j 1 ∉ w.domain i → along b j 1 ∈ w.wall i
  holes : (w.law.mean fun i => ((w.domain i).card:ℝ)) ≤ C * (n / l^d)
  dense : q * (n / l^d) ≤ w.law.mean fun i => ((w.good i).card:ℝ)
  number : a * w.keptVolume ≤ n
  split : w.domainEnergy + c * w.wallVolume l ≤ E + η
  glue : -w.keptVolume * p ≤ w.domainEnergy + c / 2 * w.wallVolume l + η

def Compared (d n : ℕ) (l a q C c E p : ℝ) : Prop :=
  ∀ η > 0, ∀ M : ℝ, ∃ ν : ℕ, M ≤ ν ∧ ∃ w : Observation d ν, Estimate w n l a q C c E p η

/-- The finite comparison still needed from Sections 7.1–7.5. Constants are uniform
in the particle number, in the position and size of the trial, and in the inverse range. -/
def Construction (g : Gas d) (α μ r : ℝ) : Prop :=
  ∀ ε > 0, ε < r → ∃ τ > 0, ∃ δ > 0, ∃ s > 0, ∃ q > 0, ∃ C > 0, ∃ c > 0,
    ∃ b > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ l > 0, δ ≤ γ*l ∧ ∀ x : ℝ, |x-μ| ≤ τ →
      ∀ n : ℕ, b ≤ γ^d * n → ∀ L : ℝ, 0 < L → ∀ ψ : Sector g n,
        g.normalized (cube d L) ψ → g.energy (g.potential α γ) ψ - x*n ≤ s*n →
        Compared d n l (r-ε) q C c (g.energy (g.potential α γ) ψ - x*n) (g.p α γ x)

lemma boundary [NeZero ν] (hd : 2 ≤ d) (hn : 0 < n) (hl : 0 < l)
    (hq : 0 < q) (hC : 0 < C) (hν : C*(n/l^d) ≤ q/(2*C)*ν)
    {w : Observation d ν} (hw : Estimate w n l a q C c E p η) :
    price d q C * l * (n:ℝ) ^ power d ≤ w.wallVolume l := by
  have he := mean_exterior hd (by positivity : 0 < (n:ℝ)/l^d) hq hC hν w.law
    w.domain w.good w.wall hw.sub hw.small hw.edge hw.holes hw.dense
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ l^d))
  rw [mul_left_comm (l^d), scale_power hd hl (by positivity),mul_assoc]

lemma comparison (hd : 2 ≤ d) (hn : 0 < n) (hl : 0 < l) (ha : 0 < a)
    (hq : 0 < q) (hC : 0 < C) (hc : 0 < c) (hp : 0 ≤ p)
    (h : Compared d n l a q C c E p) :
    c/2 * (price d q C * l * (n:ℝ) ^ power d) ≤ E + n / a * p := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let M := C * (n/l^d) / (q/(2*C))
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨ν,hν,w,hw⟩ := h _ (half_pos hε) M
  have hv : 0 < ν := by exact_mod_cast hm.trans_le hν
  have : NeZero ν := ⟨hv.ne'⟩
  have h1 := boundary hd hn hl hq hC ((div_le_iff₀' (by positivity)).mp hν) hw
  have h2 := mul_le_mul_of_nonneg_right ((le_div_iff₀' ha).mpr hw.number) hp
  linarith [mul_le_mul_of_nonneg_left h1 hc.le,hw.split,hw.glue]

end QuantumVDW.Domains
