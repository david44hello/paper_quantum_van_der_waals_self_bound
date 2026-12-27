module

public import QuantumVDW.SmallClusters
public import QuantumVDW.ComparisonLimit

/-! # Passage from two estimates on large cubes to the surface bounds -/

@[expose] public section
open Set Filter Topology

namespace QuantumVDW

variable {d : ℕ} {g : Gas d} {α μ r : ℝ}

/-- The surface estimate is only needed when the scaled particle number
is bounded away from zero. -/
def LargeSurface (g : Gas d) (α : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∃ c > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ z : ℝ, Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) →
      ∀ n : ℕ, 1 ≤ n → b ≤ γ^d * n →
        c * surfaceScale d γ n ≤ g.E α γ n - z * n

theorem lower_of_large (bound : SelfBinding g) (h : SelfBoundData g α μ r)
    (large : LargeSurface g α) : SurfaceLower g α := by
  obtain ⟨c,hc,b,hb,small⟩ := small_cluster_surface h
  obtain ⟨c',hc',γ₁,hγ₁,H⟩ := large b hb
  obtain ⟨γ₂,hγ₂,hbnd⟩ := bound α μ r h (-μ/2) (by linarith [h.negative])
  refine ⟨min c c',lt_min hc hc',min γ₁ γ₂,lt_min hγ₁ hγ₂,?_⟩
  intro γ hγ hγ' z hlim n hn
  obtain ⟨z',hz',-,-,-,-,-,hlim'⟩ := hbnd γ hγ (le_min_iff.mp hγ').2
  have eqn := tendsto_nhds_unique hlim hlim'
  have hscale : 0 ≤ surfaceScale d γ n := by unfold surfaceScale; positivity
  rcases le_total (γ^d * n) b with hs | hl
  · subst z'
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hscale).trans (small γ hγ z hz' n hs).2
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hscale).trans
      (H γ hγ (le_min_iff.mp hγ').1 z hlim n hn hl)

/-- A particle number with both estimates exists in the support of a finite law.
Compare the mean of the excess energy to a linear function of particle number. -/
theorem select_good_number {Ω : Type*} [Fintype Ω] (w : Law Ω)
    (N : Ω → ℕ) (s : ℕ → ℝ) {a b D V S : ℝ}
    (ha : 0 < a) (_hb : 0 < b) (hD : 0 < D) (hV : 0 < V) (hS : 0 < S)
    (h0 : ∀ i, 0 ≤ s (N i)) (hN : ∀ i, (N i : ℝ) ≤ b * V)
    (hmean : a * V ≤ w.mean fun i => (N i : ℝ))
    (hcost : w.mean (fun i => s (N i)) ≤ D * S) :
    ∃ k : ℕ, a/2 * V ≤ k ∧ (k : ℝ) ≤ b * V ∧ s k ≤ (4 * b * D / a) * S := by
  by_contra! h
  let F := fun i => (a * V) * s (N i)
  let G := fun i => (4 * D * S) * ((N i : ℝ) - (a/2) * V)
  have hGF : ∀ i, G i ≤ F i := by
    intro i
    rcases le_total (a/2 * V) (N i : ℝ) with hl | hl
    · have h1 := h (N i) hl (hN i)
      rw [div_mul_eq_mul_div, div_lt_iff₀ ha] at h1
      unfold G F
      linarith [mul_le_mul_of_nonneg_left (hN i) (show 0 ≤ 4 * D * S by positivity),
        mul_lt_mul_of_pos_right h1 hV, show 0 < a * V * D * S by positivity]
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 4*D*S)
        (sub_nonpos.mpr hl)).trans (mul_nonneg (mul_nonneg ha.le hV.le) (h0 i))
  have hle := w.mono hGF
  unfold F G at hle
  rw [Law.mul, Law.sub, Law.constant, Law.mul] at hle
  linarith [mul_le_mul_of_nonneg_left hmean (show 0 ≤ 4*D*S by positivity),
    mul_le_mul_of_nonneg_left hcost (show 0 ≤ a*V by positivity), show 0 < a * V * D * S by positivity]

/-- Finite-cube estimates required of the marginal after removing the corridors. -/
def BulkEstimate (g : Gas d) (α : ℝ) : Prop :=
  ∃ a > 0, ∃ b > 0, ∃ C > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ z : ℝ,
    Tendsto (fun n : ℕ => g.E α γ n / n) atTop (𝓝 z) →
    ∃ l > 0, l ≤ γ⁻¹ ∧ ∀ j : ℕ, γ⁻¹ ≤ j * l →
      ∃ (m : ℕ) (w : Law (Fin m)) (N : Fin m → ℕ),
        (∀ i, (N i : ℝ) ≤ b * (j*l)^d) ∧ a * (j*l)^d ≤ w.mean (fun i => (N i : ℝ)) ∧
          w.mean (fun i => g.E α γ (N i) - z * N i) ≤ C * ((j*l)^(d-1) / γ)

theorem good_of_bulk (h : SelfBoundData g α μ r) (bulk : BulkEstimate g α) :
    GoodNumbers g α := by
  obtain ⟨a,ha,b,hb,C,hC,γ₀,hγ₀,H⟩ := bulk
  refine ⟨a/2,by positivity,b,hb,4*b*C/a,by positivity,γ₀,hγ₀,?_⟩
  intro γ hγ hγ' z hlim
  obtain ⟨z',hlo,hlim',-⟩ := ground_threshold g h.temp α hγ
  have eqn := tendsto_nhds_unique hlim hlim'
  subst z'
  obtain ⟨l,hl,hlγ,hj⟩ := H γ hγ hγ' z hlim
  refine ⟨l,hl,hlγ,fun j h => ?_⟩
  obtain ⟨m,w,N,hN,hm,hcost⟩ := hj j h
  have hjl := (inv_pos.mpr hγ).trans_le h
  exact select_good_number w N (fun k => g.E α γ k - z*k) ha hb hC
    (pow_pos hjl d) (div_pos (pow_pos hjl (d-1)) hγ)
    (fun i => sub_nonneg.mpr (hlo _)) hN hm hcost

end QuantumVDW
