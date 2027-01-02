module

public import QuantumVDW.UniformPressure
public import QuantumVDW.Results

/-! # Local uniformity from pointwise convergence of the finite-range pressure -/

@[expose] public section

open MeasureTheory Filter Set Topology
noncomputable section

namespace QuantumVDW

def PointwiseLP {d : ℕ} (g : Gas d) : Prop :=
  ∀ α > 0, ∀ μ : ℝ, Tendsto (fun γ => g.p α γ μ) (𝓝[>] (0 : ℝ)) (𝓝 (pv g.reference α μ))

variable {d : ℕ} {g : Gas d}

lemma zero_attraction (ref : Published.ThermalReference g) (lim : Published.ThermalLimit g)
    (γ μ : ℝ) : g.p 0 γ μ = pv g.reference 0 μ := by
  have eqn : g.potential 0 γ = g.φ := by ext x; simp [Gas.potential]
  rw [Gas.p, eqn]
  have had := reference_domain (strict_trials g) ref
  have hc := (regular_of_join lim g.short (join_waves g g.short)).convex
  let m := rightSlope (g.pressure g.φ) μ
  have h1 : g.reference m = ((μ * m - g.pressure g.φ μ : ℝ) : EReal) :=
    Pressure.dual_eq hc (Pressure.lr hc μ) le_rfl
  refine le_antisymm ?_ ?_
  · have h := had.le_pv 0 μ (show g.reference m < ⊤ by rw [h1]; exact EReal.coe_lt_top _)
    rw [h1, EReal.toReal_coe] at h
    linarith
  · obtain ⟨ρ,hρ⟩ := had.exists_mx 0 μ
    rw [had.pv_eq hρ]
    have h : ((μ * ρ - g.pressure g.φ μ : ℝ) : EReal) ≤ g.reference ρ := le_dual _ _ _
    rw [← had.coe_toReal hρ.1, EReal.coe_le_coe_iff] at h
    linarith

theorem uniform_from_pointwise {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {F : ℝ → X → ℝ} {f : X → ℝ} {D : X → X → ℝ}
    (hc : ∀ x, Continuous (D x)) (hz : ∀ x, D x x = 0)
    (bound : ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ x y, |F γ x - F γ y| ≤ D x y)
    (hp : ∀ x ∈ K, Tendsto (fun γ => F γ x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ x ∈ K, |F γ x - f x| ≤ ε := by
  have hd (x) (hx : x ∈ K) (y) (hy : y ∈ K) : |f x - f y| ≤ D x y := by
    refine le_of_tendsto ((hp x hx).sub (hp y hy)).abs ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with γ hγ using
      bound γ hγ.1 hγ.2.le x y
  let U := fun x => {y | D x y < ε/3}
  have ho (x : X) : IsOpen (U x) := isOpen_lt (hc x) continuous_const
  have cov : K ⊆ ⋃ x ∈ K, U x :=
    fun x hx => mem_iUnion₂.mpr ⟨x,hx,show D x x < ε/3 by rw [hz]; positivity⟩
  obtain ⟨S,hSK,hfin,hcov⟩ := hK.elim_finite_subcover_image (b := K) (c := U)
    (fun x _ => ho x) cov
  have he : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ x ∈ hfin.toFinset, |F γ x - f x| ≤ ε/3 := by
    rw [eventually_all_finset]
    intro x hx
    have h := (hp x (hSK (hfin.mem_toFinset.mp hx))).sub_const (f x)
    rw [sub_self] at h
    have ha := h.abs
    rw [abs_zero] at ha
    exact ha.eventually_le_const (by positivity)
  obtain ⟨t,ht,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  change 0 < t at ht
  refine ⟨min 1 (t/2), by positivity, ?_⟩
  intro γ hγ hγ' y hy
  obtain ⟨x,hx,hyx⟩ := mem_iUnion₂.mp (hcov hy)
  obtain ⟨hγ1,hγ2⟩ := le_min_iff.mp hγ'
  have he' : |F γ x - f x| ≤ ε/3 := hsub ⟨hγ,by linarith⟩ x (hfin.mem_toFinset.mpr hx)
  have hD : D x y < ε/3 := hyx
  have hxy := bound γ hγ hγ1 x y
  rw [abs_sub_comm] at hxy
  linarith [abs_sub_le (F γ y) (F γ x) (f y), abs_sub_le (F γ x) (f x) (f y),
    hd x (hSK hx) y hy]

theorem local_approximation (ref : Published.ThermalReference g) (lim : Published.ThermalLimit g)
    (lp : PointwiseLP g) : LocalApproximation g.reference g.p := by
  intro α _ μ δ hδ
  obtain ⟨A,hA⟩ := g.long.bounded
  let K := (Icc (0:ℝ) (α+1)) ×ˢ (Icc (μ-1) (μ+1))
  let F := fun γ (x : ℝ × ℝ) => g.p x.1 γ x.2
  let f := fun x : ℝ × ℝ => pv g.reference x.1 x.2
  let D := fun x y : ℝ × ℝ =>
    (|x.2-y.2| + |x.1-y.1| * Packing.kacBound d A) * closePacking d
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hp (x : ℝ × ℝ) (hx : x ∈ K) :
      Tendsto (fun γ => F γ x) (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
    rcases hx.1.1.eq_or_lt with he | he
    · simp only [F, f, ← he, zero_attraction ref lim]
      exact tendsto_const_nhds
    · exact lp x.1 he x.2
  obtain ⟨γ₀,hγ₀,H⟩ := uniform_from_pointwise hK (F := F) (f := f) (D := D)
    (fun x => by unfold D; fun_prop) (fun x => by simp [D])
    (fun γ hγ hγ1 x y => pressure_variation lim hA hγ hγ1 x.1 y.1 x.2 y.2) hp hδ
  refine ⟨γ₀,hγ₀,fun γ hγ hγ' β hβ hb x hx => H γ hγ hγ' (β,x) ?_⟩
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  exact ⟨⟨hβ.le,show β ≤ α + 1 by linarith [(abs_le.mp hb).2]⟩,
    ⟨show μ - 1 ≤ x by linarith,show x ≤ μ + 1 by linarith⟩⟩

end QuantumVDW
