module

public import QuantumVDW.Targets
public import QuantumVDW.ScalarProof

/-! # Strengths of the attraction

The local hypotheses appearing in the covering argument are displayed
separately. They correspond to Proposition 6.2 of the quantum paper.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace QuantumVDW

variable {a : ℝ → EReal} {R : ℝ} {p : ℝ → ℝ → ℝ → ℝ}

/-- The scalar conclusion of Theorem 1.2(a), including a possibly infinite endpoint value. -/
theorem typical_strengths (had : Admissible a R) : TypicalStrengths a R :=
  ⟨scalarAE _ _ had, scalarLarge _ _ had⟩

lemma convex_add_sq {a : ℝ → EReal} (hc : ConvexFn a) {β : ℝ} (hβ : 0 ≤ β) :
    ConvexFn fun ρ => a ρ + ((β * ρ ^ 2 : ℝ) : EReal) := by
  intro x y s t hs ht hst
  have hq : β * (s * x + t * y) ^ 2 ≤ s * (β * x ^ 2) + t * (β * y ^ 2) := by
    have e : s * (β * x ^ 2) + t * (β * y ^ 2) - β * (s * x + t * y) ^ 2 = β * (s * t * (x - y) ^ 2) := by
      obtain rfl : t = 1 - s := by linarith
      ring
    have : 0 ≤ β * (s * t * (x - y) ^ 2) := by positivity
    linarith
  have hs' : (0 : EReal) ≤ (s : EReal) := by exact_mod_cast hs
  have ht' : (0 : EReal) ≤ (t : EReal) := by exact_mod_cast ht
  refine (add_le_add (hc x y s t hs ht hst) (EReal.coe_le_coe_iff.2 hq)).trans (le_of_eq ?_)
  simp only [EReal.left_distrib_of_nonneg_of_ne_top hs' (EReal.coe_ne_top s),
    EReal.left_distrib_of_nonneg_of_ne_top ht' (EReal.coe_ne_top t), EReal.coe_add, EReal.coe_mul]
  exact add_add_add_comm _ _ _ _


lemma alphaCv_nonneg (hc : ConvexFn a) : 0 ≤ alphaCv a := by
  refine Real.sInf_nonneg fun α hα => ?_
  by_contra h
  exact hα (convex_add_sq hc (β := -(α / 2)) (by linarith))

def LocalJump (a : ℝ → EReal) (p : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ α > 0, ∀ μ l r, NondegKink a α μ l r →
  ∀ ε > 0, ∃ s > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
  ∀ α' : ℝ, |α' - α| ≤ s →
    ∃ z u v, |z - μ| ≤ ε ∧ Jump (p α' γ) z u v ∧ |u - l| ≤ ε ∧ |v - r| ≤ ε

def NearKink (a : ℝ → EReal) (q : ℝ → ℝ) (α ε : ℝ) : Prop :=
  ∃ μ l r z u v, KinkWith a α μ l r ∧ l < r ∧ Jump q z u v ∧
    |u - l| ≤ ε ∧ |v - r| ≤ ε

lemma local_match (had : Admissible a R) (localJump : LocalJump a p)
    {α : ℝ} (hα : 0 < α)
    (hk : ∃ μ l r, NondegKink a α μ l r ∧ ∀ ε > 0, ∃ s > 0, ∀ α' : ℝ,
      |α' - α| < s → ∃ μ' l' r', KinkWith a α' μ' l' r' ∧ |l' - l| ≤ ε ∧ |r' - r| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∃ γ₀ > 0, ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ β ∈ Metric.ball α s, NearKink a (p β γ) β ε := by
  obtain ⟨μ, l, r, hnd, hcontinuity⟩ := hk
  obtain ⟨s, hs, γ₀, hγ₀, hj⟩ := localJump α hα μ l r hnd (ε / 2) (by linarith)
  obtain ⟨t, ht, hc⟩ := hcontinuity (ε / 2) (by linarith)
  refine ⟨min s t, lt_min hs ht, γ₀, hγ₀, fun γ hγ hγ' β hβ => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hβ
  obtain ⟨z, u, v, -, hJ, hu, hv⟩ := hj γ hγ hγ' β hβ.1.le
  obtain ⟨μ', l', r', hK, hl, hr⟩ := hc β hβ.2
  obtain ⟨-, hlt, -, -⟩ := scalarBasic _ _ had _ _ _ _ hK
  refine ⟨μ', l', r', z, u, v, hK, hlt, hJ, ?_, ?_⟩
  · rw [abs_sub_comm] at hl
    linarith [abs_sub_le u l l']
  · rw [abs_sub_comm] at hr
    linarith [abs_sub_le v r r']

/-- From the local stability assertion of Proposition 6.2, a single range
works on finitely many intervals with arbitrarily small exceptional measure. -/
theorem uniform_of_local (had : Admissible a R) (localJump : LocalJump a p) :
    UniformRange a p := by
  classical
  intro αa αb hαa _hab ε η hε hη
  have h0 : 0 < αa := (alphaCv_nonneg had.convex).trans_lt hαa
  set G : Set ℝ := {α₀ | α₀ ∈ Icc αa αb ∧ ∃ μ ρ₁ ρ₂, NondegKink a α₀ μ ρ₁ ρ₂ ∧ ∀ ε > 0, ∃ s > 0,
    ∀ α' : ℝ, |α' - α₀| < s → ∃ μ' ρ₁' ρ₂', KinkWith a α' μ' ρ₁' ρ₂' ∧ |ρ₁' - ρ₁| ≤ ε ∧ |ρ₂' - ρ₂| ≤ ε}
    with hG
  have hnull : volume (Icc αa αb \ G) = 0 := by
    have h := scalarCont _ _ had
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    rintro α ⟨hα, hαG⟩ hgood
    exact hαG ⟨hα, hgood (hαa.trans_le hα.1)⟩
  have hloc : ∀ α₀ : ℝ, ∃ s > 0, ∃ γ₀ > 0, α₀ ∈ G → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ α ∈ Metric.ball α₀ s, NearKink a (p α γ) α ε := by
    intro α₀
    by_cases h : α₀ ∈ G
    · obtain ⟨s, hs, γ₀, hγ₀, H⟩ := local_match had localJump (h0.trans_le h.1.1) h.2 hε
      exact ⟨s, hs, γ₀, hγ₀, fun _ => H⟩
    · exact ⟨1, one_pos, 1, one_pos, fun h' => absurd h' h⟩
  choose s hs γ₀ hγ₀ H using hloc
  set U : Set ℝ := ⋃ α₀ ∈ G, Metric.ball α₀ (s α₀) with hU
  have hUo : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hGU : G ⊆ U := fun α hα => mem_biUnion hα (Metric.mem_ball_self (hs α))
  obtain ⟨K, hKA, hKc, hKm⟩ := (hUo.measurableSet.inter (measurableSet_Icc (a := αa) (b := αb))).exists_isCompact_sdiff_lt
    (μ := volume) (measure_ne_top_of_subset inter_subset_right (by simp)) (ε := ENNReal.ofReal η) (by simpa using hη)
  obtain ⟨F, hFG, hKF⟩ : ∃ F : Finset ℝ, (∀ α₀ ∈ F, α₀ ∈ G) ∧ K ⊆ ⋃ α₀ ∈ F, Metric.ball α₀ (s α₀) := by
    obtain ⟨b', hb', hfin, hcov⟩ := hKc.elim_finite_subcover_image (b := G) (c := fun α₀ => Metric.ball α₀ (s α₀))
      (fun _ _ => Metric.isOpen_ball) (hKA.trans inter_subset_left)
    exact ⟨hfin.toFinset, fun α₀ h => hb' (hfin.mem_toFinset.1 h), by simpa using hcov⟩
  obtain ⟨γ₁, hγ₁, hγ₁F⟩ : ∃ γ₁ > 0, ∀ α₀ ∈ F, γ₁ ≤ γ₀ α₀ := by
    have h1 : ∀ᶠ γ : ℝ in 𝓝[>] 0, ∀ α₀ ∈ F, γ ≤ γ₀ α₀ := by
      rw [eventually_all_finset]
      intro α₀ _
      filter_upwards [Ioo_mem_nhdsGT (hγ₀ α₀)] with γ hγ using hγ.2.le
    obtain ⟨γ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨γ, h3, h2⟩
  refine ⟨γ₁, hγ₁, F.image (fun α₀ => Metric.ball α₀ (s α₀) ∩ Icc αa αb), ?_, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨α₀, -, rfl⟩ := Finset.mem_image.1 hS
    rw [Real.ball_eq_Ioo]
    exact ordConnected_Ioo.inter ordConnected_Icc
  · rw [Finset.set_biUnion_finset_image]
    exact iUnion₂_subset fun _ _ => inter_subset_right
  · rw [Finset.set_biUnion_finset_image]
    have hsub : Icc αa αb \ (⋃ α₀ ∈ F, Metric.ball α₀ (s α₀) ∩ Icc αa αb) ⊆
        (Icc αa αb \ G) ∪ ((U ∩ Icc αa αb) \ K) := by
      rintro α ⟨hα, hn⟩
      by_cases hαU : α ∈ U
      · refine Or.inr ⟨⟨hαU, hα⟩, fun hαK => hn ?_⟩
        obtain ⟨α₀, h1, h2⟩ := mem_iUnion₂.1 (hKF hαK)
        exact mem_iUnion₂.2 ⟨α₀, h1, h2, hα⟩
      · exact Or.inl ⟨hα, fun h => hαU (hGU h)⟩
    calc volume _ ≤ volume ((Icc αa αb \ G) ∪ ((U ∩ Icc αa αb) \ K)) := measure_mono hsub
      _ ≤ volume (Icc αa αb \ G) + volume ((U ∩ Icc αa αb) \ K) := measure_union_le _ _
      _ ≤ 0 + ENNReal.ofReal η := add_le_add hnull.le hKm.le
      _ = _ := zero_add _
  · rw [Finset.set_biUnion_finset_image]
    intro γ hγ hγ' α hα
    obtain ⟨α₀, h1, h2⟩ := mem_iUnion₂.1 hα
    exact H α₀ (hFG α₀ h1) γ hγ (hγ'.trans (hγ₁F α₀ h1)) α h2.1


end QuantumVDW
