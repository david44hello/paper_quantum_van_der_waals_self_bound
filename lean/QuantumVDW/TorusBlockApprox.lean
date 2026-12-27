module

public import QuantumVDW.TorusSystem
public import QuantumVDW.TorusMeasure
public import QuantumVDW.CellPenalty
public import QuantumVDW.CellReference

/-!
# Block pair approximation, `measMean` algebra, and clamped cell floor
## version 0.10 — 20261226. Proves `eq:block` for `wrapPot` (`tor_pair_approx`), symmetry/support/sum bounds for `torLowKac`, basic `measMean` linearity & identities, and the globally Lipschitz clamped quadratic floor for `TorMeasuredSystem.single_block`.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Minimal signed torus representative and `torLowKac` properties -/

/-- Minimal signed integer representative of `z : ZMod ν` in `(-ν/2, ν/2]`. -/
def torSigned1 [NeZero ν] (z : ZMod ν) : ℤ :=
  if 2 * z.val ≤ ν then (z.val : ℤ) else (z.val : ℤ) - (ν : ℤ)

/-- Minimal signed lattice representative of `k : Block d ν`. -/
def torSigned [NeZero ν] (k : Block d ν) : Site d :=
  fun a => torSigned1 (k a)

lemma torSigned1_abs_eq [NeZero ν] (z : ZMod ν) :
    |torSigned1 z| = (torCoord z : ℤ) := by
  unfold torSigned1 torCoord
  have hlt := z.val_lt
  by_cases h : 2 * z.val ≤ ν
  · rw [ite_eq_left h, abs_of_nonneg (Nat.cast_nonneg _), min_eq_left (by omega)]
  · rw [ite_eq_right h, abs_of_neg (by omega), min_eq_right (by omega)]
    omega

lemma torSigned1_neg [NeZero ν] {z : ZMod ν} (hlt : 2 * torCoord z < ν) :
    torSigned1 (-z) = -torSigned1 z := by
  by_cases hz : z = 0
  · subst hz; simp [torSigned1]
  · have hval : (-z).val = ν - z.val := by
      have hsum : (-z + z).val = 0 := by simp
      have hltz := z.val_lt
      have hltm := (-z).val_lt
      have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero z).mp h)
      have hmod := ZMod.val_add (-z) z
      rw [hsum] at hmod
      have hne0 : (-z).val + z.val ≠ 0 := by omega
      have hdvd : ν ∣ (-z).val + z.val := Nat.dvd_of_mod_eq_zero hmod.symm
      obtain ⟨q, hq⟩ := hdvd
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq
      omega
    have hltz := z.val_lt
    have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h => hz ((ZMod.val_eq_zero z).mp h)
    unfold torCoord at hlt
    unfold torSigned1
    rw [hval]
    by_cases h : 2 * z.val ≤ ν
    · have hlt' : 2 * z.val < ν := by
        rw [min_eq_left (by omega)] at hlt; omega
      rw [ite_eq_left h, ite_eq_right (by omega)]
      omega
    · have hgt' : 2 * (ν - z.val) < ν := by
        rw [min_eq_right (by omega)] at hlt; omega
      rw [ite_eq_right h, ite_eq_left (by omega)]
      omega

/-- If `|k a| > 1/(γ h) + 2` for some `a`, then `edge b g.J (γ*h) (-k) = 0`. -/
lemma edge_zero_of_far (g : Gas d) (b : Bool) {γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {k : Site d} (a : Fin d) (hfar : 1 / (γ * h) + 2 < |(k a : ℝ)|) :
    edge b g.J (γ * h) (-k) = 0 := by
  have hd : 0 < γ * h := mul_pos hγ hh
  have hzero : ∀ x ∈ band (γ * h) (-k), g.J x = 0 := fun x hx => by
    refine g.long.support x fun hmem => ?_
    have h1 := hx a
    have h2 := abs_le.mpr (hmem a (mem_univ _))
    simp only [Pi.neg_apply, Int.cast_neg] at h1
    have htri : |((γ * h) * (-(k a : ℝ)))| ≤ |x a - (γ * h) * (-(k a : ℝ))| + |x a| := by
      have := abs_sub_le ((γ * h) * (-(k a : ℝ))) (x a) 0
      rw [sub_zero, sub_zero, abs_sub_comm] at this
      linarith
    rw [abs_mul, abs_of_pos hd, abs_neg] at htri
    have h3 : 1 + 2 * (γ * h) < (γ * h) * |(k a : ℝ)| := by
      have hlt := mul_lt_mul_of_pos_left hfar hd
      have heq : γ * h * (1 / (γ * h) + 2) = 1 + 2 * (γ * h) := by field_simp [hd.ne']
      linarith
    linarith
  obtain ⟨y, hy⟩ := band_nonempty hd (-k)
  have hge := edge_nonneg g.long hd b (-k)
  cases b
  · have hle : edge false g.J (γ * h) (-k) ≤ g.J y := (edge_compare g.long hy).1
    rw [hzero y hy] at hle; exact le_antisymm hle hge
  · refine le_antisymm ?_ hge
    unfold edge
    exact Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; rw [hzero x hx]) le_rfl

lemma highFactor_zero_of_far (g : Gas d) {β γ h : ℝ} (hγ : 0 < γ) (hh : 0 < h)
    {k : Site d} (a : Fin d) (hfar : 1 / (γ * h) + 2 < |(k a : ℝ)|) :
    highFactor g β γ h k = 0 := by
  unfold highFactor weight
  rw [edge_zero_of_far g true hγ hh a hfar]
  simp

lemma linkFactor_zero_of_far (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    {k : Site d} (a : Fin d) (hfar : 1 / (γ * h) + 2 < |(k a : ℝ)|) :
    linkFactor g β γ h k = 0 := by
  have hf := factors g hβ hγ hh k
  have hh0 := highFactor_zero_of_far g (β := β) hγ hh a hfar
  linarith

lemma linkFactor_neg (g : Gas d) (β γ h : ℝ) (hγ : 0 < γ) (hh : 0 < h) (k : Site d) :
    linkFactor g β γ h (-k) = linkFactor g β γ h k := by
  unfold linkFactor weight edge
  congr 2; congr 1
  have him : g.J '' band (γ * h) (-(-k)) = g.J '' band (γ * h) (-k) := by
    ext r; constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨-x, fun a => ?_, g.long.even x⟩
      have h1 := hx a
      simp only [Pi.neg_apply, Int.cast_neg, neg_neg] at h1 ⊢
      have heq : -x a - γ * h * -(k a : ℝ) = -(x a - γ * h * (k a : ℝ)) := by ring
      rw [heq, abs_neg]; exact h1
    · rintro ⟨x, hx, rfl⟩
      refine ⟨-x, fun a => ?_, g.long.even x⟩
      have h1 := hx a
      simp only [Pi.neg_apply, Int.cast_neg, neg_neg] at h1 ⊢
      have heq : -x a - γ * h * (k a : ℝ) = -(x a - γ * h * -(k a : ℝ)) := by ring
      rw [heq, abs_neg]; exact h1
  simp only [him]

/-- When `2 * (⌈1/(γ h)⌉ + 4) < ν`, `torLowKac g β γ h k = linkFactor g β γ h (torSigned k)`. -/
lemma torLowKac_eq_signed (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν) (k : Block d ν) :
    torLowKac g β γ h k = linkFactor g β γ h (torSigned k) := by
  let m₀ : Site d := fun a => if 2 * (k a).val ≤ ν then 0 else -1
  have hm₀_mem : m₀ ∈ radiusSet d 1 := mem_radius.mpr fun a => by
    dsimp only [m₀]; split_ifs <;> norm_num
  have hm₀_eq : torLift k + (fun a => (ν : ℤ) * m₀ a) = torSigned k := by
    funext a; simp only [torLift, torSigned, torSigned1, m₀, Pi.add_apply]
    split_ifs <;> ring
  unfold torLowKac
  rw [Finset.sum_eq_single m₀ _ (fun h => absurd hm₀_mem h), hm₀_eq]
  intro m hm hne
  have hex : ∃ a : Fin d, m a ≠ m₀ a := by
    by_contra! hall; exact hne (funext hall)
  obtain ⟨a, ha⟩ := hex
  refine linkFactor_zero_of_far g hβ hγ hh a ?_
  have hceil : 1 / (γ * h) ≤ (⌈1 / (γ * h)⌉₊ : ℝ) := Nat.le_ceil _
  have hν_half : 1 / (γ * h) + 2 < (ν : ℝ) / 2 := by
    have : 2 * ((⌈1 / (γ * h)⌉₊ : ℝ) + 4) < (ν : ℝ) := by exact_mod_cast hν
    linarith
  have habs_ge : (ν : ℝ) / 2 ≤ |((torLift k a + (ν : ℤ) * m a : ℤ) : ℝ)| := by
    have hlt := (k a).val_lt
    have hm1 : |m a| ≤ 1 := mem_radius.mp hm a
    have hsub : (torLift k a + (ν : ℤ) * m a : ℤ) = torSigned1 (k a) + (ν : ℤ) * (m a - m₀ a) := by
      simp only [torLift, torSigned1, m₀]; split_ifs <;> ring
    have hdiff_ge : 1 ≤ |m a - m₀ a| := by
      rcases lt_or_gt_of_ne ha with h | h
      · rw [abs_of_neg (by omega)]; omega
      · rw [abs_of_pos (by omega)]; omega
    have hts_le : 2 * |torSigned1 (k a)| ≤ (ν : ℤ) := by
      rw [torSigned1_abs_eq]; unfold torCoord; omega
    have h2 : (ν : ℤ) ≤ 2 * |torLift k a + (ν : ℤ) * m a| := by
      rw [hsub]
      have htri := abs_sub_le ((ν : ℤ) * (m a - m₀ a)) (-torSigned1 (k a)) 0
      rw [sub_zero, sub_zero, sub_neg_eq_add, add_comm ((ν : ℤ) * _), abs_neg, abs_mul,
        abs_of_nonneg (Nat.cast_nonneg ν)] at htri
      have hmul : (ν : ℤ) ≤ (ν : ℤ) * |m a - m₀ a| := le_mul_of_one_le_right (Nat.cast_nonneg _) hdiff_ge
      linarith
    have h2R : (ν : ℝ) ≤ 2 * |((torLift k a + (ν : ℤ) * m a : ℤ) : ℝ)| := by exact_mod_cast h2
    linarith
  simpa only [Pi.add_apply] using hν_half.trans_le habs_ge

lemma torLowKac_supp (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν) {k : Block d ν}
    (hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist k 0) :
    torLowKac g β γ h k = 0 := by
  rw [torLowKac_eq_signed g hβ hγ hh hν k]
  have hex : ∃ a : Fin d, ⌈1 / (γ * h)⌉₊ + 2 < torCoord (k a) := by
    by_contra! hall
    exact hfar.not_ge (torDist_le_iff.mpr fun a => by simpa using hall a)
  obtain ⟨a, ha⟩ := hex
  refine linkFactor_zero_of_far g hβ hγ hh a ?_
  have habs : |(torSigned k a : ℝ)| = (torCoord (k a) : ℝ) := by
    have : |torSigned k a| = (torCoord (k a) : ℤ) := torSigned1_abs_eq (k a)
    exact_mod_cast this
  rw [habs]
  have h1 : (⌈1 / (γ * h)⌉₊ : ℝ) + 2 < (torCoord (k a) : ℝ) := by exact_mod_cast ha
  linarith [Nat.le_ceil (1 / (γ * h))]

lemma torLowKac_symm (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν) (k : Block d ν) :
    torLowKac g β γ h (-k) = torLowKac g β γ h k := by
  by_cases hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist k 0
  · have hfar' : ⌈1 / (γ * h)⌉₊ + 2 < torDist (-k) 0 := by
      have heq : torDist (-k) 0 = torDist k 0 := by
        have h1 := torDist_symm (-k) 0
        have h2 := torDist_add_right 0 (-k) k
        simpa using h1.trans h2.symm
      rwa [heq]
    rw [torLowKac_supp g hβ hγ hh hν hfar, torLowKac_supp g hβ hγ hh hν hfar']
  · push Not at hfar
    rw [torLowKac_eq_signed g hβ hγ hh hν (-k), torLowKac_eq_signed g hβ hγ hh hν k]
    have hneg : torSigned (-k) = -torSigned k := funext fun a => by
      have ha : torCoord (k a) ≤ ⌈1 / (γ * h)⌉₊ + 2 := by
        simpa using torDist_le_iff.mp hfar a
      exact torSigned1_neg (by omega)
    rw [hneg, linkFactor_neg g β γ h hγ hh]

lemma torLowKac_sum_le (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    (h1 : γ * h ≤ 1) [NeZero ν] :
    ∑ k : Block d ν, (h ^ d * torLowKac g β γ h k) ≤ β := by
  have hinj : Function.Injective (fun p : Block d ν × Site d => torLift p.1 + fun a => (ν : ℤ) * p.2 a) := by
    rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ heq
    have hk : k₁ = k₂ := funext fun a => by
      have h0 := congrFun heq a
      simp only [torLift, Pi.add_apply] at h0
      have hmod : (((k₁ a).val : ℤ) : ZMod ν) = (((k₂ a).val : ℤ) : ZMod ν) := by
        have := congrArg (Int.cast (R := ZMod ν)) h0
        simpa using this
      simpa using hmod
    subst hk
    have hm : m₁ = m₂ := funext fun a => by
      have h0 := congrFun heq a
      simp only [torLift, Pi.add_apply] at h0
      have hν0 : (ν : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne ν
      exact mul_left_cancel₀ hν0 (add_left_cancel h0)
    exact Prod.ext rfl hm
  let S : Finset (Site d) :=
    ((Finset.univ : Finset (Block d ν)) ×ˢ radiusSet d 1).image
      (fun p => torLift p.1 + fun a => (ν : ℤ) * p.2 a)
  have hsum_eq : ∑ k : Block d ν, torLowKac g β γ h k = ∑ s ∈ S, linkFactor g β γ h s := by
    rw [Finset.sum_image (fun p _ q _ h => hinj h), Finset.sum_product]
    rfl
  rw [← Finset.mul_sum, hsum_eq]
  calc h ^ d * ∑ s ∈ S, linkFactor g β γ h s
      ≤ h ^ d * (β / h ^ d) := mul_le_mul_of_nonneg_left (sum_factor g hβ hγ hh h1 S) (by positivity)
    _ = β := by field_simp [(pow_pos hh d).ne']

/-! ## Basic `measProb` and `measMean` properties -/

section MeasMeanProps

variable {g : Gas d} {L h D : ℝ} {Z : Type*} [Fintype Z] {z : Z}
  {u : Canonical g (cube d L) n} {Q : Z → Position d n → ℝ}

lemma measProb_nonneg (hQ : ∀ z, Outcome (Q z) D) (z : Z) : 0 ≤ measProb u Q z :=
  Finset.sum_nonneg fun i _ => mul_nonneg (u.nonneg i) (Finset.sum_nonneg fun σ _ =>
    integral_nonneg fun y => mul_nonneg ((hQ z).nonneg y) (sq_nonneg _))

lemma measProb_sum_one (hQ : ∀ z, Outcome (Q z) D) (hQsum : ∀ y, ∑ z, Q z y = 1) :
    ∑ z : Z, measProb u Q z = 1 := by
  unfold measProb
  rw [Finset.sum_comm]
  have hi (i : u.Index) : ∑ z : Z, u.p i * Slice.meanPotential (u.wave i) (Q z) = u.p i := by
    rw [← Finset.mul_sum]
    have hm : ∑ z : Z, Slice.meanPotential (u.wave i) (Q z) = 1 := by
      unfold Slice.meanPotential
      rw [Finset.sum_comm]
      have hσ (σ) : ∑ z : Z, ∫ y, Q z y * ‖(u.wave i).val σ y‖ ^ 2 = ∫ y, ‖(u.wave i).val σ y‖ ^ 2 := by
        rw [← integral_finsetSum _ fun z _ => Tensor.integrable_bm (u.wave i)
          ⟨(hQ z).smooth.continuous.measurable, 1, fun y => by
            rw [abs_of_nonneg ((hQ z).nonneg y)]; exact (hQ z).le_one y⟩ σ]
        refine integral_congr_ae (.of_forall fun y => ?_)
        dsimp only
        rw [← Finset.sum_mul, hQsum y, one_mul]
      simp_rw [hσ]
      exact (u.unit i).1
    rw [hm, mul_one]
  simp_rw [hi]
  exact u.trace

lemma outcome_bm (hQ : Outcome (Q z) D) : BM (Q z) :=
  ⟨hQ.smooth.continuous.measurable, 1, fun y => by rw [abs_of_nonneg (hQ.nonneg y)]; exact hQ.le_one y⟩

lemma measMean_const (hz : 0 < measProb u Q z) (c : ℝ) :
    measMean u Q z (fun _ => c) = c := by
  unfold measMean
  have hi (i : u.Index) : Slice.meanPotential (u.wave i) (fun y => Q z y * c) =
      c * Slice.meanPotential (u.wave i) (Q z) := by
    unfold Slice.meanPotential
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => by ring)
  simp_rw [hi, ← mul_assoc, mul_comm (u.p _), mul_assoc, ← Finset.mul_sum]
  change (measProb u Q z)⁻¹ * (c * measProb u Q z) = c
  field_simp [hz.ne']

lemma measMean_add (hQ : Outcome (Q z) D) {f₁ f₂ : Position d n → ℝ}
    (hf₁ : BM f₁) (hf₂ : BM f₂) :
    measMean u Q z (fun y => f₁ y + f₂ y) = measMean u Q z f₁ + measMean u Q z f₂ := by
  unfold measMean
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]; congr 1
  unfold Slice.meanPotential
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← integral_add (Tensor.integrable_bm (u.wave i) ((outcome_bm hQ).mul hf₁) σ)
    (Tensor.integrable_bm (u.wave i) ((outcome_bm hQ).mul hf₂) σ)]
  refine integral_congr_ae (.of_forall fun y => by ring)

lemma measMean_sub (hQ : Outcome (Q z) D) {f₁ f₂ : Position d n → ℝ}
    (hf₁ : BM f₁) (hf₂ : BM f₂) :
    measMean u Q z (fun y => f₁ y - f₂ y) = measMean u Q z f₁ - measMean u Q z f₂ := by
  have h := measMean_add (u := u) (Q := Q) hQ hf₁ hf₂.neg
  have hneg : measMean u Q z (fun y => -f₂ y) = -measMean u Q z f₂ := by
    unfold measMean
    have hi (i : u.Index) : Slice.meanPotential (u.wave i) (fun y => Q z y * -f₂ y) =
        -Slice.meanPotential (u.wave i) (fun y => Q z y * f₂ y) := by
      unfold Slice.meanPotential
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_neg]; refine integral_congr_ae (.of_forall fun y => by ring)
    simp_rw [hi, mul_neg, Finset.sum_neg_distrib, mul_neg]
  simpa only [sub_eq_add_neg, hneg] using h

lemma measMean_const_mul (c : ℝ) (f : Position d n → ℝ) :
    measMean u Q z (fun y => c * f y) = c * measMean u Q z f := by
  unfold measMean
  have hi (i : u.Index) : Slice.meanPotential (u.wave i) (fun y => Q z y * (c * f y)) =
      c * Slice.meanPotential (u.wave i) (fun y => Q z y * f y) := by
    unfold Slice.meanPotential
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y => by ring)
  have hsum : ∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * (c * f y)) =
      c * ∑ i, u.p i * Slice.meanPotential (u.wave i) (fun y => Q z y * f y) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hi i]; ring
  rw [hsum]; ring

lemma measMean_nonneg (hQ : Outcome (Q z) D) (hz : 0 ≤ measProb u Q z)
    {f : Position d n → ℝ} (hf : ∀ y, separated y → (∀ k, y k ∈ cube d L) → 0 ≤ f y) :
    0 ≤ measMean u Q z f := by
  unfold measMean
  refine mul_nonneg (inv_nonneg.mpr hz) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (u.nonneg i) (Finset.sum_nonneg fun σ _ => ?_))
  refine integral_nonneg_of_ae ?_
  filter_upwards [(u.unit i).2.1 σ] with y hy
  by_cases h0 : (u.wave i).val σ y = 0
  · simp [h0]
  · obtain ⟨hsep, hcube⟩ := hy h0
    exact mul_nonneg (mul_nonneg (hQ.nonneg y) (hf y hsep hcube)) (sq_nonneg _)

lemma measMean_mono_ae (hQ : Outcome (Q z) D) (hz : 0 ≤ measProb u Q z)
    {f₁ f₂ : Position d n → ℝ} (hf₁ : BM f₁) (hf₂ : BM f₂)
    (hle : ∀ y, separated y → (∀ k, y k ∈ cube d L) → f₁ y ≤ f₂ y) :
    measMean u Q z f₁ ≤ measMean u Q z f₂ := by
  have hnn := measMean_nonneg (u := u) (Q := Q) hQ hz (f := fun y => f₂ y - f₁ y)
    fun y hs hc => sub_nonneg.mpr (hle y hs hc)
  rw [measMean_sub hQ hf₂ hf₁] at hnn
  linarith

lemma measMean_abs_le (hQ : Outcome (Q z) D) (hz : 0 < measProb u Q z)
    {f : Position d n → ℝ} (hf : BM f) {C : ℝ}
    (hb : ∀ y, separated y → (∀ k, y k ∈ cube d L) → |f y| ≤ C) :
    |measMean u Q z f| ≤ C := by
  rw [abs_le]
  constructor
  · have h := measMean_mono_ae (u := u) (Q := Q) hQ hz.le (BM.const (-C)) hf
      fun y hs hc => (abs_le.mp (hb y hs hc)).1
    rwa [measMean_const hz] at h
  · have h := measMean_mono_ae (u := u) (Q := Q) hQ hz.le hf (BM.const C)
      fun y hs hc => (abs_le.mp (hb y hs hc)).2
    rwa [measMean_const hz] at h

lemma torDensity_bm [NeZero ν] (h : ℝ) (b : Block d ν) : BM (torDensity (n := n) h b) := by
  have hb := (number_bm (n := n) h (torLift b)).mul (BM.const (h ^ d)⁻¹)
  have heq : (fun y : Position d n => number h (torLift b) y * (h ^ d)⁻¹) = torDensity h b := by
    funext y; simp [torDensity, div_eq_mul_inv]
  rwa [← heq]

lemma measMean_torDensity [NeZero ν] {u : Canonical g (cube d ((ν : ℝ) * h)) n}
    (b : Block d ν) :
    measMean u Q z (torDensity h b) = measNum u Q z b / h ^ d := by
  have heq : torDensity (n := n) h b = fun y => (h ^ d)⁻¹ * number h (torLift b) y := by
    funext y; simp [torDensity, div_eq_mul_inv, mul_comm]
  rw [heq, measMean_const_mul, measNum, inv_mul_eq_div]

lemma measMean_pair_id [NeZero ν] {u : Canonical g (cube d ((ν : ℝ) * h)) n}
    (hQ : Outcome (Q z) D) (hz : 0 < measProb u Q z) (ρ : ℝ) (b c : Block d ν) :
    measMean u Q z (fun y => torDensity h b y * torDensity h c y) =
      (ρ * (measNum u Q z b / h ^ d) - ρ ^ 2 / 2) +
      (ρ * (measNum u Q z c / h ^ d) - ρ ^ 2 / 2) +
      measMean u Q z (fun y => (torDensity h b y - ρ) * (torDensity h c y - ρ)) := by
  have hbm_b := torDensity_bm (n := n) h b
  have hbm_c := torDensity_bm (n := n) h c
  have heq : (fun y : Position d n => torDensity h b y * torDensity h c y) =
      fun y => (ρ * torDensity h b y + ρ * torDensity h c y) +
        ((-(ρ ^ 2)) + (torDensity h b y - ρ) * (torDensity h c y - ρ)) := by
    funext y; ring
  rw [heq,
    measMean_add hQ (((BM.const ρ).mul hbm_b).add ((BM.const ρ).mul hbm_c))
      ((BM.const (-(ρ ^ 2))).add ((hbm_b.sub (BM.const ρ)).mul (hbm_c.sub (BM.const ρ)))),
    measMean_add hQ ((BM.const ρ).mul hbm_b) ((BM.const ρ).mul hbm_c),
    measMean_add hQ (BM.const (-(ρ ^ 2))) ((hbm_b.sub (BM.const ρ)).mul (hbm_c.sub (BM.const ρ))),
    measMean_const_mul, measMean_const_mul, measMean_const hz,
    measMean_torDensity, measMean_torDensity]
  ring

lemma measMean_pair_sq [NeZero ν] {u : Canonical g (cube d ((ν : ℝ) * h)) n}
    (hQ : Outcome (Q z) D) (hz : 0 < measProb u Q z) (ρ : ℝ) (b c : Block d ν) :
    |measMean u Q z (fun y => (torDensity h b y - ρ) * (torDensity h c y - ρ))| ≤
      (measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) +
       measMean u Q z (fun y => (torDensity h c y - ρ) ^ 2)) / 2 := by
  have hbm_b := (torDensity_bm (n := n) h b).sub (BM.const ρ)
  have hbm_c := (torDensity_bm (n := n) h c).sub (BM.const ρ)
  have hbm_b2 : BM (fun y : Position d n => (torDensity h b y - ρ) ^ 2) := by
    simpa only [sq] using hbm_b.mul hbm_b
  have hbm_c2 : BM (fun y : Position d n => (torDensity h c y - ρ) ^ 2) := by
    simpa only [sq] using hbm_c.mul hbm_c
  have hrhs_eq : (measMean u Q z (fun y => (torDensity h b y - ρ) ^ 2) +
        measMean u Q z (fun y => (torDensity h c y - ρ) ^ 2)) / 2 =
      measMean u Q z (fun y => (1 / 2) * ((torDensity h b y - ρ) ^ 2 + (torDensity h c y - ρ) ^ 2)) := by
    rw [measMean_const_mul, measMean_add hQ hbm_b2 hbm_c2]; ring
  rw [hrhs_eq, abs_le]
  constructor
  · have hle := measMean_mono_ae (u := u) (Q := Q) hQ hz.le
      (((BM.const (1 / 2)).mul (hbm_b2.add hbm_c2)).neg) (hbm_b.mul hbm_c)
      fun y _ _ => by nlinarith [sq_nonneg ((torDensity h b y - ρ) + (torDensity h c y - ρ))]
    have hneg : measMean u Q z (fun y => -((1 / 2) * ((torDensity h b y - ρ) ^ 2 + (torDensity h c y - ρ) ^ 2))) =
        -measMean u Q z (fun y => (1 / 2) * ((torDensity h b y - ρ) ^ 2 + (torDensity h c y - ρ) ^ 2)) := by
      simpa using measMean_const_mul (u := u) (Q := Q) (z := z) (-1)
        (fun y => (1 / 2) * ((torDensity h b y - ρ) ^ 2 + (torDensity h c y - ρ) ^ 2))
    rwa [hneg] at hle
  · exact measMean_mono_ae (u := u) (Q := Q) hQ hz.le (hbm_b.mul hbm_c)
      ((BM.const (1 / 2)).mul (hbm_b2.add hbm_c2))
      fun y _ _ => by nlinarith [sq_nonneg ((torDensity h b y - ρ) - (torDensity h c y - ρ))]

lemma measNum_cap [NeZero ν] {u : Canonical g (cube d ((ν : ℝ) * h)) n}
    (hh : 1 ≤ h) (hQ : Outcome (Q z) D) (hz : 0 < measProb u Q z) (ρ : ℝ) (b : Block d ν) :
    |measNum u Q z b / h ^ d - ρ| ≤ cap d ρ := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  conv_lhs => rw [← measMean_torDensity, ← measMean_const (u := u) (Q := Q) hz ρ,
    ← measMean_sub hQ (torDensity_bm h b) (BM.const ρ)]
  refine measMean_abs_le hQ hz ((torDensity_bm h b).sub (BM.const ρ)) fun y hs _ => ?_
  have hocc : number h (torLift b) y ≤ cellCount d h :=
    card_le_cellCount hs _ (fun a => h * ((torLift b a : ℤ) : ℝ)) hh0.le fun i hi a => by
      have := (mem_selected.mp hi) a (mem_univ _); exact ⟨this.1, this.2.le⟩
  have htd_nn : 0 ≤ torDensity h b y := div_nonneg (Nat.cast_nonneg _) (by positivity)
  have htd_le : torDensity h b y ≤ ((d : ℝ) + 3) ^ d := by
    unfold torDensity
    rw [div_le_iff₀ (pow_pos hh0 d)]
    have hc : cellCount d h ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
      unfold cellCount; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    exact hocc.trans hc
  have htri := abs_sub (torDensity h b y) ρ
  rw [abs_of_nonneg htd_nn] at htri
  unfold cap; linarith

end MeasMeanProps

/-! ## Block pair approximation `eq:block` for `wrapPot` -/

/-- Upper-envelope torus Kac weight between blocks at torus displacement `k : Block d ν`. -/
def torHighKac (g : Gas d) (β γ h : ℝ) [NeZero ν] (k : Block d ν) : ℝ :=
  ∑ m ∈ radiusSet d 1, highFactor g β γ h (torLift k + fun a => (ν : ℤ) * m a)

/-- Spread between upper and lower wrapped Kac weights at torus displacement `k`. -/
def torSpread (g : Gas d) (β γ h : ℝ) [NeZero ν] (k : Block d ν) : ℝ :=
  ∑ m ∈ radiusSet d 1, spread g β γ h (torLift k + fun a => (ν : ℤ) * m a)

lemma torSpread_nonneg (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    [NeZero ν] (k : Block d ν) : 0 ≤ torSpread g β γ h k :=
  Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (factors g hβ hγ hh _).2

lemma torSpread_supp (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν) {k : Block d ν}
    (hfar : ⌈1 / (γ * h)⌉₊ + 2 < torDist k 0) :
    torSpread g β γ h k = 0 := by
  have h0 : torHighKac g β γ h k = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    have hex : ∃ a : Fin d, ⌈1 / (γ * h)⌉₊ + 2 < torCoord (k a) := by
      by_contra! hall
      exact hfar.not_ge (torDist_le_iff.mpr fun a => by simpa using hall a)
    obtain ⟨a, ha⟩ := hex
    refine highFactor_zero_of_far g hγ hh a ?_
    have hlt := (k a).val_lt
    have hge : (torCoord (k a) : ℝ) ≤ |((torLift k a + (ν : ℤ) * m a : ℤ) : ℝ)| := by
      have h1 : (torCoord (k a) : ℤ) ≤ |((k a).val : ℤ) + (ν : ℤ) * m a| := by
        unfold torCoord
        rcases lt_trichotomy (m a) 0 with hneg | hz | hpos
        · have hle : m a ≤ -1 := by omega
          rw [abs_of_nonpos (by nlinarith : ((k a).val : ℤ) + (ν : ℤ) * m a ≤ 0)]
          have hmin : ((min (k a).val (ν - (k a).val) : ℕ) : ℤ) ≤ ((ν - (k a).val : ℕ) : ℤ) :=
            Nat.cast_le.mpr (min_le_right (k a).val (ν - (k a).val))
          rw [Nat.cast_sub hlt.le] at hmin
          nlinarith
        · rw [hz, mul_zero, add_zero, abs_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr (min_le_left (k a).val (ν - (k a).val))
        · have hge1 : 1 ≤ m a := by omega
          rw [abs_of_nonneg (by nlinarith : 0 ≤ ((k a).val : ℤ) + (ν : ℤ) * m a)]
          have hmin : ((min (k a).val (ν - (k a).val) : ℕ) : ℤ) ≤ ((k a).val : ℤ) :=
            Nat.cast_le.mpr (min_le_left (k a).val (ν - (k a).val))
          nlinarith
      exact_mod_cast h1
    have h1 : (⌈1 / (γ * h)⌉₊ : ℝ) + 2 < (torCoord (k a) : ℝ) := by exact_mod_cast ha
    simpa only [Pi.add_apply] using (lt_of_le_of_lt (by linarith [Nat.le_ceil (1 / (γ * h))]) h1).trans_le hge
  have h1 : torSpread g β γ h k = torHighKac g β γ h k - torLowKac g β γ h k := by
    unfold torSpread torHighKac torLowKac spread; rw [Finset.sum_sub_distrib]
  rw [h1, h0, torLowKac_supp g hβ hγ hh hν hfar, sub_zero]

lemma torSpread_sum_le (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    (h1 : γ * h ≤ 1) [NeZero ν] :
    ∑ k : Block d ν, torSpread g β γ h k ≤ β * (oscillation g (γ * h) / h ^ d) := by
  have hinj : Function.Injective (fun p : Block d ν × Site d => torLift p.1 + fun a => (ν : ℤ) * p.2 a) := by
    rintro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩ heq
    have hk : k₁ = k₂ := funext fun a => by
      have h0 := congrFun heq a; simp only [torLift, Pi.add_apply] at h0
      have hmod := congrArg (Int.cast (R := ZMod ν)) h0
      simpa using hmod
    subst hk
    have hm : m₁ = m₂ := funext fun a => by
      have h0 := congrFun heq a; simp only [torLift, Pi.add_apply] at h0
      exact mul_left_cancel₀ (by exact_mod_cast NeZero.ne ν) (add_left_cancel h0)
    exact Prod.ext rfl hm
  let S : Finset (Site d) :=
    ((Finset.univ : Finset (Block d ν)) ×ˢ radiusSet d 1).image
      (fun p => torLift p.1 + fun a => (ν : ℤ) * p.2 a)
  have hsum_eq : ∑ k : Block d ν, torSpread g β γ h k = ∑ s ∈ S, spread g β γ h s := by
    rw [Finset.sum_image (fun p _ q _ h => hinj h), Finset.sum_product]; rfl
  rw [hsum_eq]
  exact sum_spread g hβ hγ hh h1 S

/-- Pointwise wrapped Kac sandwich on distinct blocks `b ≠ c` when `2 * (⌈1/(γ h)⌉ + 4) < ν`. -/
lemma wrapJ_block_sandwich (g : Gas d) {β γ h : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hh : 0 < h)
    [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    {b c : Block d ν} {x y : Pt d} (hx : x ∈ box h (torLift b)) (hy : y ∈ box h (torLift c)) :
    torLowKac g β γ h (c - b) ≤ β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (x - y) ∧
    β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (x - y) ≤ torHighKac g β γ h (c - b) := by
  have hceil : 1 / (γ * h) ≤ (⌈1 / (γ * h)⌉₊ : ℝ) := Nat.le_ceil _
  have hν_half : 1 / (γ * h) + 3 < (ν : ℝ) / 2 := by
    have : 2 * ((⌈1 / (γ * h)⌉₊ : ℝ) + 4) < (ν : ℝ) := by exact_mod_cast hν
    linarith
  -- Every coordinate Δ_a = (c a).val - (b a).val has a unique m₀ a ∈ {-1, 0, 1} giving Δ_a - ν * m₀ a = torSigned (c - b) a
  let Δ : Site d := fun a => torLift c a - torLift b a
  let m₀ : Site d := fun a =>
    if Δ a = torSigned (c - b) a then 0
    else if Δ a - (ν : ℤ) = torSigned (c - b) a then 1
    else -1
  have hm₀_mem : m₀ ∈ radiusSet d 1 := mem_radius.mpr fun a => by
    dsimp only [m₀]; split_ifs <;> norm_num
  have hm₀_eq (a : Fin d) : Δ a - (ν : ℤ) * m₀ a = torSigned (c - b) a := by
    have hdiv : ((ν : ℤ) ∣ Δ a - torSigned (c - b) a) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Δ, torLift, torSigned, torSigned1, Int.cast_sub, Int.cast_natCast]
      split_ifs <;> simp
    obtain ⟨q, hq⟩ := hdiv
    have hbc_lt := (b a).val_lt; have hc_lt := (c a).val_lt
    have hΔ_bd : -((ν : ℤ) - 1) ≤ Δ a ∧ Δ a ≤ (ν : ℤ) - 1 := by
      simp only [Δ, torLift]; omega
    have hts_bd : 2 * |torSigned (c - b) a| ≤ (ν : ℤ) := by
      simp only [torSigned]; rw [torSigned1_abs_eq]; unfold torCoord; omega
    have hq_range : q = 0 ∨ q = 1 ∨ q = -1 := by
      have habs : -(ν : ℤ) ≤ 2 * torSigned (c - b) a ∧ 2 * torSigned (c - b) a ≤ (ν : ℤ) := by
        rcases le_or_gt 0 (torSigned (c - b) a) with h | h
        · rw [abs_of_nonneg h] at hts_bd; omega
        · rw [abs_of_neg h] at hts_bd; omega
      have h1 : Δ a - torSigned (c - b) a = (ν : ℤ) * q := hq
      have h2 : -(3 * (ν : ℤ)) < 2 * ((ν : ℤ) * q) ∧ 2 * ((ν : ℤ) * q) < 3 * (ν : ℤ) := by omega
      have hνpos : (0 : ℤ) < ν := by exact_mod_cast NeZero.pos ν
      have hq_lt : q < 2 := by nlinarith
      have hq_gt : -2 < q := by nlinarith
      omega
    dsimp only [m₀]
    rcases hq_range with rfl | rfl | rfl
    · rw [mul_zero] at hq; have he : Δ a = torSigned (c - b) a := by omega
      rw [ite_eq_left he]; omega
    · rw [mul_one] at hq
      have hνpos : (0 : ℤ) < ν := by exact_mod_cast NeZero.pos ν
      have h0 : Δ a ≠ torSigned (c - b) a := by omega
      have h1 : Δ a - (ν : ℤ) = torSigned (c - b) a := by omega
      rw [ite_eq_right h0, ite_eq_left h1]; omega
    · have hνpos : (0 : ℤ) < ν := by exact_mod_cast NeZero.pos ν
      have hq' : Δ a - torSigned (c - b) a = -(ν : ℤ) := by linarith
      have h0 : Δ a ≠ torSigned (c - b) a := by omega
      have h1 : Δ a - (ν : ℤ) ≠ torSigned (c - b) a := by omega
      rw [ite_eq_right h0, ite_eq_right h1]; linarith
  -- Only m = m₀ can contribute to wrapJ g γ (ν*h) (x - y)!
  have hwrap_eq : wrapJ g γ ((ν : ℝ) * h) (x - y) =
      g.J (γ • (x - y + fun a => (m₀ a : ℝ) * ((ν : ℝ) * h))) := by
    unfold wrapJ
    rw [Finset.sum_eq_single m₀ _ (fun h => absurd hm₀_mem h)]
    intro m hm hne
    have hex : ∃ a : Fin d, m a ≠ m₀ a := by by_contra! hall; exact hne (funext hall)
    obtain ⟨a, ha⟩ := hex
    refine g.long.support _ fun hmem => ?_
    have hxa := hx a (mem_univ _); have hya := hy a (mem_univ _)
    simp only [mem_Ico] at hxa hya
    have hcoord : |(γ • (x - y + fun a => (m a : ℝ) * ((ν : ℝ) * h))) a| ≤ 1 :=
      abs_le.mpr (hmem a (mem_univ _))
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at hcoord
    rw [abs_mul, abs_of_pos hγ] at hcoord
    have hdiff_ge : (ν : ℝ) / 2 ≤ |((Δ a - (ν : ℤ) * m a : ℤ) : ℝ)| := by
      have hsub : Δ a - (ν : ℤ) * m a = torSigned (c - b) a + (ν : ℤ) * (m₀ a - m a) := by
        linarith [hm₀_eq a]
      have hts_bd : 2 * |torSigned (c - b) a| ≤ (ν : ℤ) := by
        simp only [torSigned]; rw [torSigned1_abs_eq]; unfold torCoord; omega
      have h1 : 1 ≤ |m₀ a - m a| := by
        rcases lt_or_gt_of_ne ha with h | h
        · rw [abs_of_pos (by omega)]; omega
        · rw [abs_of_neg (by omega)]; omega
      have h2 : (ν : ℤ) ≤ 2 * |Δ a - (ν : ℤ) * m a| := by
        rw [hsub]
        have htri := abs_sub_le ((ν : ℤ) * (m₀ a - m a)) (-torSigned (c - b) a) 0
        rw [sub_zero, sub_zero, sub_neg_eq_add, add_comm ((ν : ℤ) * _), abs_neg, abs_mul,
          abs_of_nonneg (Nat.cast_nonneg ν)] at htri
        have hmul : (ν : ℤ) ≤ (ν : ℤ) * |m₀ a - m a| := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
        linarith
      have h2R : (ν : ℝ) ≤ 2 * |((Δ a - (ν : ℤ) * m a : ℤ) : ℝ)| := by exact_mod_cast h2
      linarith
    have hxy_close : |(x a - y a + (m a : ℝ) * ((ν : ℝ) * h)) - (-(((Δ a - (ν : ℤ) * m a : ℤ) : ℝ) * h))| ≤ h := by
      have heq : (x a - y a + (m a : ℝ) * ((ν : ℝ) * h)) - (-(((Δ a - (ν : ℤ) * m a : ℤ) : ℝ) * h)) =
          (x a - h * (torLift b a : ℝ)) - (y a - h * (torLift c a : ℝ)) := by
        simp only [Δ, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; ring
      rw [heq, abs_le]; constructor <;> linarith
    have htri := abs_sub_le (-(((Δ a - (ν : ℤ) * m a : ℤ) : ℝ) * h))
      (x a - y a + (m a : ℝ) * ((ν : ℝ) * h)) 0
    rw [sub_zero, sub_zero, abs_sub_comm, abs_neg, abs_mul, abs_of_pos hh] at htri
    have hlt1 : 1 / γ + h < |((Δ a - (ν : ℤ) * m a : ℤ) : ℝ)| * h := by
      have := mul_lt_mul_of_pos_right (hν_half.trans_le hdiff_ge) hh
      have heq : (1 / (γ * h) + 3) * h = 1 / γ + 3 * h := by field_simp [hh.ne']
      linarith
    have hlt2 : 1 / γ < |x a - y a + (m a : ℝ) * ((ν : ℝ) * h)| := by linarith
    have hlt3 : 1 < γ * |x a - y a + (m a : ℝ) * ((ν : ℝ) * h)| := by
      have h1 := mul_lt_mul_of_pos_left hlt2 hγ
      have h2 : γ * (1 / γ) = 1 := by field_simp [hγ.ne']
      linarith
    linarith
  -- And γ • (x - y + m₀ * ν * h) ∈ band (γ * h) (-torSigned (c - b))!
  have hband : γ • (x - y + fun a => (m₀ a : ℝ) * ((ν : ℝ) * h)) ∈ band (γ * h) (-torSigned (c - b)) := by
    intro a
    have hxa := hx a (mem_univ _); have hya := hy a (mem_univ _)
    simp only [mem_Ico] at hxa hya
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul, Int.cast_neg]
    have hts : (torSigned (c - b) a : ℝ) = (torLift c a : ℝ) - (torLift b a : ℝ) - (ν : ℝ) * (m₀ a : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) (hm₀_eq a)
      simpa only [Δ, Int.cast_sub, Int.cast_mul, Int.cast_natCast] using this.symm
    have hdiff : |(x a - y a + (m₀ a : ℝ) * ((ν : ℝ) * h)) - h * -(torSigned (c - b) a : ℝ)| ≤ 2 * h := by
      rw [hts, abs_le]; constructor <;> nlinarith
    have heq : γ * (x a - y a + (m₀ a : ℝ) * ((ν : ℝ) * h)) - γ * h * -(torSigned (c - b) a : ℝ) =
        γ * ((x a - y a + (m₀ a : ℝ) * ((ν : ℝ) * h)) - h * -(torSigned (c - b) a : ℝ)) := by ring
    rw [heq, abs_mul, abs_of_pos hγ]
    calc γ * _ ≤ γ * (2 * h) := mul_le_mul_of_nonneg_left hdiff hγ.le
      _ = 2 * (γ * h) := by ring
  have hcomp := edge_compare g.long hband
  have hlo_eq : linkFactor g β γ h (torSigned (c - b)) =
      β * γ ^ d * edge false g.J (γ * h) (-torSigned (c - b)) := by
    unfold linkFactor weight; rw [mul_pow]; field_simp [hh.ne']
  have hhi_eq : highFactor g β γ h (torSigned (c - b)) =
      β * γ ^ d * edge true g.J (γ * h) (-torSigned (c - b)) := by
    unfold highFactor weight; rw [mul_pow]; field_simp [hh.ne']
  rw [hwrap_eq, torLowKac_eq_signed g hβ hγ hh hν (c - b)]
  refine ⟨?_, ?_⟩
  · rw [hlo_eq]; exact mul_le_mul_of_nonneg_left hcomp.1 (by positivity)
  · have hhi_le : highFactor g β γ h (torSigned (c - b)) ≤ torHighKac g β γ h (c - b) := by
      let m₁ : Site d := fun a => if 2 * ((c - b) a).val ≤ ν then 0 else -1
      have hm₁_mem : m₁ ∈ radiusSet d 1 := mem_radius.mpr fun a => by dsimp only [m₁]; split_ifs <;> norm_num
      have hm₁_eq : torLift (c - b) + (fun a => (ν : ℤ) * m₁ a) = torSigned (c - b) := by
        funext a; simp only [torLift, torSigned, torSigned1, m₁, Pi.add_apply]; split_ifs <;> ring
      have hterm := Finset.single_le_sum
        (f := fun m : Site d => highFactor g β γ h (torLift (c - b) + fun a => (ν : ℤ) * m a))
        (fun m _ => (factors g hβ hγ hh _).1.trans (factors g hβ hγ hh _).2) hm₁_mem
      rw [hm₁_eq] at hterm
      exact hterm
    calc β * γ ^ d * g.J (γ • (x - y + fun a => (m₀ a : ℝ) * ((ν : ℝ) * h)))
        ≤ β * γ ^ d * edge true g.J (γ * h) (-torSigned (c - b)) :=
          mul_le_mul_of_nonneg_left hcomp.2 (by positivity)
      _ = highFactor g β γ h (torSigned (c - b)) := hhi_eq.symm
      _ ≤ torHighKac g β γ h (c - b) := hhi_le

/-- Short-range `g.φ` links between distinct blocks `b ≠ c` vanish for `torDist b c ≥ 2` and
are `O(h^(d-1))` for `torDist b c = 1`! -/
def phiInterC (g : Gas d) : ℝ :=
  cellPrice d g.r * siteBound d g.short.finiteRange.choose g.r

lemma phiInterC_nonneg (g : Gas d) : 0 ≤ phiInterC g := by
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  exact mul_nonneg (by unfold cellPrice facePrice; positivity) (siteBound_nonneg d _ g.r)

lemma links_phi_interblock (g : Gas d) {h : ℝ} (hh : g.r + 5 ≤ h) [NeZero ν] :
    ∀ (b c : Block d ν) (x : Position d n), b ≠ c → separated x →
      |links g.φ h (torLift b) (torLift c) x| ≤
        (if torDist (c - b) 0 ≤ 1 then phiInterC g * h ^ (d - 1) else 0) := by
  let Bφ := g.short.finiteRange.choose
  have hBφ := g.short.finiteRange.choose_spec
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh0 : 0 < h := by linarith
  have hrow := row_bound hBφ
  intro b c x hbc hx
  change |links g.φ h (torLift b) (torLift c) x| ≤
    (if torDist (c - b) 0 ≤ 1 then cellPrice d g.r * siteBound d Bφ g.r * h ^ (d - 1) else 0)
  classical
  have hdisj : Disjoint (occupants h (torLift b) x) (occupants h (torLift c) x) := by
    refine Finset.disjoint_left.mpr fun i hb hc => hbc ?_
    have heq := ((mem_box hh0).mp (mem_selected.mp hb)).symm.trans ((mem_box hh0).mp (mem_selected.mp hc))
    funext a
    have ha := congrFun heq a
    simp only [torLift, Nat.cast_inj] at ha
    exact (ZMod.val_injective ν) ha
  have hlinks_eq : links g.φ h (torLift b) (torLift c) x =
      -∑ i ∈ occupants h (torLift b) x, ∑ j ∈ occupants h (torLift c) x, g.φ (x i - x j) := by
    unfold links pairValue
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : i ≠ j := fun h => Finset.disjoint_left.mp hdisj hi (h ▸ hj)
    simp [hne]
  rw [hlinks_eq, abs_neg]
  by_cases hclose : torDist (c - b) 0 ≤ 1
  · rw [ite_eq_left hclose]
    -- Only i ∈ occupants b with x i ∈ stripSet (box h (torLift b)) g.r can interact with occupants c!
    let S_strip := (occupants h (torLift b) x).filter fun i => x i ∈ stripSet (box h (torLift b)) g.r
    have hsub_sum : ∑ i ∈ occupants h (torLift b) x, ∑ j ∈ occupants h (torLift c) x, g.φ (x i - x j) =
        ∑ i ∈ S_strip, ∑ j ∈ occupants h (torLift c) x, g.φ (x i - x j) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot => ?_
      refine Finset.sum_eq_zero fun j hj => g.short.range _ ?_
      have hxb : x i ∈ box h (torLift b) := mem_selected.mp hi
      have hxc : x j ∉ box h (torLift b) := fun hmem =>
        Finset.disjoint_left.mp hdisj (mem_selected.mpr hmem) hj
      have hdeep : g.r ≤ Metric.infDist (x i) (box h (torLift b))ᶜ := by
        by_contra! hlt
        exact hnot (Finset.mem_filter.mpr ⟨hi, hxb, fun hd => by
          change g.r + 4 < Metric.infDist (x i) (box h (torLift b))ᶜ at hd; linarith⟩)
      have hle := Metric.infDist_le_dist_of_mem (x := x i) (show x j ∈ (box h (torLift b))ᶜ from hxc)
      have hdeq : dist (x i) (x j) ≤ eucl (x i - x j) := by
        rw [dist_eq_norm_sub]
        refine (pi_norm_le_iff_of_nonneg (eucl_nonneg _)).mpr fun a => ?_
        simpa [Real.norm_eq_abs] using abs_le_eucl (x i - x j) a
      exact hdeep.trans (hle.trans hdeq)
    rw [hsub_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ S_strip, |∑ j ∈ occupants h (torLift c) x, g.φ (x i - x j)|
        ≤ ∑ _i ∈ S_strip, siteBound d Bφ g.r :=
          Finset.sum_le_sum fun i hi =>
            hrow n x hx i (occupants h (torLift c) x)
              (fun hc => Finset.disjoint_left.mp hdisj (Finset.mem_filter.mp hi).1 hc)
      _ = (S_strip.card : ℝ) * siteBound d Bφ g.r := by simp
      _ ≤ (cellPrice d g.r * h ^ (d - 1)) * siteBound d Bφ g.r := by
          refine mul_le_mul_of_nonneg_right ?_ (siteBound_nonneg d Bφ g.r)
          have hst := single_strip g.dim hr0 hh (torLift b) n x hx
          refine (Nat.cast_le.mpr (Finset.card_le_card fun i hi => ?_)).trans hst
          exact mem_selected.mpr (Finset.mem_filter.mp hi).2
      _ = _ := by ring
  · rw [ite_eq_right hclose]
    have hfar : 2 ≤ torDist (c - b) 0 := by omega
    have hex : ∃ a : Fin d, 2 ≤ torCoord ((c - b) a) := by
      by_contra! hall
      exact (not_lt.mpr hfar) (by
        have : torDist (c - b) 0 ≤ 1 := torDist_le_iff.mpr fun a => by
          have := hall a; simpa using Nat.lt_succ_iff.mp this
        omega)
    obtain ⟨a, ha⟩ := hex
    have h2le : (2 : ℝ) ≤ |((c a).val : ℝ) - ((b a).val : ℝ)| := by
      have h1 : (torCoord ((c - b) a) : ℤ) ≤ |((c a).val : ℤ) - ((b a).val : ℤ)| := by
        have hdiv : ((ν : ℤ) ∣ (((c a).val : ℤ) - ((b a).val : ℤ)) - (((c - b) a).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
        obtain ⟨q, hq⟩ := hdiv
        have hb_lt := (b a).val_lt; have hc_lt := (c a).val_lt; have hcb_lt := ((c - b) a).val_lt
        have hq01 : q = 0 ∨ q = -1 := by
          have h1 : ((c a).val : ℤ) - ((b a).val : ℤ) = (((c - b) a).val : ℤ) + (ν : ℤ) * q := by linarith
          have hνp : (0 : ℤ) < ν := by exact_mod_cast NeZero.pos ν
          have hq_lt : q < 1 := by nlinarith
          have hq_gt : -2 < q := by nlinarith
          omega
        unfold torCoord
        rcases hq01 with rfl | rfl
        · rw [mul_zero] at hq
          have he : ((c a).val : ℤ) - ((b a).val : ℤ) = (((c - b) a).val : ℤ) := by omega
          rw [he, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast min_le_left _ _
        · have he : ((c a).val : ℤ) - ((b a).val : ℤ) = -((ν - ((c - b) a).val : ℕ) : ℤ) := by
            have := ((c - b) a).val_lt; omega
          rw [he, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast min_le_right _ _
      have h2 : (2 : ℤ) ≤ |((c a).val : ℤ) - ((b a).val : ℤ)| := (by exact_mod_cast ha : (2 : ℤ) ≤ _).trans h1
      exact_mod_cast h2
    have hzero : ∑ i ∈ occupants h (torLift b) x, ∑ j ∈ occupants h (torLift c) x, g.φ (x i - x j) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => g.short.range _ ?_
      have hxb := (mem_selected.mp hi) a (mem_univ _)
      have hxc := (mem_selected.mp hj) a (mem_univ _)
      simp only [torLift, mem_Ico, Int.cast_natCast] at hxb hxc
      have habs : h ≤ |x i a - x j a| := by
        rcases le_total ((b a).val : ℝ) ((c a).val : ℝ) with hle | hle
        · rw [abs_of_nonneg (by linarith)] at h2le
          rw [abs_of_neg (by nlinarith)]; nlinarith
        · rw [abs_of_nonpos (by linarith)] at h2le
          rw [abs_of_pos (by nlinarith)]; nlinarith
      exact (by linarith : g.r ≤ h).trans (habs.trans (abs_le_eucl (x i - x j) a))
    rw [hzero, abs_zero]

/-- **Equation `(3.x)` / `(eq:block)` for `wrapPot`**:
approximates `-measPair u Q z b c` by `h^d * (h^d * torLowKac (c - b)) * E[n_b n_c]`
with error `≤ β' (c - b) * h^d`, `β' k = 0` outside `R_range`, and `∑ β' ≤ 3^d * C_φ / h + β * (d+3)^(2d) * osc(γ h)`. -/
theorem tor_pair_approx (g : Gas d) {β γ h D : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hh : g.r + 5 ≤ h) (h1 : γ * h ≤ 1) [NeZero ν] (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    {Z : Type*} [Fintype Z] (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (Q : Z → Position d n → ℝ) (hQ : ∀ z, Outcome (Q z) D) :
    ∃ β' : Block d ν → ℝ,
      (∀ k, 0 ≤ β' k) ∧
      (∑ k : Block d ν, β' k ≤ (3 : ℝ) ^ d * phiInterC g / h + β * (((d : ℝ) + 3) ^ d) ^ 2 * oscillation g (γ * h)) ∧
      (∀ k : Block d ν, ⌈1 / (γ * h)⌉₊ + 2 < torDist k 0 → β' k = 0) ∧
      ∀ z, 0 < measProb u Q z → ∀ b c : Block d ν, b ≠ c →
        |-measPair (β := β) (γ := γ) u Q z b c -
          h ^ d * (h ^ d * torLowKac g β γ h (c - b)) *
            measMean u Q z (fun y => torDensity h b y * torDensity h c y)| ≤ β' (c - b) * h ^ d := by
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := zero_lt_one.trans_le hh1
  have hCφ : 0 ≤ phiInterC g := phiInterC_nonneg g
  have hphi := links_phi_interblock (ν := ν) (n := n) g hh
  let β' : Block d ν → ℝ := fun k =>
    (if torDist k 0 ≤ 1 then phiInterC g / h else 0) +
    torSpread g β γ h k * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d
  refine ⟨β', fun k => by
    dsimp only [β']
    have := torSpread_nonneg g hβ hγ hh0 (ν := ν) k; split_ifs <;> positivity, ?_, ?_, ?_⟩
  · -- Sum of β' k
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter fun k : Block d ν => torDist k 0 ≤ 1).card ≤ 3 ^ d := by
        let f : Site d → Block d ν := fun s => torProj ν s
        have hsub : (Finset.univ.filter fun k : Block d ν => torDist k 0 ≤ 1) ⊆ (radiusSet d 1).image f := by
          intro k hk
          refine Finset.mem_image.mpr ⟨torSigned k, ?_, ?_⟩
          · rw [mem_radius]; intro a
            have h1 := torDist_le_iff.mp (Finset.mem_filter.mp hk).2 a
            simp only [Pi.zero_apply, sub_zero] at h1
            simp only [torSigned]
            rw [torSigned1_abs_eq]; exact Nat.cast_le.mpr h1
          · funext a; simp only [f, torProj, torSigned, torSigned1]; split_ifs <;> simp
        calc _ ≤ ((radiusSet d 1).image f).card := Finset.card_le_card hsub
          _ ≤ (radiusSet d 1).card := Finset.card_image_le
          _ = 3 ^ d := by simp [radiusSet, Pi.card_Icc, Int.card_Icc]
      calc (((Finset.univ.filter fun k : Block d ν => torDist k 0 ≤ 1).card : ℝ)) * (phiInterC g / h)
          ≤ (3 : ℝ) ^ d * (phiInterC g / h) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = (3 : ℝ) ^ d * phiInterC g / h := by ring
    · simp_rw [← Finset.sum_mul]
      calc (∑ k : Block d ν, torSpread g β γ h k) * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d
          ≤ (β * (oscillation g (γ * h) / h ^ d)) * (((d : ℝ) + 3) ^ d) ^ 2 * h ^ d :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (torSpread_sum_le g hβ hγ hh0 h1) (by positivity)) (by positivity)
        _ = β * (((d : ℝ) + 3) ^ d) ^ 2 * oscillation g (γ * h) := by field_simp [(pow_pos hh0 d).ne']
  · -- Support of β'
    intro k hfar
    dsimp only [β']
    rw [ite_eq_right (by omega), torSpread_supp g hβ hγ hh0 hν hfar]
    simp
  · -- Pointwise bound inside measMean (using links_int directly, no BM needed for links!)
    intro z hz b c hbc
    have hdisj_occ (y : Position d n) : Disjoint (occupants h (torLift b) y) (occupants h (torLift c) y) := by
      refine Finset.disjoint_left.mpr fun i hb hc => hbc ?_
      have heq := ((mem_box hh0).mp (mem_selected.mp hb)).symm.trans ((mem_box hh0).mp (mem_selected.mp hc))
      funext a; have ha := congrFun heq a; simp only [torLift, Nat.cast_inj] at ha
      exact (ZMod.val_injective ν) ha
    have hv := wrapPot_short g hβ.le hγ (mul_pos ((Nat.cast_pos (α := ℝ)).mpr (NeZero.pos ν)) hh0)
    have hpt (y : Position d n) (hs : separated y) :
        |links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y -
          h ^ d * (h ^ d * torLowKac g β γ h (c - b)) * (torDensity h b y * torDensity h c y)| ≤
        β' (c - b) * h ^ d := by
      have hlinks_split : links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y =
          links g.φ h (torLift b) (torLift c) y +
          ∑ i ∈ occupants h (torLift b) y, ∑ j ∈ occupants h (torLift c) y,
            β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (y i - y j) := by
        unfold links pairValue wrapPot
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : i ≠ j := fun h => Finset.disjoint_left.mp (hdisj_occ y) hi (h ▸ hj)
        simp only [hne, ne_eq, not_false_eq_true, ite_true]; ring
      have hKac_lo : torLowKac g β γ h (c - b) * (number h (torLift b) y * number h (torLift c) y) ≤
          ∑ i ∈ occupants h (torLift b) y, ∑ j ∈ occupants h (torLift c) y,
            β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (y i - y j) := by
        calc _ = ∑ _i ∈ occupants h (torLift b) y, ∑ _j ∈ occupants h (torLift c) y,
                torLowKac g β γ h (c - b) := by simp [number]; ring
          _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
                (wrapJ_block_sandwich g hβ hγ hh0 hν (mem_selected.mp hi) (mem_selected.mp hj)).1
      have hKac_hi : ∑ i ∈ occupants h (torLift b) y, ∑ j ∈ occupants h (torLift c) y,
            β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (y i - y j) ≤
          torHighKac g β γ h (c - b) * (number h (torLift b) y * number h (torLift c) y) := by
        calc _ ≤ ∑ _i ∈ occupants h (torLift b) y, ∑ _j ∈ occupants h (torLift c) y,
                torHighKac g β γ h (c - b) :=
                Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
                  (wrapJ_block_sandwich g hβ hγ hh0 hν (mem_selected.mp hi) (mem_selected.mp hj)).2
          _ = _ := by simp [number]; ring
      have htd_eq : h ^ d * (h ^ d * torLowKac g β γ h (c - b)) * (torDensity h b y * torDensity h c y) =
          torLowKac g β γ h (c - b) * (number h (torLift b) y * number h (torLift c) y) := by
        unfold torDensity; field_simp [(pow_pos hh0 d).ne']
      have hKac_diff : |∑ i ∈ occupants h (torLift b) y, ∑ j ∈ occupants h (torLift c) y,
            β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (y i - y j) -
            torLowKac g β γ h (c - b) * (number h (torLift b) y * number h (torLift c) y)| ≤
          torSpread g β γ h (c - b) * (number h (torLift b) y * number h (torLift c) y) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hKac_lo)]
        have hsp : torSpread g β γ h (c - b) = torHighKac g β γ h (c - b) - torLowKac g β γ h (c - b) := by
          unfold torSpread torHighKac torLowKac spread; rw [Finset.sum_sub_distrib]
        rw [hsp]; nlinarith
      have hnum_le (a : Block d ν) : number h (torLift a) y ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
        have h1 : number h (torLift a) y ≤ cellCount d h :=
          card_le_cellCount hs _ (fun j => h * ((torLift a j : ℤ) : ℝ)) hh0.le fun i hi j => by
            have := (mem_selected.mp hi) j (mem_univ _); exact ⟨this.1, this.2.le⟩
        have h2 : cellCount d h ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
          unfold cellCount; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
        exact h1.trans h2
      have hprod_le : number h (torLift b) y * number h (torLift c) y ≤
          (((d : ℝ) + 3) ^ d) ^ 2 * (h ^ d) ^ 2 := by
        calc number h (torLift b) y * number h (torLift c) y
            ≤ (((d : ℝ) + 3) ^ d * h ^ d) * (((d : ℝ) + 3) ^ d * h ^ d) :=
              mul_le_mul (hnum_le b) (hnum_le c) (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      have hphi_bd : |links g.φ h (torLift b) (torLift c) y| ≤
          (if torDist (c - b) 0 ≤ 1 then phiInterC g / h else 0) * h ^ d := by
        refine (hphi b c y hbc hs).trans (le_of_eq ?_)
        split_ifs
        · have hd1 : 1 ≤ d := by have := g.dim; omega
          have hpow : h ^ d = h ^ (d - 1) * h := by rw [← pow_succ, Nat.sub_add_cancel hd1]
          rw [hpow]; field_simp [hh0.ne']
        · simp
      rw [hlinks_split, htd_eq, add_sub_assoc]
      calc _ ≤ |links g.φ h (torLift b) (torLift c) y| +
              |∑ i ∈ occupants h (torLift b) y, ∑ j ∈ occupants h (torLift c) y,
                β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (y i - y j) -
                torLowKac g β γ h (c - b) * (number h (torLift b) y * number h (torLift c) y)| :=
            abs_add_le _ _
        _ ≤ (if torDist (c - b) 0 ≤ 1 then phiInterC g / h else 0) * h ^ d +
              torSpread g β γ h (c - b) * ((((d : ℝ) + 3) ^ d) ^ 2 * (h ^ d) ^ 2) :=
            add_le_add hphi_bd (hKac_diff.trans (mul_le_mul_of_nonneg_left hprod_le
              (torSpread_nonneg g hβ hγ hh0 (c - b))))
        _ = β' (c - b) * h ^ d := by dsimp only [β']; ring
    -- Integrate hpt under measMean u Q z!
    set fL := links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c)
    set fR := fun y : Position d n =>
      h ^ d * (h ^ d * torLowKac g β γ h (c - b)) * (torDensity h b y * torDensity h c y)
    have hneg_mp : -measPair (β := β) (γ := γ) u Q z b c = measMean u Q z fL := by
      unfold measPair; ring
    have hmul_fR : h ^ d * (h ^ d * torLowKac g β γ h (c - b)) *
        measMean u Q z (fun y => torDensity h b y * torDensity h c y) = measMean u Q z fR :=
      (measMean_const_mul _ _).symm
    rw [hneg_mp, hmul_fR]
    have hdiff_eq : measMean u Q z fL - measMean u Q z fR =
        (measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ, ∫ y, (Q z y * (fL y - fR y)) * ‖(u.wave i).val σ y‖ ^ 2 := by
      unfold measMean Slice.meanPotential
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      have hiL : Integrable (fun y => (Q z y * fL y) * ‖(u.wave i).val σ y‖ ^ 2) := by
        have hli := links_int hv (fun σ' => by
          filter_upwards [(u.unit i).2.1 σ'] with y hy hne; exact (hy hne).1) h (torLift b) (torLift c) σ
        have hmul : (fun y => (Q z y * fL y) * ‖(u.wave i).val σ y‖ ^ 2) =
            fun y => Q z y * (fL y * ‖(u.wave i).val σ y‖ ^ 2) := by funext y; ring
        rw [hmul]
        exact hli.bdd_mul (hQ z).smooth.continuous.aestronglyMeasurable
          (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg ((hQ z).nonneg y)]; exact (hQ z).le_one y)
      have hiR : Integrable (fun y => (Q z y * fR y) * ‖(u.wave i).val σ y‖ ^ 2) :=
        Tensor.integrable_bm (u.wave i)
          ((outcome_bm (hQ z)).mul ((BM.const _).mul ((torDensity_bm h b).mul (torDensity_bm h c)))) σ
      rw [← integral_sub hiL hiR]
      refine integral_congr_ae (.of_forall fun y => by ring)
    rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hz)]
    have hsum_bd : |∑ i, u.p i * ∑ σ, ∫ y, (Q z y * (fL y - fR y)) * ‖(u.wave i).val σ y‖ ^ 2| ≤
        measProb u Q z * (β' (c - b) * h ^ d) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |u.p i * ∑ σ, ∫ y, (Q z y * (fL y - fR y)) * ‖(u.wave i).val σ y‖ ^ 2|
          ≤ ∑ i, u.p i * (Slice.meanPotential (u.wave i) (Q z) * (β' (c - b) * h ^ d)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul, abs_of_nonneg (u.nonneg i)]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (u.nonneg i)
            unfold Slice.meanPotential
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun σ _ => ?_
            refine (abs_integral_le_integral_abs).trans ?_
            rw [← integral_mul_const]
            have hintQ : Integrable (fun y => (Q z y * ‖(u.wave i).val σ y‖ ^ 2) * (β' (c - b) * h ^ d)) :=
              (Tensor.integrable_bm (u.wave i) (outcome_bm (hQ z)) σ).mul_const _
            have hiL : Integrable (fun y => (Q z y * fL y) * ‖(u.wave i).val σ y‖ ^ 2) := by
              have hli := links_int hv (fun σ' => by
                filter_upwards [(u.unit i).2.1 σ'] with y hy hne; exact (hy hne).1) h (torLift b) (torLift c) σ
              have hmul : (fun y => (Q z y * fL y) * ‖(u.wave i).val σ y‖ ^ 2) =
                  fun y => Q z y * (fL y * ‖(u.wave i).val σ y‖ ^ 2) := by funext y; ring
              rw [hmul]
              exact hli.bdd_mul (hQ z).smooth.continuous.aestronglyMeasurable
                (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg ((hQ z).nonneg y)]; exact (hQ z).le_one y)
            have hiR : Integrable (fun y => (Q z y * fR y) * ‖(u.wave i).val σ y‖ ^ 2) :=
              Tensor.integrable_bm (u.wave i)
                ((outcome_bm (hQ z)).mul ((BM.const _).mul ((torDensity_bm h b).mul (torDensity_bm h c)))) σ
            have hiDiff : Integrable (fun y => |(Q z y * (fL y - fR y)) * ‖(u.wave i).val σ y‖ ^ 2|) := by
              have hsub := (hiL.sub hiR).abs
              refine hsub.congr (.of_forall fun y => ?_)
              simp only [Pi.sub_apply]; congr 1; ring
            refine integral_mono_ae hiDiff hintQ ?_
            filter_upwards [(u.unit i).2.1 σ] with y hy
            by_cases h0 : (u.wave i).val σ y = 0
            · simp [h0]
            · rw [abs_mul, abs_mul, abs_of_nonneg ((hQ z).nonneg y), abs_of_nonneg (sq_nonneg ‖(u.wave i).val σ y‖)]
              have h1 : |fL y - fR y| ≤ β' (c - b) * h ^ d := hpt y (hy h0).1
              have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ((hQ z).nonneg y) (sq_nonneg ‖(u.wave i).val σ y‖))
              linarith
        _ = measProb u Q z * (β' (c - b) * h ^ d) := by
            unfold measProb; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    calc (measProb u Q z)⁻¹ * |∑ i, _|
        ≤ (measProb u Q z)⁻¹ * (measProb u Q z * (β' (c - b) * h ^ d)) :=
          mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hz.le)
      _ = β' (c - b) * h ^ d := by field_simp [hz.ne']

/-! ## Clamped globally Lipschitz quadratic floor for `TorMeasuredSystem.single_block` -/

/-- Given `NondegKink g.reference α μ l r`, constructs a globally Lipschitz lower bound `c_floor : ℕ → ℝ`
with Lipschitz constant `Lc` independent of `h` matching `Canonical.quadratic` on all realizable
block particle numbers `k ≤ ⌈cellCount d h⌉₊`. -/
theorem clamped_quadratic_floor (g : Gas d) (lim : Published.ThermalLimit g)
    (ref : Published.ThermalReference g) {α μ l r : ℝ} (hα : 0 < α)
    (hk : NondegKink g.reference α μ l r) :
    ∃ c > 0, ∃ Lc ≥ 0, ∀ h : ℝ, 1 ≤ h →
      let V := (h + g.r) ^ d
      ∃ c_floor : ℕ → ℝ,
        (∀ k : ℕ, (k : ℝ) ≤ cellCount d h →
          c_floor k = μ * k + α / (2 * V) * (k : ℝ) ^ 2 +
            V * (c * min (((k : ℝ) / V - l) ^ 2) (((k : ℝ) / V - r) ^ 2) - pv g.reference α μ)) ∧
        (∀ k : ℕ, ∀ w : Canonical g (cube d h) k, w.payoff g.φ 0 ≤ -c_floor k) ∧
        (∀ k₁ k₂ : ℕ, |c_floor k₁ - c_floor k₂| ≤ Lc * |(k₁ : ℝ) - k₂|) := by
  obtain ⟨c, hc, hq⟩ := hk.quad
  let M_rho : ℝ := ((d : ℝ) + 3) ^ d + 1
  let Lc : ℝ := |μ| + α * M_rho + 2 * c * (M_rho + max |l| |r|)
  refine ⟨c, hc, Lc, by unfold Lc M_rho; positivity, fun h hh => ?_⟩
  intro V
  have hr0 : 0 ≤ g.r := zero_le_one.trans g.short.one_le
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hV_ge : h ^ d ≤ V := pow_le_pow_left₀ hh0.le (by linarith) d
  have hV_pos : 0 < V := lt_of_lt_of_le (pow_pos hh0 d) hV_ge
  let Kmax : ℕ := ⌈cellCount d h⌉₊
  let f : ℝ → ℝ := fun t =>
    μ * t + α / (2 * V) * t ^ 2 + V * (c * min ((t / V - l) ^ 2) ((t / V - r) ^ 2) - pv g.reference α μ)
  let c_floor : ℕ → ℝ := fun k => f (min k Kmax : ℕ)
  have hKmax_rho : (Kmax : ℝ) / V ≤ M_rho := by
    have hceil : (Kmax : ℝ) < cellCount d h + 1 := Nat.ceil_lt_add_one (cellCount_nonneg hh0.le)
    have hcc : cellCount d h ≤ ((d : ℝ) + 3) ^ d * h ^ d := by
      unfold cellCount; rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) d
    have h1V : (1 : ℝ) ≤ V := (one_le_pow₀ hh).trans hV_ge
    rw [div_le_iff₀ hV_pos]
    unfold M_rho
    have hV1 : ((d : ℝ) + 3) ^ d * h ^ d ≤ ((d : ℝ) + 3) ^ d * V :=
      mul_le_mul_of_nonneg_left hV_ge (by positivity)
    linarith
  refine ⟨c_floor, ?_, ?_, ?_⟩
  · intro k hk_le
    have hmin : min k Kmax = k := min_eq_left (Nat.cast_le (α := ℝ).mp (hk_le.trans (Nat.le_ceil _)))
    simp only [c_floor, hmin, f]
  · intro k w
    by_cases hk_le : k ≤ Kmax
    · have hmin : min k Kmax = k := min_eq_left hk_le
      have hquad := Canonical.quadratic lim ref hh0 w hq
      dsimp only [c_floor, f]
      rw [hmin]
      linarith
    · -- No Canonical g (cube d h) k exists for k > ⌈cellCount d h⌉₊!
      exfalso
      have hpos_i : ∃ i : w.Index, 0 < w.p i := by
        by_contra! hall
        have h0 : ∑ i, w.p i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
        linarith [w.trace]
      obtain ⟨i, _⟩ := hpos_i
      have hne_zero : ∃ σ, ¬ (∀ᵐ x, (w.wave i).val σ x = 0) := by
        by_contra! hall
        have h0 : (w.wave i).mass = 0 := Finset.sum_eq_zero fun σ _ =>
          integral_eq_zero_of_ae (by filter_upwards [hall σ] with x hx; simp [hx])
        linarith [(w.unit i).1]
      obtain ⟨σ, hσ⟩ := hne_zero
      have hex_pt : ∃ x : Position d k, separated x ∧ ∀ j, x j ∈ cube d h := by
        by_contra! hno
        apply hσ
        filter_upwards [(w.unit i).2.1 σ] with x hx
        by_contra hne
        obtain ⟨hs, hc⟩ := hx hne
        obtain ⟨j, hj⟩ := hno x hs
        exact hj (hc j)
      obtain ⟨x, hs, hc⟩ := hex_pt
      have hle : (k : ℝ) ≤ cellCount d h := by
        have := card_le_cellCount hs Finset.univ (fun _ => (0 : ℝ)) hh0.le fun j _ a => by
          have := hc j a (mem_univ _); exact ⟨by linarith [this.1], by linarith [this.2]⟩
        simpa using this
      exact hk_le (Nat.cast_le (α := ℝ).mp (hle.trans (Nat.le_ceil _)))
  · -- Global Lipschitz bound |f(t₁) - f(t₂)| ≤ Lc * |t₁ - t₂| on [0, Kmax]
    have hlip_f : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ (Kmax : ℝ) → 0 ≤ t₂ → t₂ ≤ (Kmax : ℝ) →
        |f t₁ - f t₂| ≤ Lc * |t₁ - t₂| := by
      intro t₁ t₂ ht10 ht1m ht20 ht2m
      have hr1 : t₁ / V ≤ M_rho := (div_le_div_of_nonneg_right ht1m hV_pos.le).trans hKmax_rho
      have hr2 : t₂ / V ≤ M_rho := (div_le_div_of_nonneg_right ht2m hV_pos.le).trans hKmax_rho
      have hmin_lip : |min ((t₁ / V - l) ^ 2) ((t₁ / V - r) ^ 2) -
          min ((t₂ / V - l) ^ 2) ((t₂ / V - r) ^ 2)| ≤
          2 * (M_rho + max |l| |r|) * (|t₁ - t₂| / V) := by
        have hsq_lip (ρ : ℝ) (hρ : |ρ| ≤ max |l| |r|) :
            |(t₁ / V - ρ) ^ 2 - (t₂ / V - ρ) ^ 2| ≤ 2 * (M_rho + max |l| |r|) * (|t₁ - t₂| / V) := by
          have heq : (t₁ / V - ρ) ^ 2 - (t₂ / V - ρ) ^ 2 =
              ((t₁ / V - ρ) + (t₂ / V - ρ)) * ((t₁ - t₂) / V) := by ring
          rw [heq, abs_mul, abs_div, abs_of_pos hV_pos]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h1 : |t₁ / V - ρ| ≤ M_rho + max |l| |r| :=
            (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (div_nonneg ht10 hV_pos.le)]; exact hr1) hρ)
          have h2 : |t₂ / V - ρ| ≤ M_rho + max |l| |r| :=
            (abs_sub _ _).trans (add_le_add (by rw [abs_of_nonneg (div_nonneg ht20 hV_pos.le)]; exact hr2) hρ)
          exact (abs_add_le _ _).trans (by linarith)
        have htri : |min ((t₁ / V - l) ^ 2) ((t₁ / V - r) ^ 2) -
            min ((t₂ / V - l) ^ 2) ((t₂ / V - r) ^ 2)| ≤
            max |(t₁ / V - l) ^ 2 - (t₂ / V - l) ^ 2| |(t₁ / V - r) ^ 2 - (t₂ / V - r) ^ 2| := by
          set a1 := (t₁ / V - l) ^ 2; set b1 := (t₁ / V - r) ^ 2
          set a2 := (t₂ / V - l) ^ 2; set b2 := (t₂ / V - r) ^ 2
          set M := max |a1 - a2| |b1 - b2|
          have ha : |a1 - a2| ≤ M := le_max_left _ _
          have hb : |b1 - b2| ≤ M := le_max_right _ _
          rw [abs_le]
          constructor
          · rcases le_total a1 b1 with h1 | h1
            · rw [min_eq_left h1]; linarith [(abs_le.mp ha).1, min_le_left a2 b2]
            · rw [min_eq_right h1]; linarith [(abs_le.mp hb).1, min_le_right a2 b2]
          · rcases le_total a2 b2 with h2 | h2
            · rw [min_eq_left h2]; linarith [(abs_le.mp ha).2, min_le_left a1 b1]
            · rw [min_eq_right h2]; linarith [(abs_le.mp hb).2, min_le_right a1 b1]
        exact htri.trans (max_le (hsq_lip l (le_max_left _ _)) (hsq_lip r (le_max_right _ _)))
      have hf_diff : f t₁ - f t₂ =
          μ * (t₁ - t₂) + α / (2 * V) * ((t₁ + t₂) * (t₁ - t₂)) +
          V * c * (min ((t₁ / V - l) ^ 2) ((t₁ / V - r) ^ 2) - min ((t₂ / V - l) ^ 2) ((t₂ / V - r) ^ 2)) := by
        unfold f; ring
      rw [hf_diff]
      have h1 : |μ * (t₁ - t₂)| = |μ| * |t₁ - t₂| := abs_mul _ _
      have h2 : |α / (2 * V) * ((t₁ + t₂) * (t₁ - t₂))| ≤ α * M_rho * |t₁ - t₂| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < α / (2 * V)),
          abs_of_nonneg (by linarith : 0 ≤ t₁ + t₂)]
        have hsum : (t₁ + t₂) / (2 * V) ≤ M_rho := by
          have heq : (t₁ + t₂) / (2 * V) = (t₁ / V + t₂ / V) / 2 := by ring
          linarith
        calc α / (2 * V) * ((t₁ + t₂) * |t₁ - t₂|)
            = α * ((t₁ + t₂) / (2 * V)) * |t₁ - t₂| := by ring
          _ ≤ α * M_rho * |t₁ - t₂| := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum hα.le) (abs_nonneg _)
      have h3 : |V * c * (min ((t₁ / V - l) ^ 2) ((t₁ / V - r) ^ 2) - min ((t₂ / V - l) ^ 2) ((t₂ / V - r) ^ 2))| ≤
          2 * c * (M_rho + max |l| |r|) * |t₁ - t₂| := by
        rw [abs_mul, abs_of_pos (mul_pos hV_pos hc)]
        calc V * c * _ ≤ V * c * (2 * (M_rho + max |l| |r|) * (|t₁ - t₂| / V)) :=
              mul_le_mul_of_nonneg_left hmin_lip (by positivity)
          _ = 2 * c * (M_rho + max |l| |r|) * |t₁ - t₂| := by field_simp [hV_pos.ne']
      calc _ ≤ |μ * (t₁ - t₂) + α / (2 * V) * ((t₁ + t₂) * (t₁ - t₂))| +
              |V * c * (min ((t₁ / V - l) ^ 2) ((t₁ / V - r) ^ 2) - min ((t₂ / V - l) ^ 2) ((t₂ / V - r) ^ 2))| :=
            abs_add_le _ _
        _ ≤ |μ * (t₁ - t₂)| + |α / (2 * V) * ((t₁ + t₂) * (t₁ - t₂))| +
              |V * c * (min ((t₁ / V - l) ^ 2) ((t₁ / V - r) ^ 2) - min ((t₂ / V - l) ^ 2) ((t₂ / V - r) ^ 2))| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ Lc * |t₁ - t₂| := by unfold Lc; linarith
    intro k₁ k₂
    have hcl : |((min k₁ Kmax : ℕ) : ℝ) - ((min k₂ Kmax : ℕ) : ℝ)| ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
      simp only [Nat.cast_min]
      rcases le_total (k₁ : ℝ) (Kmax : ℝ) with h1 | h1 <;> rcases le_total (k₂ : ℝ) (Kmax : ℝ) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]
      · rw [min_eq_left h1, min_eq_right h2, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
    refine (hlip_f _ _ (Nat.cast_nonneg _) (by exact_mod_cast min_le_right k₁ Kmax)
      (Nat.cast_nonneg _) (by exact_mod_cast min_le_right k₂ Kmax)).trans ?_
    exact mul_le_mul_of_nonneg_left hcl (by unfold Lc M_rho; positivity)

end QuantumVDW.TwoPhase
