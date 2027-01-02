module

public import QuantumVDW.TorusCharge
public import QuantumVDW.TorusPay
public import QuantumVDW.TorusTail
public import QuantumVDW.TorusGlue
public import QuantumVDW.TorusBlockApprox
public import QuantumVDW.WallLayer

/-!
# Proposition 5.1 (Splitting) on `TorMeasuredSystem`
## version 0.10 — 20261226. Decomposes `-u.payoff (wrapPot)` into `phaseFreeEnergy A1 l + phaseFreeEnergy A2 r`, single-block `A0` energies, inter-block gradient payments, seam cross-terms, measurement Fisher cost, and partition entropy.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus Glue Corridor Kac GridCut Packing Truncate _root_.QuantumVDW.Localization

variable {d ν n : ℕ}

/-! ## Step 1: Subadditivity of `sys.S` over `A1 ∪ A2 ∪ A0` -/

lemma ssa_union_le {S : Finset (Block d ν) → ℝ}
    (hnn : ∀ A, 0 ≤ S A) (hssa : ∀ A B, S (A ∪ B) + S (A ∩ B) ≤ S A + S B)
    (A B : Finset (Block d ν)) : S (A ∪ B) ≤ S A + S B := by
  linarith [hssa A B, hnn (A ∩ B)]

lemma ssa_finset_sum {S : Finset (Block d ν) → ℝ}
    (hempty : S ∅ = 0) (hnn : ∀ A, 0 ≤ S A)
    (hssa : ∀ A B, S (A ∪ B) + S (A ∩ B) ≤ S A + S B)
    (A : Finset (Block d ν)) : S A ≤ ∑ b ∈ A, S {b} := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [hempty]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, show insert b s = {b} ∪ s by ext x; simp]
    exact (ssa_union_le hnn hssa {b} s).trans (add_le_add le_rfl ih)

lemma ssa_partition_le [NeZero ν] {S : Finset (Block d ν) → ℝ}
    (hempty : S ∅ = 0) (hnn : ∀ A, 0 ≤ S A)
    (hssa : ∀ A B, S (A ∪ B) + S (A ∩ B) ≤ S A + S B)
    {A0 A1 A2 : Finset (Block d ν)} (hcov : A0 ∪ A1 ∪ A2 = Finset.univ) :
    S Finset.univ ≤ S A1 + S A2 + ∑ b ∈ A0, S {b} := by
  rw [← hcov]
  calc S (A0 ∪ A1 ∪ A2)
      ≤ S (A0 ∪ A1) + S A2 := ssa_union_le hnn hssa (A0 ∪ A1) A2
    _ ≤ (S A0 + S A1) + S A2 := add_le_add (ssa_union_le hnn hssa A0 A1) le_rfl
    _ ≤ (∑ b ∈ A0, S {b}) + S A1 + S A2 := add_le_add (add_le_add (ssa_finset_sum hempty hnn hssa A0) le_rfl) le_rfl
    _ = S A1 + S A2 + ∑ b ∈ A0, S {b} := by ring

/-! ## Step 2: Block decomposition of kinetic energy, particle count, and wrapped interaction -/

/-- Sum of `blockKin` over all blocks `b : Block d ν` is at most `g.K * φ.kinetic`. -/
lemma sum_blockKin_le [NeZero ν] {g : Gas d} {h : ℝ} (hh : 0 < h) (φ : Sector g n) :
    ∑ b : Block d ν, blockKin g h φ b ≤ g.K * φ.kinetic := by
  unfold blockKin Wave.kinetic
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ g.kinetic_pos.le
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hmeas (b : Block d ν) : MeasurableSet {y : Position d n | y j ∈ box h (torLift b)} :=
    (measurable_box h (torLift b)).preimage (measurable_pi_apply j)
  have hdisj : Pairwise fun b₁ b₂ : Block d ν =>
      Disjoint {y : Position d n | y j ∈ box h (torLift b₁)} {y : Position d n | y j ∈ box h (torLift b₂)} := by
    intro b₁ b₂ hne
    refine Set.disjoint_left.mpr fun y h1 h2 => hne ?_
    have heq := ((mem_box hh).mp h1).symm.trans ((mem_box hh).mp h2)
    funext k; have hk := congrFun heq k; simp only [torLift, Nat.cast_inj] at hk
    exact (ZMod.val_injective ν) hk
  have hgrad_int : Integrable (fun y => ‖φ.grad σ j a y‖ ^ 2) :=
    (φ.gradSquare σ j a).norm.integrable_sq
  rw [← MeasureTheory.integral_biUnion_finset _ (fun b _ => hmeas b) (fun b₁ _ b₂ _ hne => hdisj hne)
    (fun b _ => hgrad_int.integrableOn)]
  exact setIntegral_le_integral hgrad_int (.of_forall fun _ => sq_nonneg _)

/-- Sum of `measProb u Q z * ∑ b, measKin u hD hQ z b` is at most state kinetic energy plus
`g.K` times expected Fisher measurement cost. -/
lemma sum_measKin_le [NeZero ν] {g : Gas d} {h D : ℝ} (hh : 0 < h) (hD : 0 ≤ D)
    {Z : Type*} [Fintype Z] (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (Q : Z → Position d n → ℝ) (hQ : ∀ z, Outcome (Q z) D)
    (hQsum : ∀ y, ∑ z, Q z y = 1) :
    ∑ z : Z, measProb u Q z * ∑ b : Block d ν, measKin u hD hQ z b ≤
      g.K * (∑ i, u.p i * (u.wave i).kinetic) +
      g.K * ∑ i, u.p i * ∑ σ, ∑ j : Fin n, ∑ a : Fin d,
        ∫ y, (∑ z : Z, fderiv ℝ (Q z) y (dir j a) ^ 2 / (4 * Q z y)) * ‖(u.wave i).val σ y‖ ^ 2 := by
  have hterm (z : Z) : measProb u Q z * ∑ b : Block d ν, measKin u hD hQ z b =
      ∑ i, u.p i * ∑ b : Block d ν, blockKin g h (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)) b := by
    by_cases hz : measProb u Q z = 0
    · rw [hz, zero_mul]
      rcases (hQ z).pos_or_zero with hpos | hzero
      · exfalso
        have hex_i : ∃ i, 0 < u.p i := by
          by_contra! hall; linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i, u.trace]
        obtain ⟨i, hi⟩ := hex_i
        have hm_pos : 0 < Slice.meanPotential (u.wave i) (Q z) := by
          by_contra! hle
          have hm0 : Slice.meanPotential (u.wave i) (Q z) = 0 :=
            le_antisymm hle (Finset.sum_nonneg fun σ _ => integral_nonneg fun y =>
              mul_nonneg (hpos y).le (sq_nonneg _))
          have hσ0 (σ) : ∫ y, Q z y * ‖(u.wave i).val σ y‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun σ' _ => integral_nonneg fun y =>
              mul_nonneg (hpos y).le (sq_nonneg _)).mp hm0 σ (Finset.mem_univ σ)
          have hwave0 (σ) : ∀ᵐ y, (u.wave i).val σ y = 0 := by
            have hae := (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (hpos y).le (sq_nonneg _))
              (Tensor.integrable_bm (u.wave i) (outcome_bm (hQ z)) σ)).mp (hσ0 σ)
            filter_upwards [hae] with y hy
            have hsq0 : ‖(u.wave i).val σ y‖ ^ 2 = 0 := (mul_eq_zero.mp hy).resolve_left (hpos y).ne'
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          have hmass0 : (u.wave i).mass = 0 := Finset.sum_eq_zero fun σ _ =>
            integral_eq_zero_of_ae (by filter_upwards [hwave0 σ] with y hy; simp [hy])
          linarith [(u.unit i).1]
        have hle := Finset.single_le_sum (f := fun j => u.p j * Slice.meanPotential (u.wave j) (Q z))
          (fun j _ => mul_nonneg (u.nonneg j) (Finset.sum_nonneg fun σ _ =>
            integral_nonneg fun y => mul_nonneg (hpos y).le (sq_nonneg _))) (Finset.mem_univ i)
        have hgt : 0 < u.p i * Slice.meanPotential (u.wave i) (Q z) := mul_pos hi hm_pos
        change u.p i * Slice.meanPotential (u.wave i) (Q z) ≤ measProb u Q z at hle
        linarith
      · symm
        refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b _ => ?_)
        unfold blockKin
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun a _ => integral_eq_zero_of_ae (.of_forall fun y => ?_))
        have hsqrt0 : (fun y : Position d n => Real.sqrt (Q z y)) = fun _ => 0 := by
          funext y; simp [hzero y]
        have hgr0 : (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).grad σ j a y = 0 := by
          change ((Real.sqrt (Q z y) : ℂ) * (u.wave i).grad σ j a y +
            (fderiv ℝ (fun x => Real.sqrt (Q z x)) y (dir j a) : ℂ) * (u.wave i).val σ y) = 0
          rw [hsqrt0]; simp [hzero y]
        dsimp only; rw [hgr0]; simp
    · unfold measKin
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hz, one_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hi_le (i : u.Index) :
      ∑ z : Z, u.p i * ∑ b : Block d ν, blockKin g h (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)) b ≤
      g.K * (u.p i * (u.wave i).kinetic) +
      g.K * (u.p i * ∑ σ, ∑ j : Fin n, ∑ a : Fin d,
        ∫ y, (∑ z : Z, fderiv ℝ (Q z) y (dir j a) ^ 2 / (4 * Q z y)) * ‖(u.wave i).val σ y‖ ^ 2) := by
    calc _ ≤ ∑ z : Z, u.p i * (g.K * (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).kinetic) :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sum_blockKin_le hh _) (u.nonneg i)
      _ = g.K * (u.p i * ∑ z : Z, (Truncate.mulSmooth (u.wave i) ((hQ z).multiplier hD)).kinetic) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [Localization.sum_kinetic_outcome hD hQ hQsum (u.wave i)]; ring
  calc _ ≤ ∑ i, (g.K * (u.p i * (u.wave i).kinetic) +
        g.K * (u.p i * ∑ σ, ∑ j : Fin n, ∑ a : Fin d,
          ∫ y, (∑ z : Z, fderiv ℝ (Q z) y (dir j a) ^ 2 / (4 * Q z y)) * ‖(u.wave i).val σ y‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => hi_le i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Sum of `measProb u Q z * ∑ b, measNum u Q z b` equals `(n : ℝ)`. -/
lemma sum_measNum_eq [NeZero ν] {g : Gas d} {h D : ℝ} (hh : 0 < h)
    {Z : Type*} [Fintype Z] (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (Q : Z → Position d n → ℝ) (hQ : ∀ z, Outcome (Q z) D)
    (hQsum : ∀ y, ∑ z, Q z y = 1) :
    ∑ z : Z, measProb u Q z * ∑ b : Block d ν, measNum u Q z b = (n : ℝ) := by
  have hterm (z : Z) : measProb u Q z * ∑ b : Block d ν, measNum u Q z b =
      ∑ i, u.p i * ∑ σ, ∫ y, (Q z y * ∑ b : Block d ν, number h (torLift b) y) * ‖(u.wave i).val σ y‖ ^ 2 := by
    by_cases hz : measProb u Q z = 0
    · rw [hz, zero_mul]
      rcases (hQ z).pos_or_zero with hpos | hzero
      · exfalso
        have hex_i : ∃ i, 0 < u.p i := by
          by_contra! hall; linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i, u.trace]
        obtain ⟨i, hi⟩ := hex_i
        have hle := Finset.single_le_sum (f := fun j => u.p j * Slice.meanPotential (u.wave j) (Q z))
          (fun j _ => mul_nonneg (u.nonneg j) (Finset.sum_nonneg fun σ _ =>
            integral_nonneg fun y => mul_nonneg (hpos y).le (sq_nonneg _))) (Finset.mem_univ i)
        have h0 : Slice.meanPotential (u.wave i) (Q z) = 0 := by
          have hnn : 0 ≤ Slice.meanPotential (u.wave i) (Q z) :=
            Finset.sum_nonneg fun σ _ => integral_nonneg fun y => mul_nonneg (hpos y).le (sq_nonneg _)
          have : u.p i * Slice.meanPotential (u.wave i) (Q z) ≤ 0 := by
            change u.p i * Slice.meanPotential (u.wave i) (Q z) ≤ measProb u Q z at hle; linarith
          nlinarith
        have hwave0 (σ) : ∀ᵐ y, (u.wave i).val σ y = 0 := by
          have hσ0 : ∫ y, Q z y * ‖(u.wave i).val σ y‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun σ' _ => integral_nonneg fun y =>
              mul_nonneg (hpos y).le (sq_nonneg _)).mp h0 σ (Finset.mem_univ σ)
          have hae := (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (hpos y).le (sq_nonneg _))
            (Tensor.integrable_bm (u.wave i) (outcome_bm (hQ z)) σ)).mp hσ0
          filter_upwards [hae] with y hy
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left (hpos y).ne'))
        have hmass0 : (u.wave i).mass = 0 := Finset.sum_eq_zero fun σ _ =>
          integral_eq_zero_of_ae (by filter_upwards [hwave0 σ] with y hy; simp [hy])
        linarith [(u.unit i).1]
      · simp [hzero]
    · unfold measNum measMean Slice.meanPotential
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hz, one_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← integral_finsetSum _ fun b _ =>
        Tensor.integrable_bm (u.wave i) ((outcome_bm (hQ z)).mul (number_bm h (torLift b))) σ]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [Finset.sum_apply, ← Finset.sum_mul, ← Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hi_eq (i : u.Index) :
      ∑ z : Z, u.p i * ∑ σ, ∫ y, (Q z y * ∑ b : Block d ν, number h (torLift b) y) * ‖(u.wave i).val σ y‖ ^ 2 =
      u.p i * (n : ℝ) := by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    have hσ (σ) : ∑ z : Z, ∫ y, (Q z y * ∑ b : Block d ν, number h (torLift b) y) * ‖(u.wave i).val σ y‖ ^ 2 =
        (n : ℝ) * ∫ y, ‖(u.wave i).val σ y‖ ^ 2 := by
      rw [← integral_finsetSum _ fun z _ =>
        Tensor.integrable_bm (u.wave i) ((outcome_bm (hQ z)).mul
          (BM.sum Finset.univ fun b _ => number_bm h (torLift b))) σ, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [(u.unit i).2.1 σ] with y hy
      by_cases h0 : (u.wave i).val σ y = 0
      · simp [h0]
      · have hcube := (hy h0).2
        have hsum_num : ∑ b : Block d ν, number h (torLift b) y = (n : ℝ) := by
          have hdisj : ((Finset.univ : Finset (Block d ν)) : Set (Block d ν)).PairwiseDisjoint
              (fun b => occupants h (torLift b) y) := by
            intro b₁ _ b₂ _ hne
            refine Finset.disjoint_left.mpr fun j h1 h2 => hne ?_
            have heq := ((mem_box hh).mp (mem_selected.mp h1)).symm.trans ((mem_box hh).mp (mem_selected.mp h2))
            funext k; have hk := congrFun heq k; simp only [torLift, Nat.cast_inj] at hk
            exact (ZMod.val_injective ν) hk
          have hunion : (Finset.univ : Finset (Block d ν)).biUnion (fun b => occupants h (torLift b) y) = Finset.univ := by
            ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
            refine ⟨torProj ν (idx h (y j)), mem_selected.mpr ((mem_box hh).mpr ?_)⟩
            funext a
            have ha := hcube j a (mem_univ _)
            have h0 : 0 ≤ ⌊y j a / h⌋ := Int.floor_nonneg.mpr (div_nonneg ha.1.le hh.le)
            have hlt : ⌊y j a / h⌋ < (ν : ℤ) :=
              Int.floor_lt.mpr (by rw [Int.cast_natCast, div_lt_iff₀ hh]; exact ha.2)
            have hmod : (torProj ν (idx h (y j)) a).val = ⌊y j a / h⌋.toNat := by
              simp only [torProj, idx]
              rw [← Int.toNat_of_nonneg h0, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
              exact (Int.toNat_natCast _).symm
            simp only [torLift, idx, hmod]
            exact (Int.toNat_of_nonneg h0).symm
          have hcard : ∑ b : Block d ν, (occupants h (torLift b) y).card = n := by
            rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]
          unfold number; exact_mod_cast hcard
        rw [← Finset.sum_mul, ← Finset.sum_mul, hQsum y, one_mul, hsum_num]
    simp_rw [hσ, ← Finset.mul_sum]
    have hm : ∑ σ, ∫ y, ‖(u.wave i).val σ y‖ ^ 2 = 1 := (u.unit i).1
    rw [hm, mul_one]
  simp_rw [hi_eq, ← Finset.sum_mul, u.trace, one_mul]

/-- Sum of `measProb u Q z * (∑ b, ∑ c, measPair u Q z b c) / 2` equals `∑ i, u.p i * (u.wave i).pair (wrapPot)`. -/
lemma sum_measPair_eq [NeZero ν] {g : Gas d} {β γ h D : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hh : 0 < h)
    {Z : Type*} [Fintype Z] (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (Q : Z → Position d n → ℝ) (hQ : ∀ z, Outcome (Q z) D)
    (hQsum : ∀ y, ∑ z, Q z y = 1) :
    ∑ z : Z, measProb u Q z * ((∑ b : Block d ν, ∑ c : Block d ν, measPair (β := β) (γ := γ) u Q z b c) / 2) =
      ∑ i, u.p i * (u.wave i).pair (wrapPot g β γ ((ν : ℝ) * h)) := by
  have hv := wrapPot_short g hβ hγ (mul_pos ((Nat.cast_pos (α := ℝ)).mpr (NeZero.pos ν)) hh)
  have hint_pair (i : u.Index) (z : Z) (b c : Block d ν) (σ) :
      Integrable (fun y => (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) *
        ‖(u.wave i).val σ y‖ ^ 2) := by
    have hli := links_int hv (fun σ' => by
      filter_upwards [(u.unit i).2.1 σ'] with y hy hne; exact (hy hne).1) h (torLift b) (torLift c) σ
    have hmul : (fun y => (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) *
        ‖(u.wave i).val σ y‖ ^ 2) =
        fun y => Q z y * (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y *
          ‖(u.wave i).val σ y‖ ^ 2) := by funext y; ring
    rw [hmul]
    exact hli.bdd_mul (hQ z).smooth.continuous.aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg ((hQ z).nonneg y)]; exact (hQ z).le_one y)
  have hterm (z : Z) : measProb u Q z * ((∑ b : Block d ν, ∑ c : Block d ν, measPair (β := β) (γ := γ) u Q z b c) / 2) =
      ∑ i, u.p i * ∑ σ, ∫ y, (Q z y * (-(∑ b : Block d ν, ∑ c : Block d ν,
        links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) / 2)) * ‖(u.wave i).val σ y‖ ^ 2 := by
    by_cases hz : measProb u Q z = 0
    · rw [hz, zero_mul]
      rcases (hQ z).pos_or_zero with hpos | hzero
      · exfalso
        have hex_i : ∃ i, 0 < u.p i := by
          by_contra! hall; linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hall i, u.trace]
        obtain ⟨i, hi⟩ := hex_i
        have hle := Finset.single_le_sum (f := fun j => u.p j * Slice.meanPotential (u.wave j) (Q z))
          (fun j _ => mul_nonneg (u.nonneg j) (Finset.sum_nonneg fun σ _ =>
            integral_nonneg fun y => mul_nonneg (hpos y).le (sq_nonneg _))) (Finset.mem_univ i)
        have h0 : Slice.meanPotential (u.wave i) (Q z) = 0 := by
          have hnn : 0 ≤ Slice.meanPotential (u.wave i) (Q z) :=
            Finset.sum_nonneg fun σ _ => integral_nonneg fun y => mul_nonneg (hpos y).le (sq_nonneg _)
          have : u.p i * Slice.meanPotential (u.wave i) (Q z) ≤ 0 := by
            change u.p i * Slice.meanPotential (u.wave i) (Q z) ≤ measProb u Q z at hle; linarith
          nlinarith
        have hwave0 (σ) : ∀ᵐ y, (u.wave i).val σ y = 0 := by
          have hσ0 : ∫ y, Q z y * ‖(u.wave i).val σ y‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun σ' _ => integral_nonneg fun y =>
              mul_nonneg (hpos y).le (sq_nonneg _)).mp h0 σ (Finset.mem_univ σ)
          have hae := (integral_eq_zero_iff_of_nonneg (fun y => mul_nonneg (hpos y).le (sq_nonneg _))
            (Tensor.integrable_bm (u.wave i) (outcome_bm (hQ z)) σ)).mp hσ0
          filter_upwards [hae] with y hy
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hy).resolve_left (hpos y).ne'))
        have hmass0 : (u.wave i).mass = 0 := Finset.sum_eq_zero fun σ _ =>
          integral_eq_zero_of_ae (by filter_upwards [hwave0 σ] with y hy; simp [hy])
        linarith [(u.unit i).1]
      · simp [hzero]
    · unfold measPair measMean Slice.meanPotential
      have hneg : ∑ b : Block d ν, ∑ c : Block d ν, -((measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ,
            ∫ y, (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) * ‖(u.wave i).val σ y‖ ^ 2) =
          -(measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ,
            ∑ b : Block d ν, ∑ c : Block d ν,
              ∫ y, (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) * ‖(u.wave i).val σ y‖ ^ 2 := by
        let F (b c : Block d ν) (i : u.Index) (σ : Fin (g.spin ^ n)) : ℝ :=
          ∫ y, (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) * ‖(u.wave i).val σ y‖ ^ 2
        change ∑ b : Block d ν, ∑ c : Block d ν, -((measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ, F b c i σ) =
          -(measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ, ∑ b : Block d ν, ∑ c : Block d ν, F b c i σ
        calc ∑ b : Block d ν, ∑ c : Block d ν, -((measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ, F b c i σ)
            = -(measProb u Q z)⁻¹ * ∑ b : Block d ν, ∑ c : Block d ν, ∑ i, u.p i * ∑ σ, F b c i σ := by
              simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, neg_mul]
          _ = -(measProb u Q z)⁻¹ * ∑ b : Block d ν, ∑ i, u.p i * ∑ σ, ∑ c : Block d ν, F b c i σ := by
              congr 1; refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
          _ = -(measProb u Q z)⁻¹ * ∑ i, ∑ b : Block d ν, u.p i * ∑ σ, ∑ c : Block d ν, F b c i σ := by
              congr 1; exact Finset.sum_comm
          _ = -(measProb u Q z)⁻¹ * ∑ i, u.p i * ∑ σ, ∑ b : Block d ν, ∑ c : Block d ν, F b c i σ := by
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm
      rw [hneg]
      have hcancel : measProb u Q z * ((-(measProb u Q z)⁻¹ *
          ∑ i, u.p i * ∑ σ, ∑ b : Block d ν, ∑ c : Block d ν,
            ∫ y, (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) * ‖(u.wave i).val σ y‖ ^ 2) / 2) =
          ∑ i, u.p i * ∑ σ, -(∑ b : Block d ν, ∑ c : Block d ν,
            ∫ y, (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) * ‖(u.wave i).val σ y‖ ^ 2) / 2 := by
        have h1 : measProb u Q z * -(measProb u Q z)⁻¹ = -1 := by field_simp [hz]
        rw [← mul_div_assoc, ← mul_assoc, h1, neg_one_mul, neg_div, Finset.sum_div,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_div_assoc, ← mul_neg, Finset.sum_div, ← Finset.sum_neg_distrib]
        refine congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ => ?_)
        ring
      rw [hcancel]
      refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ => ?_)
      have hinner (b : Block d ν) :
          ∑ c : Block d ν, ∫ y, (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) * ‖(u.wave i).val σ y‖ ^ 2 =
          ∫ y, ∑ c : Block d ν, (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) * ‖(u.wave i).val σ y‖ ^ 2 :=
        (integral_finsetSum _ fun c _ => hint_pair i z b c σ).symm
      simp_rw [hinner]
      rw [← integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hint_pair i z b c σ,
        ← integral_neg, ← integral_div]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; congr 1
  unfold Wave.pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hint_z (z : Z) : Integrable (fun y => (Q z y * (-(∑ b : Block d ν, ∑ c : Block d ν,
      links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) / 2)) * ‖(u.wave i).val σ y‖ ^ 2) := by
    have hsum := ((integrable_finsetSum (Finset.univ : Finset (Block d ν)) fun b _ =>
      integrable_finsetSum (Finset.univ : Finset (Block d ν)) fun c _ => hint_pair i z b c σ).neg).div_const 2
    refine hsum.congr (.of_forall fun y => ?_)
    simp only [Pi.neg_apply, ← Finset.sum_mul, ← Finset.mul_sum]; ring
  rw [← integral_finsetSum _ fun z _ => hint_z z]
  refine integral_congr_ae ?_
  filter_upwards [(u.unit i).2.1 σ] with y hy
  by_cases h0 : (u.wave i).val σ y = 0
  · simp [h0]
  · have hcube := (hy h0).2
    have hsum_links : -(∑ b : Block d ν, ∑ c : Block d ν,
        links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y) / 2 =
        interaction (wrapPot g β γ ((ν : ℝ) * h)) y := by
      have hdisj : ((Finset.univ : Finset (Block d ν)) : Set (Block d ν)).PairwiseDisjoint
          (fun b => occupants h (torLift b) y) := by
        intro b₁ _ b₂ _ hne
        refine Finset.disjoint_left.mpr fun j h1 h2 => hne ?_
        have heq := ((mem_box hh).mp (mem_selected.mp h1)).symm.trans ((mem_box hh).mp (mem_selected.mp h2))
        funext k; have hk := congrFun heq k; simp only [torLift, Nat.cast_inj] at hk
        exact (ZMod.val_injective ν) hk
      have hunion : (Finset.univ : Finset (Block d ν)).biUnion (fun b => occupants h (torLift b) y) = Finset.univ := by
        ext j; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        refine ⟨torProj ν (idx h (y j)), mem_selected.mpr ((mem_box hh).mpr ?_)⟩
        funext a
        have ha := hcube j a (mem_univ _)
        have h0 : 0 ≤ ⌊y j a / h⌋ := Int.floor_nonneg.mpr (div_nonneg ha.1.le hh.le)
        have hlt : ⌊y j a / h⌋ < (ν : ℤ) :=
          Int.floor_lt.mpr (by rw [Int.cast_natCast, div_lt_iff₀ hh]; exact ha.2)
        have hmod : (torProj ν (idx h (y j)) a).val = ⌊y j a / h⌋.toNat := by
          simp only [torProj, idx]
          rw [← Int.toNat_of_nonneg h0, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          exact (Int.toNat_natCast _).symm
        simp only [torLift, idx, hmod]
        exact (Int.toNat_of_nonneg h0).symm
      have hord : ∑ b : Block d ν, ∑ c : Block d ν, links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift c) y =
          ∑ j₁ : Fin n, ∑ j₂ : Fin n, pairValue (wrapPot g β γ ((ν : ℝ) * h)) y j₁ j₂ := by
        unfold links
        rw [← hunion, Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        rw [← Finset.sum_biUnion hdisj]
      rw [hord]
      -- Directly expand ordered sum over Fin n × Fin n!
      let F : Fin n → Fin n → ℝ := fun j₁ j₂ => if j₁ < j₂ then wrapPot g β γ ((ν : ℝ) * h) (y j₁ - y j₂) else 0
      have hp (j₁ j₂ : Fin n) : pairValue (wrapPot g β γ ((ν : ℝ) * h)) y j₁ j₂ = -(F j₁ j₂ + F j₂ j₁) := by
        rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
        · simp [pairValue, F, hlt, hlt.ne, hlt.not_gt]
        · simp [pairValue, F]
        · have hev := wrapPot_even g β γ ((ν : ℝ) * h) (y j₁ - y j₂)
          rw [neg_sub] at hev
          simp [pairValue, F, hgt, hgt.ne', hgt.not_gt, hev]
      have hFsum : ∑ j₁ : Fin n, ∑ j₂ : Fin n, F j₁ j₂ = interaction (wrapPot g β γ ((ν : ℝ) * h)) y := rfl
      have hFswap : ∑ j₁ : Fin n, ∑ j₂ : Fin n, F j₂ j₁ = interaction (wrapPot g β γ ((ν : ℝ) * h)) y := by
        rw [Finset.sum_comm]; rfl
      simp_rw [hp, Finset.sum_neg_distrib, Finset.sum_add_distrib, hFsum, hFswap]
      ring
    rw [← Finset.sum_mul, ← Finset.sum_mul, hQsum y, one_mul, hsum_links]

/-- Symmetry of `measPair` in `(b, c)`. -/
lemma measPair_symm [NeZero ν] {g : Gas d} {β γ h : ℝ} {Z : Type*} [Fintype Z]
    (u : Canonical g (cube d ((ν : ℝ) * h)) n) (Q : Z → Position d n → ℝ) (z : Z) (b c : Block d ν) :
    measPair (β := β) (γ := γ) u Q z b c = measPair (β := β) (γ := γ) u Q z c b := by
  unfold measPair measMean Slice.meanPotential
  congr 2
  refine Finset.sum_congr rfl fun i _ => congrArg (u.p i * ·) (Finset.sum_congr rfl fun σ _ =>
    integral_congr_ae (.of_forall fun y => ?_))
  dsimp only; congr 2; unfold links
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  unfold pairValue
  by_cases hne : j₁ = j₂
  · subst hne; simp
  · have hev := wrapPot_even g β γ ((ν : ℝ) * h) (y j₁ - y j₂)
    rw [neg_sub] at hev
    simp [hne, Ne.symm hne, hev]

/-- Intra-block wrapped Kac bound: `measPhi z b - torHighKac 0 * E[N_b^2] ≤ measPair z b b`. -/
lemma intra_block_wrapJ_le [NeZero ν] {g : Gas d} {β γ h D : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hh : 0 < h) (hν : 2 * (⌈1 / (γ * h)⌉₊ + 4) < ν)
    {Z : Type*} [Fintype Z] (u : Canonical g (cube d ((ν : ℝ) * h)) n)
    (Q : Z → Position d n → ℝ) (hQ : ∀ z, Outcome (Q z) D)
    {z : Z} (hz : 0 < measProb u Q z) (b : Block d ν) :
    measPhi u Q z b - torHighKac g β γ h (0 : Block d ν) * measMean u Q z (fun y => (number h (torLift b) y) ^ 2) ≤
      measPair (β := β) (γ := γ) u Q z b b := by
  have hv := wrapPot_short g hβ.le hγ (mul_pos ((Nat.cast_pos (α := ℝ)).mpr (NeZero.pos ν)) hh)
  have hhi_nn : 0 ≤ torHighKac g β γ h (0 : Block d ν) :=
    Finset.sum_nonneg fun m _ => (factors g hβ hγ hh _).1.trans (factors g hβ hγ hh _).2
  have hpt (y : Position d n) :
      links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift b) y ≤
      links g.φ h (torLift b) (torLift b) y + torHighKac g β γ h (0 : Block d ν) * (number h (torLift b) y) ^ 2 := by
    have hsplit : links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift b) y =
        links g.φ h (torLift b) (torLift b) y +
        ∑ i ∈ occupants h (torLift b) y, ∑ j ∈ occupants h (torLift b) y,
          if i ≠ j then β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (y i - y j) else 0 := by
      unfold links pairValue wrapPot
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsplit]
    refine add_le_add le_rfl ?_
    calc ∑ i ∈ occupants h (torLift b) y, ∑ j ∈ occupants h (torLift b) y,
            (if i ≠ j then β * γ ^ d * wrapJ g γ ((ν : ℝ) * h) (y i - y j) else 0)
        ≤ ∑ _i ∈ occupants h (torLift b) y, ∑ _j ∈ occupants h (torLift b) y, torHighKac g β γ h (0 : Block d ν) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
          split_ifs
          · simpa only [sub_self] using
              (wrapJ_block_sandwich g hβ hγ hh hν (mem_selected.mp hi) (mem_selected.mp hj)).2
          · exact hhi_nn
      _ = torHighKac g β γ h (0 : Block d ν) * (number h (torLift b) y) ^ 2 := by simp [number]; ring
  -- Integrate hpt under measMean u Q z (using links_int)
  unfold measPhi measPair
  suffices h : measMean u Q z (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift b)) ≤
      measMean u Q z (links g.φ h (torLift b) (torLift b)) +
      torHighKac g β γ h (0 : Block d ν) * measMean u Q z (fun y => (number h (torLift b) y) ^ 2) by linarith
  rw [← measMean_const_mul]
  unfold measMean Slice.meanPotential
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (inv_nonneg.mpr hz.le)
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (u.nonneg i)
  have hi_w : Integrable (fun y => (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift b) y) *
      ‖(u.wave i).val σ y‖ ^ 2) := by
    have hli := links_int hv (fun σ' => by
      filter_upwards [(u.unit i).2.1 σ'] with y hy hne; exact (hy hne).1) h (torLift b) (torLift b) σ
    have hmul : (fun y => (Q z y * links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift b) y) *
        ‖(u.wave i).val σ y‖ ^ 2) =
        fun y => Q z y * (links (wrapPot g β γ ((ν : ℝ) * h)) h (torLift b) (torLift b) y *
          ‖(u.wave i).val σ y‖ ^ 2) := by funext y; ring
    rw [hmul]
    exact hli.bdd_mul (hQ z).smooth.continuous.aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg ((hQ z).nonneg y)]; exact (hQ z).le_one y)
  have hi_p : Integrable (fun y => (Q z y * links g.φ h (torLift b) (torLift b) y) *
      ‖(u.wave i).val σ y‖ ^ 2) := by
    have hli := links_int g.short (fun σ' => by
      filter_upwards [(u.unit i).2.1 σ'] with y hy hne; exact (hy hne).1) h (torLift b) (torLift b) σ
    have hmul : (fun y => (Q z y * links g.φ h (torLift b) (torLift b) y) * ‖(u.wave i).val σ y‖ ^ 2) =
        fun y => Q z y * (links g.φ h (torLift b) (torLift b) y * ‖(u.wave i).val σ y‖ ^ 2) := by funext y; ring
    rw [hmul]
    exact hli.bdd_mul (hQ z).smooth.continuous.aestronglyMeasurable
      (.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg ((hQ z).nonneg y)]; exact (hQ z).le_one y)
  have hi_n : Integrable (fun y => (Q z y * (torHighKac g β γ h (0 : Block d ν) * (number h (torLift b) y) ^ 2)) *
      ‖(u.wave i).val σ y‖ ^ 2) := by
    have hbm2 : BM (fun y : Position d n => (number h (torLift b) y) ^ 2) := by
      simpa only [sq] using (number_bm (n := n) h (torLift b)).mul (number_bm h (torLift b))
    exact Tensor.integrable_bm (u.wave i) ((outcome_bm (hQ z)).mul ((BM.const _).mul hbm2)) σ
  rw [← integral_add hi_p hi_n]
  refine integral_mono hi_w (hi_p.add hi_n) fun y => ?_
  have h1 := mul_le_mul_of_nonneg_left (hpt y) ((hQ z).nonneg y)
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖(u.wave i).val σ y‖)
  linarith

end QuantumVDW.TwoPhase
