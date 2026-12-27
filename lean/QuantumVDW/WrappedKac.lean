module

public import QuantumVDW.SectorEntropy
public import QuantumVDW.CanonicalNear
public import QuantumVDW.Concentration
public import QuantumVDW.AveragedGlue
public import QuantumVDW.Results

/-!
# Wrapped Kac potential on a Dirichlet cube and near-optimal canonical states
## version 0.10 — 20261226. Periodic wrapping of the Kac attraction inside a Dirichlet cube preserves the thermodynamic pressure limit and yields a fixed-particle near-optimal canonical state at every differentiability point.
-/

@[expose] public section
open MeasureTheory Set Filter Topology
noncomputable section

namespace QuantumVDW.TwoPhase
open Glue Corridor Kac GridCut Packing

variable {d : ℕ}

/-- Torus-wrapped Kac kernel on a cube of side `L`, summing shifts in `{-1, 0, 1}^d`. -/
def wrapJ (g : Gas d) (γ L : ℝ) (u : Pt d) : ℝ :=
  ∑ k ∈ radiusSet d 1, g.J (γ • (u + fun a => (k a : ℝ) * L))

/-- Pair potential with short-range `g.φ` and torus-wrapped Kac attraction. -/
def wrapPot (g : Gas d) (β γ L : ℝ) (u : Pt d) : ℝ :=
  g.φ u - β * γ ^ d * wrapJ g γ L u

lemma wrapJ_nonneg (g : Gas d) (γ L : ℝ) (u : Pt d) : 0 ≤ wrapJ g γ L u :=
  Finset.sum_nonneg fun _ _ => g.long.nonneg _

lemma wrapJ_even (g : Gas d) (γ L : ℝ) (u : Pt d) : wrapJ g γ L (-u) = wrapJ g γ L u := by
  unfold wrapJ
  refine Finset.sum_equiv (Equiv.neg (Site d)) (fun k => ?_) (fun k _ => ?_)
  · simp only [mem_radius, Equiv.neg_apply, Pi.neg_apply, abs_neg]
  · simp only [Equiv.neg_apply]
    rw [← g.long.even]
    congr 1
    funext a
    simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_neg]
    ring

lemma wrapPot_even (g : Gas d) (β γ L : ℝ) (u : Pt d) :
    wrapPot g β γ L (-u) = wrapPot g β γ L u := by
  rw [wrapPot, wrapPot, g.short.even, wrapJ_even]

lemma wrapPot_le_potential (g : Gas d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (L : ℝ) (u : Pt d) :
    wrapPot g β γ L u ≤ g.potential β γ u := by
  unfold wrapPot Gas.potential
  have h0 : (0 : Site d) ∈ radiusSet d 1 := mem_radius.mpr fun _ => by simp
  have hle : g.J (γ • u) ≤ wrapJ g γ L u := by
    have h1 := Finset.single_le_sum (f := fun k => g.J (γ • (u + fun a => (k a : ℝ) * L)))
      (fun _ _ => g.long.nonneg _) h0
    have h0eq : γ • (u + fun a => (((0 : Site d) a : ℤ) : ℝ) * L) = γ • u := by
      ext a; simp
    rwa [h0eq] at h1
  have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ β * γ ^ d by positivity)
  linarith

lemma wrapJ_measurable (g : Gas d) (γ L : ℝ) : Measurable (wrapJ g γ L) := by
  unfold wrapJ
  refine Finset.measurable_sum _ fun k _ => g.long.measurable.comp ?_
  exact (measurable_id.add measurable_const).const_smul γ

lemma wrapPot_short (g : Gas d) {β γ L : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hL : 0 < L) :
    IsShortForce (wrapPot g β γ L) (max g.r (Real.sqrt d * (L + 1 / γ + 1))) := by
  obtain ⟨Bφ₀, hBφ₀⟩ := g.short.bounded
  obtain ⟨BJ₀, hBJ₀⟩ := g.long.bounded
  let Bφ := max Bφ₀ 0
  let BJ := max BJ₀ 0
  have hBφ0 : 0 ≤ Bφ := le_max_right _ _
  have hBJ0 : 0 ≤ BJ := le_max_right _ _
  have hBφ : ∀ x, 1 ≤ eucl x → |g.φ x| ≤ Bφ := fun x hx => (hBφ₀ x hx).trans (le_max_left _ _)
  have hBJ : ∀ x, g.J x ≤ BJ := fun x => (hBJ₀ x).trans (le_max_left _ _)
  have h1r : 1 ≤ max g.r (Real.sqrt d * (L + 1 / γ + 1)) :=
    g.short.one_le.trans (le_max_left _ _)
  have hmeas : Measurable (wrapPot g β γ L) := by
    unfold wrapPot
    exact g.short.measurable.sub (measurable_const.mul (wrapJ_measurable g γ L))
  refine ⟨h1r, wrapPot_even g β γ L, hmeas, ?_, ?_⟩
  · refine ⟨Bφ + β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ, fun x hx => ?_⟩
    unfold wrapPot
    have hJ : |wrapJ g γ L x| ≤ ((radiusSet d 1).card : ℝ) * BJ := by
      rw [abs_of_nonneg (wrapJ_nonneg g γ L x)]
      calc wrapJ g γ L x
          ≤ ∑ _k ∈ radiusSet d 1, BJ := Finset.sum_le_sum fun k _ => hBJ _
        _ = ((radiusSet d 1).card : ℝ) * BJ := by simp
    calc |g.φ x - β * γ ^ d * wrapJ g γ L x|
        ≤ |g.φ x| + |β * γ ^ d * wrapJ g γ L x| := abs_sub _ _
      _ = |g.φ x| + β * γ ^ d * |wrapJ g γ L x| := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ β * γ ^ d)]
      _ ≤ Bφ + β * γ ^ d * (((radiusSet d 1).card : ℝ) * BJ) :=
          add_le_add (hBφ x hx) (mul_le_mul_of_nonneg_left hJ (by positivity))
      _ = _ := by ring
  · intro x hx
    have hxr : g.r ≤ eucl x := (le_max_left _ _).trans hx
    have hxL : Real.sqrt d * (L + 1 / γ + 1) ≤ eucl x := (le_max_right _ _).trans hx
    have hJ0 : wrapJ g γ L x = 0 := by
      refine Finset.sum_eq_zero fun k hk => g.long.support _ fun hmem => ?_
      have hcoord : ∀ a : Fin d, |x a| ≤ L + 1 / γ := by
        intro a
        have ha := hmem a (mem_univ _)
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mem_Icc] at ha
        have habs : |γ * (x a + (k a : ℝ) * L)| ≤ 1 := abs_le.mpr ha
        rw [abs_mul, abs_of_pos hγ] at habs
        have h1 : |x a + (k a : ℝ) * L| ≤ 1 / γ := (le_div_iff₀' hγ).mpr (by linarith)
        have hk1 : |(k a : ℝ) * L| ≤ L := by
          rw [abs_mul, abs_of_pos hL]
          have hka : |(k a : ℝ)| ≤ 1 := by exact_mod_cast mem_radius.mp hk a
          nlinarith
        have htri := abs_sub_le (x a + (k a : ℝ) * L) ((k a : ℝ) * L) 0
        have heq : x a + (k a : ℝ) * L - (k a : ℝ) * L = x a := by ring
        rw [heq, sub_zero] at htri
        have htri2 := abs_add_le (x a + (k a : ℝ) * L) (-((k a : ℝ) * L))
        rw [add_neg_cancel_right, abs_neg] at htri2
        linarith
      have hsq : ∑ a : Fin d, x a ^ 2 ≤ (d : ℝ) * (L + 1 / γ) ^ 2 := by
        calc ∑ a : Fin d, x a ^ 2
            ≤ ∑ _a : Fin d, (L + 1 / γ) ^ 2 := Finset.sum_le_sum fun a _ => by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hcoord a) 2
          _ = (d : ℝ) * (L + 1 / γ) ^ 2 := by simp
      have heucl_le : eucl x ≤ Real.sqrt d * (L + 1 / γ) := by
        unfold eucl
        calc Real.sqrt (∑ a : Fin d, x a ^ 2)
            ≤ Real.sqrt ((d : ℝ) * (L + 1 / γ) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt d * (L + 1 / γ) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
      have hd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by have := g.dim; positivity)
      nlinarith
    rw [wrapPot, g.short.range x hxr, hJ0, mul_zero, sub_zero]

/-- Total wrapped payoff supremum and wrapped pressure in `cube d L`. -/
def wrapTot (g : Gas d) (β γ x L : ℝ) : ℝ :=
  sSup (payoffs g (wrapPot g β γ L) x L)

def wrapPressure (g : Gas d) (β γ x L : ℝ) : ℝ :=
  wrapTot g β γ x L / L ^ d

/-- Counting separated points in a shifted slab of side `≤ L` and thickness `≤ R`. -/
lemma card_slab_le {n : ℕ} {x : Position d n} (hx : separated x)
    {L R : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (a : Fin d) (lo : ℝ)
    (s : Finset (Fin n)) (hs : ∀ i ∈ s, (∀ j, x i j ∈ Icc 0 L) ∧ x i a ∈ Icc lo (lo + R)) :
    (s.card : ℝ) ≤ (3 * d + 9 : ℝ) ^ d * R * L ^ (d - 1) := by
  let kL : ℕ := ⌈L⌉₊
  let kR : ℕ := ⌈R⌉₊
  have hkL : 1 ≤ kL := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  have hkR : 1 ≤ kR := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  let cellOf : Fin n → (Fin d → ℕ) := fun i j =>
    if j = a then ⌊x i a - lo⌋₊ else ⌊x i j⌋₊
  let B : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun j : Fin d => if j = a then Finset.range (kR + 1) else Finset.range (kL + 1)
  have hmem : ∀ i ∈ s, cellOf i ∈ B := by
    intro i hi
    simp only [B, Fintype.mem_piFinset, Finset.mem_range]
    intro j
    by_cases hja : j = a
    · subst hja
      simp only [cellOf, ite_true, Finset.mem_range]
      have h1 : x i j - lo ≤ R := by linarith [(hs i hi).2.2]
      have h2 : x i j - lo ≤ (kR : ℝ) := h1.trans (Nat.le_ceil R)
      have h3 : ⌊x i j - lo⌋₊ ≤ kR := Nat.floor_le_of_le h2
      omega
    · simp only [cellOf, hja, ite_false, Finset.mem_range]
      have h2 : x i j ≤ (kL : ℝ) := (hs i hi).1 j |>.2 |>.trans (Nat.le_ceil L)
      have h3 : ⌊x i j⌋₊ ≤ kL := Nat.floor_le_of_le h2
      omega
  have hfiber (c : Fin d → ℕ) :
      ((s.filter fun i => cellOf i = c).card : ℝ) ≤ cellCount d 1 := by
    refine card_le_cellCount hx _ (fun j => if j = a then lo + c j else c j) zero_le_one ?_
    intro i hi j
    obtain ⟨his, hc⟩ := Finset.mem_filter.mp hi
    have hcj := congrFun hc j
    by_cases hja : j = a
    · subst hja
      simp only [cellOf, ite_true] at hcj ⊢
      have hnn : 0 ≤ x i j - lo := sub_nonneg.mpr (hs i his).2.1
      rw [← hcj]
      exact ⟨by linarith [Nat.floor_le hnn], by linarith [Nat.lt_floor_add_one (x i j - lo)]⟩
    · simp only [cellOf, hja, ite_false] at hcj ⊢
      have hnn : 0 ≤ x i j := (hs i his).1 j |>.1
      rw [← hcj]
      exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one (x i j)).le⟩
  have hcard_s : (s.card : ℝ) ≤ (B.card : ℝ) * cellCount d 1 := by
    have hpart : s.card = ∑ c ∈ B, (s.filter fun i => cellOf i = c).card := by
      rw [← Finset.card_biUnion (fun c₁ _ c₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
        hne (h1.symm.trans h2))]
      congr 1
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      exact ⟨fun hi => ⟨cellOf i, hmem i hi, hi, rfl⟩, fun ⟨_, _, hi, _⟩ => hi⟩
    rw [hpart, Nat.cast_sum]
    calc ∑ c ∈ B, ((s.filter fun i => cellOf i = c).card : ℝ)
        ≤ ∑ _c ∈ B, cellCount d 1 := Finset.sum_le_sum fun c _ => hfiber c
      _ = (B.card : ℝ) * cellCount d 1 := by simp
  have hB : (B.card : ℝ) ≤ (3 * R) * (3 * L) ^ (d - 1) := by
    have hB_eq : B.card = (kR + 1) * (kL + 1) ^ (d - 1) := by
      rw [show B.card = ∏ j : Fin d, (if j = a then Finset.range (kR + 1) else Finset.range (kL + 1)).card by
        simp [B, Fintype.card_piFinset]]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [ite_true, Finset.card_range]
      congr 1
      have hprod : ∏ j ∈ Finset.univ.erase a,
          (if j = a then Finset.range (kR + 1) else Finset.range (kL + 1)).card =
          ∏ _j ∈ Finset.univ.erase a, (kL + 1) :=
        Finset.prod_congr rfl fun j hj => by
          rw [if_neg (Finset.mem_erase.mp hj).1, Finset.card_range]
      rw [hprod, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
    rw [hB_eq, Nat.cast_mul, Nat.cast_pow]
    have h1 : ((kR + 1 : ℕ) : ℝ) ≤ 3 * R := by
      push_cast
      have hlt : (kR : ℝ) < R + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    have h2 : ((kL + 1 : ℕ) : ℝ) ≤ 3 * L := by
      push_cast
      have hlt : (kL : ℝ) < L + 1 := Nat.ceil_lt_add_one (by linarith)
      linarith
    exact mul_le_mul h1 (pow_le_pow_left₀ (Nat.cast_nonneg _) h2 _) (by positivity) (by positivity)
  have hcc : cellCount d 1 = ((d : ℝ) + 3) ^ d := by unfold cellCount; congr 1; ring
  have hd1 : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst hd0
    exact Fin.elim0 a
  calc (s.card : ℝ) ≤ (B.card : ℝ) * cellCount d 1 := hcard_s
    _ ≤ ((3 * R) * (3 * L) ^ (d - 1)) * ((d : ℝ) + 3) ^ d := by
        rw [← hcc]
        exact mul_le_mul_of_nonneg_right hB (cellCount_nonneg zero_le_one)
    _ = (3 * ((d : ℝ) + 3)) ^ d * R * L ^ (d - 1) := by
        rw [mul_pow, mul_pow, show (3 : ℝ) ^ d = 3 * 3 ^ (d - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hd1]]
        ring
    _ ≤ (3 * d + 9 : ℝ) ^ d * R * L ^ (d - 1) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by linarith) d) (by positivity)) (by positivity)

/-- Pointwise bound on the wrap-around Kac energy difference in `cube d L`. -/
lemma wrap_interaction_diff (g : Gas d) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    ∃ C > 0, ∀ L : ℝ, 2 / γ + 1 ≤ L → ∀ n : ℕ, ∀ x : Position d n,
      separated x → (∀ i, x i ∈ cube d L) →
      interaction (g.potential β γ) x - interaction (wrapPot g β γ L) x ≤ C * L ^ (d - 1) := by
  obtain ⟨BJ₀, hBJ₀⟩ := g.long.bounded
  let BJ := max BJ₀ 0
  have hBJ0 : 0 ≤ BJ := le_max_right _ _
  have hBJ : ∀ y, g.J y ≤ BJ := fun y => (hBJ₀ y).trans (le_max_left _ _)
  let R : ℝ := 1 / γ + 1
  have hR1 : 1 ≤ R := by unfold R; linarith [one_div_pos.mpr hγ]
  have hd_pos : 1 ≤ d := by have := g.dim; omega
  let Nloc : ℝ := cellCount d (2 / γ + 2)
  have hNloc0 : 0 ≤ Nloc := cellCount_nonneg (by positivity)
  let Nbd : ℝ := 2 * (d : ℝ) * ((3 * d + 9 : ℝ) ^ d * R)
  refine ⟨β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ * Nloc * Nbd + 1, by positivity, ?_⟩
  intro L hL n x hx hcube
  have hL1 : 1 ≤ L := by
    have : 0 < 2 / γ := by positivity
    linarith
  let shell : Finset (Fin n) := Finset.univ.filter fun i =>
    ∃ a : Fin d, x i a ≤ R ∨ L - R ≤ x i a
  have hshell_card : (shell.card : ℝ) ≤ Nbd * L ^ (d - 1) := by
    have hsub : shell ⊆ Finset.univ.biUnion fun a : Fin d =>
        (Finset.univ.filter fun i => x i a ≤ R) ∪
        (Finset.univ.filter fun i => L - R ≤ x i a) := by
      intro i hi
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
      refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, ?_⟩
      rcases ha with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
    have h1 : (shell.card : ℝ) ≤ ∑ a : Fin d,
        (((Finset.univ.filter fun i => x i a ≤ R).card : ℝ) +
         ((Finset.univ.filter fun i => L - R ≤ x i a).card : ℝ)) := by
      calc (shell.card : ℝ)
          ≤ ((Finset.univ.biUnion fun a : Fin d =>
              (Finset.univ.filter fun i => x i a ≤ R) ∪
              (Finset.univ.filter fun i => L - R ≤ x i a)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
        _ ≤ ∑ a : Fin d, (((Finset.univ.filter fun i => x i a ≤ R) ∪
              (Finset.univ.filter fun i => L - R ≤ x i a)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum fun a _ => by exact_mod_cast Finset.card_union_le _ _
    refine h1.trans ?_
    have hslab : ∀ a : Fin d,
        (((Finset.univ.filter fun i => x i a ≤ R).card : ℝ) +
         ((Finset.univ.filter fun i => L - R ≤ x i a).card : ℝ)) ≤
        2 * ((3 * d + 9 : ℝ) ^ d * R * L ^ (d - 1)) := by
      intro a
      have ha1 := card_slab_le hx hL1 hR1 a 0 (Finset.univ.filter fun i => x i a ≤ R) fun i hi => by
        refine ⟨fun j => ⟨(hcube i j (mem_univ _)).1.le, (hcube i j (mem_univ _)).2.le⟩, ?_⟩
        exact ⟨(hcube i a (mem_univ _)).1.le, by linarith [(Finset.mem_filter.mp hi).2]⟩
      have ha2 := card_slab_le hx hL1 hR1 a (L - R) (Finset.univ.filter fun i => L - R ≤ x i a) fun i hi => by
        refine ⟨fun j => ⟨(hcube i j (mem_univ _)).1.le, (hcube i j (mem_univ _)).2.le⟩, ?_⟩
        exact ⟨(Finset.mem_filter.mp hi).2, by linarith [(hcube i a (mem_univ _)).2.le]⟩
      linarith
    calc ∑ a : Fin d, _ ≤ ∑ _a : Fin d, 2 * ((3 * d + 9 : ℝ) ^ d * R * L ^ (d - 1)) :=
          Finset.sum_le_sum fun a _ => hslab a
      _ = Nbd * L ^ (d - 1) := by simp [Nbd]; ring
  -- Bound the interaction difference term-by-term
  have hdiff_eq : interaction (g.potential β γ) x - interaction (wrapPot g β γ L) x =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then
        β * γ ^ d * ∑ k ∈ (radiusSet d 1).erase 0, g.J (γ • (x i - x j + fun a => (k a : ℝ) * L))
      else 0 := by
    unfold interaction
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true, Gas.potential, wrapPot, wrapJ]
      have h0 : (0 : Site d) ∈ radiusSet d 1 := mem_radius.mpr fun _ => by simp
      have h0eq : γ • (x i - x j + fun a => (((0 : Site d) a : ℤ) : ℝ) * L) = γ • (x i - x j) := by
        ext a; simp
      rw [← Finset.add_sum_erase _ _ h0, h0eq]
      ring
    · simp [hij]
  rw [hdiff_eq]
  -- Every nonzero term with k ≠ 0 forces i ∈ shell and x j near x i + L k
  have hterm : ∀ i : Fin n, ∀ k ∈ (radiusSet d 1).erase 0,
      (∑ j : Fin n, if i < j then g.J (γ • (x i - x j + fun a => (k a : ℝ) * L)) else 0) ≤
        if i ∈ shell then BJ * Nloc else 0 := by
    intro i k hk
    have hk_ne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hk_rad : k ∈ radiusSet d 1 := (Finset.mem_erase.mp hk).2
    have hnonzero : ∀ j : Fin n, g.J (γ • (x i - x j + fun a => (k a : ℝ) * L)) ≠ 0 →
        i ∈ shell ∧ ∀ a, x i a + (k a : ℝ) * L - (1 / γ + 1) ≤ x j a ∧
          x j a ≤ x i a + (k a : ℝ) * L + (1 / γ + 1) := by
      intro j hj
      have hmem : (γ • (x i - x j + fun a => (k a : ℝ) * L)) ∈
          Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
        by_contra hnot
        exact hj (g.long.support _ hnot)
      have hcoord : ∀ a : Fin d, |x i a - x j a + (k a : ℝ) * L| ≤ 1 / γ := by
        intro a
        have ha := abs_le.mpr (hmem a (mem_univ _))
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul] at ha
        rw [abs_mul, abs_of_pos hγ] at ha
        exact (le_div_iff₀' hγ).mpr (by linarith)
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, fun a => ?_⟩
      · have hex : ∃ a : Fin d, k a ≠ 0 := by
          by_contra! hall
          exact hk_ne (funext hall)
        obtain ⟨a, ha⟩ := hex
        have hka : |k a| ≤ 1 := mem_radius.mp hk_rad a
        have hca := abs_le.mp (hcoord a)
        have hxj := hcube j a (mem_univ _)
        refine ⟨a, ?_⟩
        have hcases : k a = 1 ∨ k a = -1 := by
          have := abs_le.mp hka; omega
        rcases hcases with h1 | h1
        · left; rw [h1, Int.cast_one, one_mul] at hca; unfold R; linarith [hxj.2]
        · right; rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul] at hca; unfold R; linarith [hxj.1]
      · have hca := abs_le.mp (hcoord a)
        constructor <;> linarith
    by_cases hi : i ∈ shell
    · rw [if_pos hi]
      let S_j := Finset.univ.filter fun j : Fin n =>
        ∀ a, x i a + (k a : ℝ) * L - (1 / γ + 1) ≤ x j a ∧
          x j a ≤ x i a + (k a : ℝ) * L + (1 / γ + 1)
      have hSj : (S_j.card : ℝ) ≤ Nloc := by
        refine card_le_cellCount hx S_j (fun a => x i a + (k a : ℝ) * L - (1 / γ + 1))
          (by positivity) fun j hj a => ?_
        have h1 := (Finset.mem_filter.mp hj).2 a
        have h2g : 2 / γ = 2 * (1 / γ) := by ring
        exact ⟨h1.1, by linarith [h1.2]⟩
      calc ∑ j : Fin n, (if i < j then g.J (γ • (x i - x j + fun a => (k a : ℝ) * L)) else 0)
          ≤ ∑ j ∈ S_j, BJ := by
            rw [← Finset.sum_subset (Finset.subset_univ S_j) (fun j _ hj => ?_)]
            · refine Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · exact hBJ _
              · exact hBJ0
            · by_cases hij : i < j
              · rw [if_pos hij]
                by_contra hne
                exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hnonzero j hne).2⟩)
              · rw [if_neg hij]
        _ = (S_j.card : ℝ) * BJ := by simp
        _ ≤ BJ * Nloc := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hSj hBJ0
    · rw [if_neg hi]
      refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_)
      by_cases hij : i < j
      · rw [if_pos hij]
        by_contra hne
        exact hi (hnonzero j hne).1
      · rw [if_neg hij]
  have hswap : ∀ i : Fin n,
      (∑ j : Fin n, if i < j then
        β * γ ^ d * ∑ k ∈ (radiusSet d 1).erase 0, g.J (γ • (x i - x j + fun a => (k a : ℝ) * L))
      else 0) =
      β * γ ^ d * ∑ k ∈ (radiusSet d 1).erase 0,
        ∑ j : Fin n, if i < j then g.J (γ • (x i - x j + fun a => (k a : ℝ) * L)) else 0 := by
    intro i
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ite_true, Finset.mul_sum]
    · simp only [hij, ite_false, Finset.sum_const_zero, mul_zero]
  simp_rw [hswap]
  calc ∑ i : Fin n, β * γ ^ d * ∑ k ∈ (radiusSet d 1).erase 0,
          ∑ j : Fin n, (if i < j then g.J (γ • (x i - x j + fun a => (k a : ℝ) * L)) else 0)
      ≤ ∑ i : Fin n, β * γ ^ d * ∑ _k ∈ (radiusSet d 1).erase 0, (if i ∈ shell then BJ * Nloc else 0) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k hk => hterm i k hk) (by positivity)
    _ ≤ ∑ i : Fin n, if i ∈ shell then
          β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ * Nloc else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ shell
        · simp only [hi, ite_true, Finset.sum_const, nsmul_eq_mul]
          have hcard : (((radiusSet d 1).erase 0).card : ℝ) ≤ ((radiusSet d 1).card : ℝ) := by
            exact_mod_cast Finset.card_erase_le
          have hnn : 0 ≤ BJ * Nloc := mul_nonneg hBJ0 (cellCount_nonneg (by positivity))
          calc β * γ ^ d * ((((radiusSet d 1).erase 0).card : ℝ) * (BJ * Nloc))
              ≤ β * γ ^ d * (((radiusSet d 1).card : ℝ) * (BJ * Nloc)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hnn) (by positivity)
            _ = β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ * Nloc := by ring
        · simp [hi]
    _ = (shell.card : ℝ) * (β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ * Nloc) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nbd * L ^ (d - 1)) * (β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ * Nloc) :=
        mul_le_mul_of_nonneg_right hshell_card (by
          have : 0 ≤ Nloc := cellCount_nonneg (by positivity)
          positivity)
    _ ≤ (β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ * Nloc * Nbd + 1) * L ^ (d - 1) := by
        have hLp : 0 ≤ L ^ (d - 1) := by positivity
        linarith

lemma wrap_bddAbove (g : Gas d) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (reg : BoxRegular g (g.potential β γ)) (x L : ℝ) (hL : 0 < L) :
    BddAbove (payoffs g (wrapPot g β γ L) x L) := by
  obtain ⟨BJ₀, hBJ₀⟩ := g.long.bounded
  let BJ := max BJ₀ 0
  have hBJ0 : 0 ≤ BJ := le_max_right _ _
  have hBJ : ∀ y, g.J y ≤ BJ := fun y => (hBJ₀ y).trans (le_max_left _ _)
  let extra : ℝ := β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ * (packingCount d L : ℝ) ^ 2
  obtain ⟨M, hM⟩ := reg.1 x L hL
  refine ⟨M + extra, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hle : w.payoff (wrapPot g β γ L) x ≤ w.payoff (g.potential β γ) x + extra := by
    have hdiff : w.payoff (wrapPot g β γ L) x - w.payoff (g.potential β γ) x =
        ∑ k, ∑ ψ ∈ w.family k, w.weight k ψ *
          (g.energy (g.potential β γ) ψ - g.energy (wrapPot g β γ L) ψ) := by
      simp only [Mixture.payoff, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ψ _ => by ring
    have hterm : ∀ k, ∀ ψ ∈ w.family k,
        g.energy (g.potential β γ) ψ - g.energy (wrapPot g β γ L) ψ ≤ extra := by
      intro k ψ hψ
      have hunit := w.vectors k ψ hψ
      have hk_le : (k.val : ℝ) ≤ (packingCount d L : ℝ) := by
        exact_mod_cast Packing.particles_le_packingCount hunit
      obtain ⟨_, hv1⟩ := g.finite_potential β hγ
      have hv2 := wrapPot_short g hβ.le hγ hL
      have hi1 := Tensor.integrable_of_bounded hv1.measurable hv1.bounded hunit
      have hi2 := Tensor.integrable_of_bounded hv2.measurable hv2.bounded hunit
      unfold Gas.energy Wave.pair
      rw [show g.K * ψ.kinetic + (∑ σ, ∫ y, interaction (g.potential β γ) y * ‖ψ.val σ y‖ ^ 2) -
          (g.K * ψ.kinetic + (∑ σ, ∫ y, interaction (wrapPot g β γ L) y * ‖ψ.val σ y‖ ^ 2)) =
          ∑ σ, ∫ y, (interaction (g.potential β γ) y - interaction (wrapPot g β γ L) y) *
            ‖ψ.val σ y‖ ^ 2 by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [← integral_sub (hi1 σ) (hi2 σ)]
        exact integral_congr_ae (.of_forall fun y => by ring)]
      calc ∑ σ, ∫ y, (interaction (g.potential β γ) y - interaction (wrapPot g β γ L) y) *
              ‖ψ.val σ y‖ ^ 2
          ≤ ∑ σ, ∫ y, extra * ‖ψ.val σ y‖ ^ 2 := by
            refine Finset.sum_le_sum fun σ _ =>
              integral_mono_ae (((hi1 σ).sub (hi2 σ)).congr (.of_forall fun y => by
                  change interaction (g.potential β γ) y * ‖ψ.val σ y‖ ^ 2 -
                    interaction (wrapPot g β γ L) y * ‖ψ.val σ y‖ ^ 2 = _; ring))
                ((Packing.integrable_norm_sq ψ σ).const_mul extra) ?_
            filter_upwards [hunit.2.1 σ] with y hy
            by_cases h0 : ψ.val σ y = 0
            · simp [h0]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            unfold interaction
            rw [← Finset.sum_sub_distrib]
            calc ∑ i : Fin k.val, (∑ j : Fin k.val, (if i < j then g.potential β γ (y i - y j) else 0) -
                    ∑ j : Fin k.val, (if i < j then wrapPot g β γ L (y i - y j) else 0))
                ≤ ∑ _i : Fin k.val, ∑ _j : Fin k.val,
                    β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_le_sum fun j _ => ?_
                  by_cases hij : i < j
                  · simp only [hij, ite_true, Gas.potential, wrapPot]
                    have hJ : wrapJ g γ L (y i - y j) ≤ ((radiusSet d 1).card : ℝ) * BJ := by
                      calc wrapJ g γ L (y i - y j)
                          ≤ ∑ _m ∈ radiusSet d 1, BJ := Finset.sum_le_sum fun m _ => hBJ _
                        _ = ((radiusSet d 1).card : ℝ) * BJ := by simp
                    have hJ0 : 0 ≤ g.J (γ • (y i - y j)) := g.long.nonneg _
                    have hmul := mul_le_mul_of_nonneg_left hJ (show 0 ≤ β * γ ^ d by positivity)
                    have hmul0 : 0 ≤ β * γ ^ d * g.J (γ • (y i - y j)) := by positivity
                    linarith
                  · simp only [hij, ite_false, sub_self]
                    positivity
              _ = β * γ ^ d * ((radiusSet d 1).card : ℝ) * BJ * (k.val : ℝ) ^ 2 := by
                  simp [sq]; ring
              _ ≤ extra := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2) (by positivity)
        _ = extra := by
            simp only [integral_const_mul, ← Finset.mul_sum]
            rw [show (∑ σ, ∫ y, ‖ψ.val σ y‖ ^ 2) = 1 from hunit.1, mul_one]
    have hsum : ∑ k, ∑ ψ ∈ w.family k, w.weight k ψ *
        (g.energy (g.potential β γ) ψ - g.energy (wrapPot g β γ L) ψ) ≤ extra := by
      calc _ ≤ ∑ k, ∑ ψ ∈ w.family k, w.weight k ψ * extra :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ψ hψ =>
              mul_le_mul_of_nonneg_left (hterm k ψ hψ) (w.nonneg k ψ hψ)
        _ = extra := by simp only [← Finset.sum_mul, w.trace, one_mul]
    linarith
  exact hle.trans (add_le_add_left (hM ⟨w, rfl⟩) extra)

/-- The wrapped-Kac Dirichlet pressure converges to the thermodynamic pressure `g.p β γ x`. -/
theorem wrapPressure_tendsto (g : Gas d) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (reg : BoxRegular g (g.potential β γ)) (x : ℝ) :
    Tendsto (fun L => wrapPressure g β γ x L) atTop (𝓝 (g.p β γ x)) := by
  obtain ⟨C, hC, hdiff⟩ := wrap_interaction_diff g hβ.le hγ
  have hlow : ∀ᶠ L : ℝ in atTop, g.boxPressure (g.potential β γ) x L ≤ wrapPressure g β γ x L := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    refine div_le_div_of_nonneg_right (csSup_le ⟨0, zero_mem_payoffs _ _ _ _⟩ ?_) (by positivity)
    rintro _ ⟨w, rfl⟩
    have hle : w.payoff (g.potential β γ) x ≤ w.payoff (wrapPot g β γ L) x := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ψ hψ => ?_
      refine add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (w.nonneg k ψ hψ)) _
      have hunit := w.vectors k ψ hψ
      obtain ⟨_, hv1⟩ := g.finite_potential β hγ
      have hv2 := wrapPot_short g hβ.le hγ hL
      have hi1 := Tensor.integrable_of_bounded hv1.measurable hv1.bounded hunit
      have hi2 := Tensor.integrable_of_bounded hv2.measurable hv2.bounded hunit
      unfold Gas.energy Wave.pair
      refine add_le_add_right (Finset.sum_le_sum fun σ _ => integral_mono_ae (hi2 σ) (hi1 σ) ?_) _
      filter_upwards [hunit.2.1 σ] with y _
      refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _)
      split_ifs
      · exact wrapPot_le_potential g hβ.le hγ L _
      · exact le_rfl
    exact hle.trans (le_csSup (wrap_bddAbove g hβ hγ reg x L hL) ⟨w, rfl⟩)
  have hup : ∀ᶠ L : ℝ in atTop,
      wrapPressure g β γ x L ≤ g.boxPressure (g.potential β γ) x L + C / L := by
    filter_upwards [eventually_ge_atTop (2 / γ + 1)] with L hL
    have hLpos : 0 < L := by
      have : 0 < 2 / γ := by positivity
      linarith
    have hd1 : 1 ≤ d := by have := g.dim; omega
    have hpow : L ^ d = L ^ (d - 1) * L := by rw [← pow_succ, Nat.sub_add_cancel hd1]
    rw [wrapPressure, Gas.boxPressure, show C / L = C * L ^ (d - 1) / L ^ d by rw [hpow]; field_simp,
      ← add_div]
    refine div_le_div_of_nonneg_right (csSup_le ⟨0, zero_mem_payoffs _ _ _ _⟩ ?_) (by positivity)
    rintro _ ⟨w, rfl⟩
    have hle : w.payoff (wrapPot g β γ L) x ≤ w.payoff (g.potential β γ) x + C * L ^ (d - 1) := by
      have hsum : w.payoff (wrapPot g β γ L) x - w.payoff (g.potential β γ) x =
          ∑ k, ∑ ψ ∈ w.family k, w.weight k ψ *
            (g.energy (g.potential β γ) ψ - g.energy (wrapPot g β γ L) ψ) := by
        simp only [Mixture.payoff, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ψ _ => by ring
      have hterm : ∀ k, ∀ ψ ∈ w.family k,
          g.energy (g.potential β γ) ψ - g.energy (wrapPot g β γ L) ψ ≤ C * L ^ (d - 1) := by
        intro k ψ hψ
        have hunit := w.vectors k ψ hψ
        obtain ⟨_, hv1⟩ := g.finite_potential β hγ
        have hv2 := wrapPot_short g hβ.le hγ hLpos
        have hi1 := Tensor.integrable_of_bounded hv1.measurable hv1.bounded hunit
        have hi2 := Tensor.integrable_of_bounded hv2.measurable hv2.bounded hunit
        unfold Gas.energy Wave.pair
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        calc ∑ σ, ((∫ y, interaction (g.potential β γ) y * ‖ψ.val σ y‖ ^ 2) -
                (∫ y, interaction (wrapPot g β γ L) y * ‖ψ.val σ y‖ ^ 2))
            = ∑ σ, ∫ y, (interaction (g.potential β γ) y - interaction (wrapPot g β γ L) y) *
                ‖ψ.val σ y‖ ^ 2 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              rw [← integral_sub (hi1 σ) (hi2 σ)]
              exact integral_congr_ae (.of_forall fun y => by ring)
          _ ≤ ∑ σ, ∫ y, (C * L ^ (d - 1)) * ‖ψ.val σ y‖ ^ 2 := by
              refine Finset.sum_le_sum fun σ _ =>
                integral_mono_ae (((hi1 σ).sub (hi2 σ)).congr (.of_forall fun y => by
                  change interaction (g.potential β γ) y * ‖ψ.val σ y‖ ^ 2 -
                    interaction (wrapPot g β γ L) y * ‖ψ.val σ y‖ ^ 2 = _; ring))
                  ((Packing.integrable_norm_sq ψ σ).const_mul _) ?_
              filter_upwards [hunit.2.1 σ] with y hy
              by_cases h0 : ψ.val σ y = 0
              · simp [h0]
              exact mul_le_mul_of_nonneg_right (hdiff L hL k.val y (hy h0).1 (hy h0).2) (sq_nonneg _)
          _ = C * L ^ (d - 1) := by
              simp only [integral_const_mul, ← Finset.mul_sum]
              rw [show (∑ σ, ∫ y, ‖ψ.val σ y‖ ^ 2) = 1 from hunit.1, mul_one]
      have hbd : ∑ k, ∑ ψ ∈ w.family k, w.weight k ψ *
          (g.energy (g.potential β γ) ψ - g.energy (wrapPot g β γ L) ψ) ≤ C * L ^ (d - 1) := by
        calc _ ≤ ∑ k, ∑ ψ ∈ w.family k, w.weight k ψ * (C * L ^ (d - 1)) :=
              Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun ψ hψ =>
                mul_le_mul_of_nonneg_left (hterm k ψ hψ) (w.nonneg k ψ hψ)
          _ = C * L ^ (d - 1) := by simp only [← Finset.sum_mul, w.trace, one_mul]
      linarith
    exact hle.trans (add_le_add_left (le_csSup (reg.1 x L hLpos) ⟨w, rfl⟩) _)
  have hlim_up : Tendsto (fun L => g.boxPressure (g.potential β γ) x L + C / L) atTop (𝓝 (g.p β γ x)) := by
    change Tendsto (fun L => g.boxPressure (g.potential β γ) x L + C / L) atTop
      (𝓝 (g.pressure (g.potential β γ) x))
    simpa using (reg.2 x).add (tendsto_const_nhds.div_atTop tendsto_id)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (reg.2 x) hlim_up hlow hup

/-- At any differentiability point `m` of `g.p β γ` at `x`, for all sufficiently large `ν`,
there exists a fixed-particle canonical state `u` in `cube d (ν * h)` whose density is
deterministically within `η` of `m` and whose wrapped payoff is within
`2 * g.T * log(scale d * L^d) + 2` of `wrapTot`. -/
theorem near_optimal_canonical (g : Gas d) {β γ x m η h : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) (reg : BoxRegular g (g.potential β γ))
    (hp : HasDerivAt (g.p β γ) m x) (hη : 0 < η) (hh : 0 < h) :
    ∀ᶠ ν : ℕ in atTop,
      let L := (ν : ℝ) * h
      ∃ n : ℕ, ∃ u : Canonical g (cube d L) n,
        |(n : ℝ) / L ^ d - m| ≤ η ∧
        L ^ d * wrapPressure g β γ x L - (2 * g.T * Real.log (Canonical.scale d * L ^ d) + 2) ≤
          u.payoff (wrapPot g β γ L) x := by
  obtain ⟨s, hs, hup, hlow⟩ := Concentration.exists_step hp (half_pos hη)
  have hL_tend : Tendsto (fun ν : ℕ => (ν : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hh
  have hd_pos : 0 < d := by have := g.dim; omega
  have hp0 := (wrapPressure_tendsto g hβ hγ reg x).comp hL_tend
  have hp_pos := (wrapPressure_tendsto g hβ hγ reg (x + s)).comp hL_tend
  have hp_neg := (wrapPressure_tendsto g hβ hγ reg (x + -s)).comp hL_tend
  have hgap_up : ∀ᶠ ν : ℕ in atTop,
      wrapPressure g β γ (x + s) ((ν : ℝ) * h) - wrapPressure g β γ x ((ν : ℝ) * h) ≤
        s * (m + η / 2) := (hp_pos.sub hp0).eventually (ge_mem_nhds hup)
  have hgap_low : ∀ᶠ ν : ℕ in atTop,
      wrapPressure g β γ (x + -s) ((ν : ℝ) * h) - wrapPressure g β γ x ((ν : ℝ) * h) ≤
        -s * (m - η / 2) := (hp_neg.sub hp0).eventually (ge_mem_nhds hlow)
  have herr_small : ∀ᶠ ν : ℕ in atTop,
      (1 / 2 + g.T * Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d)) / (((ν : ℝ) * h) ^ d) <
        s * η / 4 := by
    have h1 : Tendsto (fun L : ℝ => (1 / 2 : ℝ) / L ^ d + g.T * (Real.log (Canonical.scale d * L ^ d) / L ^ d))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop (tendsto_pow_atTop hd_pos.ne')).add
        ((Canonical.entropy_per_volume hd_pos).const_mul g.T)
    refine ((h1.comp hL_tend).eventually (gt_mem_nhds (show 0 < s * η / 4 by positivity))).mono fun ν hν => ?_
    simp only [Function.comp_apply] at hν
    linarith [show (1 / 2 + g.T * Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d)) / ((ν : ℝ) * h) ^ d =
      1 / 2 / ((ν : ℝ) * h) ^ d + g.T * (Real.log (Canonical.scale d * ((ν : ℝ) * h) ^ d) / ((ν : ℝ) * h) ^ d) by ring]
  filter_upwards [hL_tend.eventually_ge_atTop (1 : ℝ), hgap_up, hgap_low, herr_small]
    with ν hL1 hgu hgl herr
  set L : ℝ := (ν : ℝ) * h
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hLd : 0 < L ^ d := pow_pos hL0 d
  have hbdd := wrap_bddAbove g hβ hγ reg x L hL0
  have hne : (payoffs g (wrapPot g β γ L) x L).Nonempty := ⟨0, zero_mem_payoffs _ _ _ _⟩
  have hlt : wrapTot g β γ x L - 1 / 2 < sSup (payoffs g (wrapPot g β γ L) x L) := by
    unfold wrapTot; linarith
  obtain ⟨_, ⟨w, rfl⟩, hw_opt⟩ := exists_lt_of_lt_csSup hne hlt
  have htot_eq : L ^ d * wrapPressure g β γ x L = wrapTot g β γ x L := by
    unfold wrapPressure; field_simp
  dsimp only
  rw [htot_eq]
  -- Condition w on particle number j
  let vL := wrapPot g β γ L
  have hsec_le (j : Fin (w.cutoff + 1)) (hj : 0 < w.sectorProb j) :
      (w.conditioned j hj).payoff vL x ≤ wrapTot g β γ x L :=
    (w.conditioned j hj).payoff_le hbdd
  -- Exact sector decomposition identity for w.payoff vL x
  have hsec_eq (j : Fin (w.cutoff + 1)) :
      ∑ ψ ∈ w.family j, (w.weight j ψ * (x * (j.val : ℝ) - g.energy vL ψ) +
        g.T * Real.negMulLog (w.weight j ψ)) =
        (if hj : 0 < w.sectorProb j then w.sectorProb j * (w.conditioned j hj).payoff vL x else 0) +
        g.T * Real.negMulLog (w.sectorProb j) := by
    by_cases hj : 0 < w.sectorProb j
    · rw [dif_pos hj]
      let u := w.conditioned j hj
      let p := w.sectorProb j
      have hp_eq (i : ↥(w.family j)) : w.weight j i.val = p * u.p i := (mul_div_cancel₀ _ hj.ne').symm
      rw [← Finset.sum_coe_sort]
      conv_rhs =>
        rhs
        rw [← one_mul (g.T * _), ← u.trace]
      rw [Canonical.payoff, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change w.weight j i.val * (x * j.val - g.energy vL i.val) + g.T * _ =
        p * (u.p i * (x * j.val - g.energy vL i.val) + g.T * Real.negMulLog (u.p i)) +
        u.p i * (g.T * Real.negMulLog p)
      rw [hp_eq i, Real.negMulLog_mul]
      ring
    · rw [dif_neg hj]
      have hz := le_antisymm (not_lt.mp hj) (w.sector_nn j)
      have he := (Finset.sum_eq_zero_iff_of_nonneg (w.nonneg j)).mp hz
      rw [hz]
      simp only [zero_add, Real.negMulLog_zero, mul_zero]
      exact Finset.sum_eq_zero fun ψ hψ => by simp [he ψ hψ]
  -- Define deficit D j ≥ 0 for each sector j
  let D : Fin (w.cutoff + 1) → ℝ := fun j =>
    if hj : 0 < w.sectorProb j then wrapTot g β γ x L - (w.conditioned j hj).payoff vL x else 0
  have hD_nn (j : Fin (w.cutoff + 1)) : 0 ≤ D j := by
    unfold D
    split_ifs with hj
    · linarith [hsec_le j hj]
    · exact le_rfl
  have hD_sum : ∑ j, w.sectorProb j * D j ≤
      1 / 2 + g.T * Real.log (Canonical.scale d * L ^ d) := by
    have hpay : w.payoff vL x = (∑ j, if hj : 0 < w.sectorProb j then
        w.sectorProb j * (w.conditioned j hj).payoff vL x else 0) +
        g.T * ∑ j, Real.negMulLog (w.sectorProb j) := by
      unfold Mixture.payoff
      simp_rw [hsec_eq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hent : ∑ j, Real.negMulLog (w.sectorProb j) ≤ Real.log (Canonical.scale d * L ^ d) :=
      w.sector_entropy (Canonical.sectors_le hL1)
    have hD_id : ∑ j, w.sectorProb j * D j = wrapTot g β γ x L -
        ∑ j, if hj : 0 < w.sectorProb j then
          w.sectorProb j * (w.conditioned j hj).payoff vL x else 0 := by
      have h1 : ∀ j, w.sectorProb j * D j = w.sectorProb j * wrapTot g β γ x L -
          (if hj : 0 < w.sectorProb j then w.sectorProb j * (w.conditioned j hj).payoff vL x else 0) := by
        intro j
        unfold D
        split_ifs with hj
        · ring
        · have hz := le_antisymm (not_lt.mp hj) (w.sector_nn j)
          simp [hz]
      simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have htr : ∑ j, w.sectorProb j = 1 := w.trace
      rw [htr, one_mul]
    have hT_ent := mul_le_mul_of_nonneg_left hent g.temp_nonneg
    linarith
  -- Every far sector (|(j : ℝ) / L^d - m| > η) has D j ≥ L^d * (s * η / 2)
  have hD_far (j : Fin (w.cutoff + 1)) (hj : 0 < w.sectorProb j)
      (hfar : η < |(j.val : ℝ) / L ^ d - m|) :
      L ^ d * (s * η / 2) ≤ D j := by
    unfold D
    rw [dif_pos hj]
    let u := w.conditioned j hj
    rcases lt_or_ge ((j.val : ℝ) / L ^ d) m with hlt | hge
    · have hlow_j : (j.val : ℝ) / L ^ d < m - η := by
        rw [abs_of_neg (by linarith)] at hfar; linarith
      have hch := u.change_mu vL x (-s)
      have hub : u.payoff vL (x + -s) ≤ L ^ d * wrapPressure g β γ (x + -s) L := by
        have := u.payoff_le (wrap_bddAbove g hβ hγ reg (x + -s) L hL0)
        rwa [wrapPressure, mul_div_cancel₀ _ hLd.ne']
      have hprod : (j.val : ℝ) ≤ L ^ d * (m - η) := by
        have := (div_le_iff₀ hLd).mp hlow_j.le; linarith
      have h1 : -s * (j.val : ℝ) ≥ -s * (L ^ d * (m - η)) := by nlinarith
      have h2 : L ^ d * (wrapPressure g β γ (x + -s) L - wrapPressure g β γ x L) ≤
          L ^ d * (-s * (m - η / 2)) := mul_le_mul_of_nonneg_left hgl hLd.le
      nlinarith
    · have hhi_j : m + η < (j.val : ℝ) / L ^ d := by
        rw [abs_of_nonneg (by linarith)] at hfar; linarith
      have hch := u.change_mu vL x s
      have hub : u.payoff vL (x + s) ≤ L ^ d * wrapPressure g β γ (x + s) L := by
        have := u.payoff_le (wrap_bddAbove g hβ hγ reg (x + s) L hL0)
        rwa [wrapPressure, mul_div_cancel₀ _ hLd.ne']
      have hprod : L ^ d * (m + η) ≤ (j.val : ℝ) := by
        have := (le_div_iff₀ hLd).mp hhi_j.le; linarith
      have h1 : s * (j.val : ℝ) ≥ s * (L ^ d * (m + η)) := by nlinarith
      have h2 : L ^ d * (wrapPressure g β γ (x + s) L - wrapPressure g β γ x L) ≤
          L ^ d * (s * (m + η / 2)) := mul_le_mul_of_nonneg_left hgu hLd.le
      nlinarith
  -- By Markov, good sectors have total weight > 1/2
  classical
  let good := Finset.univ.filter fun j : Fin (w.cutoff + 1) => |(j.val : ℝ) / L ^ d - m| ≤ η
  have hbad_prob : ∑ j ∈ goodᶜ, w.sectorProb j < 1 / 2 := by
    have hmark : (∑ j ∈ goodᶜ, w.sectorProb j) * (L ^ d * (s * η / 2)) ≤
        ∑ j, w.sectorProb j * D j := by
      rw [Finset.sum_mul]
      calc ∑ j ∈ goodᶜ, w.sectorProb j * (L ^ d * (s * η / 2))
          ≤ ∑ j ∈ goodᶜ, w.sectorProb j * D j := by
            refine Finset.sum_le_sum fun j hj => ?_
            rcases (w.sector_nn j).eq_or_lt with hz | hpos
            · simp [← hz]
            · have hfar : η < |(j.val : ℝ) / L ^ d - m| := by
                have hnot : j ∉ good := Finset.mem_compl.mp hj
                simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
                exact hnot
              exact mul_le_mul_of_nonneg_left (hD_far j hpos hfar) hpos.le
        _ ≤ ∑ j, w.sectorProb j * D j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
              mul_nonneg (w.sector_nn j) (hD_nn j)
    have hden : 0 < L ^ d * (s * η / 2) := by positivity
    have hdiv := (div_lt_iff₀ hLd).mp herr
    nlinarith
  have hgood_prob : 1 / 2 < ∑ j ∈ good, w.sectorProb j := by
    have htot : ∑ j ∈ good, w.sectorProb j + ∑ j ∈ goodᶜ, w.sectorProb j = 1 := by
      rw [Finset.sum_add_sum_compl]; exact w.trace
    linarith
  -- There exists j ∈ good with 0 < sectorProb j and D j ≤ 2 * (1/2 + g.T * log(scale d * L^d))
  have hex : ∃ j ∈ good, 0 < w.sectorProb j ∧
      D j ≤ 2 * (1 / 2 + g.T * Real.log (Canonical.scale d * L ^ d)) := by
    by_contra! hall
    have h1 : (∑ j ∈ good, w.sectorProb j) * (2 * (1 / 2 + g.T * Real.log (Canonical.scale d * L ^ d))) <
        ∑ j ∈ good, w.sectorProb j * D j := by
      rw [Finset.sum_mul]
      refine Finset.sum_lt_sum (fun j hj => ?_) ?_
      · rcases (w.sector_nn j).eq_or_lt with hz | hpos
        · simp [← hz]
        · exact mul_le_mul_of_nonneg_left (hall j hj hpos).le hpos.le
      · have hne_g : ∃ j ∈ good, 0 < w.sectorProb j := by
          by_contra! h0
          have hs0 : ∑ j ∈ good, w.sectorProb j ≤ 0 :=
            Finset.sum_nonpos fun j hj => h0 j hj
          linarith
        obtain ⟨j₀, hj₀, hpos⟩ := hne_g
        exact ⟨j₀, hj₀, mul_lt_mul_of_pos_left (hall j₀ hj₀ hpos) hpos⟩
    have h2 : ∑ j ∈ good, w.sectorProb j * D j ≤ ∑ j, w.sectorProb j * D j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
        mul_nonneg (w.sector_nn j) (hD_nn j)
    have hlog_nn : 0 ≤ Real.log (Canonical.scale d * L ^ d) := by
      apply Real.log_nonneg
      have hsc : 1 ≤ Canonical.scale d := by
        unfold Canonical.scale
        have : 0 ≤ ((d : ℝ) + 3) ^ d := by positivity
        linarith
      have hLp : 1 ≤ L ^ d := one_le_pow₀ hL1
      nlinarith
    have hE_nn : 0 ≤ 1 / 2 + g.T * Real.log (Canonical.scale d * L ^ d) :=
      add_nonneg (by norm_num) (mul_nonneg g.temp_nonneg hlog_nn)
    nlinarith
  obtain ⟨j, hj_good, hj_pos, hj_D⟩ := hex
  refine ⟨j.val, w.conditioned j hj_pos, (Finset.mem_filter.mp hj_good).2, ?_⟩
  unfold D at hj_D
  rw [dif_pos hj_pos] at hj_D
  linarith

end QuantumVDW.TwoPhase
