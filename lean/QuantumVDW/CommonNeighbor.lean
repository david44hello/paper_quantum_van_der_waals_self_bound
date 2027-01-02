module

public import QuantumVDW.OccupationReduction
public import QuantumVDW.WallLayer

/-!
# Common-neighbor estimates and box-averaged occupations
## version 0.10 — 20261226. Finite-lattice smoothing over a small positive-attraction cube controls squared density deviations by local payments, with constants uniform in the Kac scale.
-/

@[expose] public section
open Set Finset
noncomputable section
namespace QuantumVDW.Walls
open Kac Corridor Glue

variable {d : ℕ}

/-! ## Finite lattice neighborhoods and box averages -/

def expandFin (s : ℕ) (S : Finset (Site d)) : Finset (Site d) :=
  S.biUnion fun u => cube u s

lemma mem_expandFin {s : ℕ} {S : Finset (Site d)} {x : Site d} :
    x ∈ expandFin s S ↔ ∃ u ∈ S, Near s u x := by
  simp only [expandFin, Finset.mem_biUnion, mem_cube]

lemma subset_expandFin (s : ℕ) (S : Finset (Site d)) : S ⊆ expandFin s S :=
  fun x hx => mem_expandFin.mpr ⟨x, hx, Near.refl s x⟩

lemma expandFin_mono {s₁ s₂ : ℕ} {S₁ S₂ : Finset (Site d)}
    (hS : S₁ ⊆ S₂) (hs : s₁ ≤ s₂) : expandFin s₁ S₁ ⊆ expandFin s₂ S₂ := by
  intro x hx
  obtain ⟨u, hu, hux⟩ := mem_expandFin.mp hx
  exact mem_expandFin.mpr ⟨u, hS hu, hux.mono hs⟩

lemma expandFin_add (s₁ s₂ : ℕ) (S : Finset (Site d)) :
    expandFin s₂ (expandFin s₁ S) ⊆ expandFin (s₁ + s₂) S := by
  intro x hx
  obtain ⟨v, hv, hvx⟩ := mem_expandFin.mp hx
  obtain ⟨u, hu, huv⟩ := mem_expandFin.mp hv
  exact mem_expandFin.mpr ⟨u, hu, huv.trans hvx⟩

lemma expandFin_zero (S : Finset (Site d)) : expandFin 0 S = S := by
  ext x
  rw [mem_expandFin]
  constructor
  · rintro ⟨u, hu, hux⟩
    have heq : u = x := funext fun i => by
      have hi := hux i
      simp only [Nat.cast_zero, abs_nonpos_iff, sub_eq_zero] at hi
      exact hi
    rwa [← heq]
  · intro hx
    exact ⟨x, hx, Near.refl 0 x⟩

lemma card_expandFin_le (s : ℕ) (S : Finset (Site d)) :
    (expandFin s S).card ≤ S.card * (2 * s + 1) ^ d := by
  refine Finset.card_biUnion_le.trans ?_
  simp only [card_cube, Finset.sum_const, smul_eq_mul]
  exact le_rfl

def boxAvg (J : ℕ) (u : Site d → ℝ) (x : Site d) : ℝ :=
  (∑ y ∈ cube x J, u y) / ((2 * J + 1 : ℝ) ^ d)

lemma boxAvg_nonneg {J : ℕ} {u : Site d → ℝ} (hu : ∀ y, 0 ≤ u y) (x : Site d) :
    0 ≤ boxAvg J u x :=
  div_nonneg (Finset.sum_nonneg fun y _ => hu y) (by positivity)

lemma boxAvg_le_const {J : ℕ} {u : Site d → ℝ} {C : ℝ} (hu : ∀ y, u y ≤ C) (x : Site d) :
    boxAvg J u x ≤ C := by
  have hpos : (0 : ℝ) < (2 * J + 1 : ℝ) ^ d := by positivity
  rw [boxAvg, div_le_iff₀ hpos]
  calc ∑ y ∈ cube x J, u y ≤ ∑ _y ∈ cube x J, C := Finset.sum_le_sum fun y _ => hu y
    _ = C * ((2 * J + 1 : ℝ) ^ d) := by
      simp only [Finset.sum_const, card_cube, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_comm]

lemma sum_boxAvg_le {J : ℕ} {z : Site d → ℝ} (hz : ∀ y, 0 ≤ z y) (B : Finset (Site d)) :
    ∑ x ∈ B, boxAvg J z x ≤ ∑ y ∈ expandFin J B, z y := by
  have hpos : (0 : ℝ) < (2 * J + 1 : ℝ) ^ d := by positivity
  unfold boxAvg
  rw [← Finset.sum_div, div_le_iff₀ hpos]
  have h1 : (∑ x ∈ B, ∑ y ∈ cube x J, z y) =
      ∑ x ∈ B, ∑ y ∈ expandFin J B, if y ∈ cube x J then z y else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y
    simp only [Finset.mem_filter, mem_expandFin, mem_cube]
    exact ⟨fun h => ⟨⟨x, hx, h⟩, h⟩, And.right⟩
  rw [h1, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  have hsub : B.filter (fun x => y ∈ cube x J) ⊆ cube y J := by
    intro x hx
    exact mem_cube.mpr (mem_cube.mp (Finset.mem_filter.mp hx).2).symm
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm (z y)]
  refine mul_le_mul_of_nonneg_right ?_ (hz y)
  have hc : ((B.filter (fun x => y ∈ cube x J)).card : ℝ) ≤ ((cube y J).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  simpa only [card_cube, Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one] using hc

lemma sum_boxAvg_le_of_sub {J : ℕ} {z : Site d → ℝ} (hz : ∀ y, 0 ≤ z y)
    {B T : Finset (Site d)} (hBT : expandFin J B ⊆ T) :
    ∑ x ∈ B, boxAvg J z x ≤ ∑ y ∈ T, z y :=
  (sum_boxAvg_le hz B).trans (Finset.sum_le_sum_of_subset_of_nonneg hBT fun y _ _ => hz y)

/-! ## Pure arithmetic common-neighbor inequalities -/

theorem common_neighbor_sq {T K : Finset (Site d)} {a : Site d → Site d → ℝ}
    {u z : Site d → ℝ} {i y : Site d} {lam b : ℝ}
    (hK : K ⊆ T) (hlam : 0 ≤ lam) (ha : ∀ p q, 0 ≤ a p q)
    (hzi : (1 / 4 : ℝ) * ∑ k ∈ T, a i k * (u i - u k) ^ 2 ≤ z i)
    (hzy : (1 / 4 : ℝ) * ∑ k ∈ T, a y k * (u y - u k) ^ 2 ≤ z y)
    (hKi : ∀ k ∈ K, lam ≤ a i k) (hKy : ∀ k ∈ K, lam ≤ a y k)
    (hb : b ≤ lam * K.card) :
    b * (u i - u y) ^ 2 ≤ 8 * (z i + z y) := by
  have h1 : lam * K.card * (u i - u y) ^ 2 ≤
      2 * (∑ k ∈ K, lam * (u i - u k) ^ 2) + 2 * (∑ k ∈ K, lam * (u y - u k) ^ 2) := by
    rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    have hlhs : lam * K.card * (u i - u y) ^ 2 = ∑ _k ∈ K, lam * (u i - u y) ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hlhs]
    refine Finset.sum_le_sum fun k _ => ?_
    have hsq : (u i - u y) ^ 2 ≤ 2 * (u i - u k) ^ 2 + 2 * (u y - u k) ^ 2 := by
      nlinarith [sq_nonneg (u i + u y - 2 * u k)]
    nlinarith
  have h2 : ∑ k ∈ K, lam * (u i - u k) ^ 2 ≤ ∑ k ∈ T, a i k * (u i - u k) ^ 2 :=
    (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hKi k hk) (sq_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hK fun k _ _ => mul_nonneg (ha i k) (sq_nonneg _))
  have h3 : ∑ k ∈ K, lam * (u y - u k) ^ 2 ≤ ∑ k ∈ T, a y k * (u y - u k) ^ 2 :=
    (Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hKy k hk) (sq_nonneg _)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hK fun k _ _ => mul_nonneg (ha y k) (sq_nonneg _))
  have h4 : b * (u i - u y) ^ 2 ≤ lam * K.card * (u i - u y) ^ 2 :=
    mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  linarith

theorem box_avg_sq {J : ℕ} {u z : Site d → ℝ} {i : Site d} {b : ℝ}
    (hb : 0 ≤ b) (hcn : ∀ y ∈ cube i J, b * (u i - u y) ^ 2 ≤ 8 * (z i + z y)) :
    b * (u i - boxAvg J u i) ^ 2 ≤ 8 * z i + 8 * boxAvg J z i := by
  set N : ℝ := (2 * J + 1 : ℝ) ^ d
  have hN : 0 < N := by positivity
  have hcard : ((cube i J).card : ℝ) = N := by
    simp [N, card_cube]
  have hdiff : u i - boxAvg J u i = (∑ y ∈ cube i J, (u i - u y)) / N := by
    unfold boxAvg
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, sub_div,
      mul_div_cancel_left₀ _ hN.ne']
  have hjensen : (u i - boxAvg J u i) ^ 2 ≤ (∑ y ∈ cube i J, (u i - u y) ^ 2) / N := by
    rw [hdiff, div_pow, div_le_div_iff₀ (pow_pos hN 2) hN]
    have hcs : (∑ y ∈ cube i J, (u i - u y)) ^ 2 ≤
        ((cube i J).card : ℝ) * ∑ y ∈ cube i J, (u i - u y) ^ 2 := by
      have h0 : 0 ≤ ∑ a ∈ cube i J, ∑ b ∈ cube i J, ((u i - u a) - (u i - u b)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ a ∈ cube i J, ∑ b ∈ cube i J, ((u i - u a) - (u i - u b)) ^ 2 =
          2 * ((cube i J).card : ℝ) * (∑ a ∈ cube i J, (u i - u a) ^ 2) -
            2 * (∑ a ∈ cube i J, (u i - u a)) ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    rw [hcard] at hcs
    nlinarith [sq_nonneg N]
  calc b * (u i - boxAvg J u i) ^ 2
      ≤ b * ((∑ y ∈ cube i J, (u i - u y) ^ 2) / N) := mul_le_mul_of_nonneg_left hjensen hb
    _ = (∑ y ∈ cube i J, b * (u i - u y) ^ 2) / N := by rw [← mul_div_assoc, Finset.mul_sum]
    _ ≤ (∑ y ∈ cube i J, 8 * (z i + z y)) / N :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum hcn) hN.le
    _ = 8 * z i + 8 * boxAvg J z i := by
      unfold boxAvg
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
        ← Finset.mul_sum]
      field_simp [hN.ne']
      ring

/-! ## Lipschitz smoothness of box averages -/

lemma cube_sdiff_card (_hd : 1 ≤ d) {q J : ℕ} {x y : Site d} (hxy : Near q x y) (hq : q ≤ J) :
    (cube x J \ cube y J).card ≤ 2 * d * q * (2 * J + 1) ^ (d - 1) := by
  let S (l : Fin d) : Finset (Site d) :=
    Fintype.piFinset fun i =>
      if i = l then Finset.Ico (x l - J) (x l - J + q) ∪ Finset.Ioc (x l + J - q) (x l + J)
      else Finset.Icc (x i - J) (x i + J)
  have hsub : cube x J \ cube y J ⊆ Finset.univ.biUnion S := by
    intro z hz
    rw [Finset.mem_sdiff, mem_cube, mem_cube] at hz
    obtain ⟨hxz, hyz⟩ := hz
    unfold Near at hyz
    push Not at hyz
    obtain ⟨l, hl⟩ := hyz
    refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, Fintype.mem_piFinset.mpr fun i => ?_⟩
    by_cases hil : i = l
    · subst hil
      simp only [ite_true, Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]
      have h1 := abs_le.mp (hxz i)
      have h2 := abs_le.mp (hxy i)
      have h3 := lt_abs.mp hl
      omega
    · simp only [hil, ite_false, Finset.mem_Icc]
      have h1 := abs_le.mp (hxz i)
      omega
  have hcardS (l : Fin d) : (S l).card ≤ 2 * q * (2 * J + 1) ^ (d - 1) := by
    rw [Fintype.card_piFinset]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    have hlcard : (Finset.Ico (x l - J) (x l - J + q) ∪ Finset.Ioc (x l + J - q) (x l + J)).card ≤
        2 * q := by
      refine Finset.card_union_le _ _ |>.trans ?_
      rw [Int.card_Ico, Int.card_Ioc]
      omega
    have hother : ∏ i ∈ Finset.univ.erase l,
        (if i = l then Finset.Ico (x l - J) (x l - J + q) ∪ Finset.Ioc (x l + J - q) (x l + J)
          else Finset.Icc (x i - J) (x i + J)).card = (2 * J + 1) ^ (d - 1) := by
      have he (i : Fin d) (hi : i ∈ Finset.univ.erase l) :
          (if i = l then Finset.Ico (x l - J) (x l - J + q) ∪ Finset.Ioc (x l + J - q) (x l + J)
            else Finset.Icc (x i - J) (x i + J)).card = 2 * J + 1 := by
        rw [ite_eq_right (Finset.ne_of_mem_erase hi), Int.card_Icc]
        omega
      rw [Finset.prod_congr rfl he, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
        Finset.card_univ, Fintype.card_fin]
    rw [ite_eq_left rfl, hother]
    exact Nat.mul_le_mul_right _ hlcard
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ l : Fin d, (S l).card ≤ ∑ _l : Fin d, 2 * q * (2 * J + 1) ^ (d - 1) :=
        Finset.sum_le_sum fun l _ => hcardS l
    _ = 2 * d * q * (2 * J + 1) ^ (d - 1) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring

lemma boxAvg_lip (hd : 1 ≤ d) {q J : ℕ} {u : Site d → ℝ} {Cap : ℝ} {x y : Site d}
    (hu0 : ∀ z, 0 ≤ u z) (huC : ∀ z, u z ≤ Cap) (hCap : 0 ≤ Cap)
    (hxy : Near q x y) (hq : q ≤ J) :
    |boxAvg J u x - boxAvg J u y| ≤ 2 * (d : ℝ) * (q : ℝ) * Cap / (2 * (J : ℝ) + 1) := by
  have hJ : (0 : ℝ) < 2 * (J : ℝ) + 1 := by positivity
  have hpow : (2 * (J : ℝ) + 1) ^ d = (2 * (J : ℝ) + 1) ^ (d - 1) * (2 * (J : ℝ) + 1) := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hdiff : ∑ z ∈ cube x J, u z - ∑ z ∈ cube y J, u z =
      ∑ z ∈ cube x J \ cube y J, u z - ∑ z ∈ cube y J \ cube x J, u z := by
    have h1 := Finset.sum_sdiff (s₁ := cube x J ∩ cube y J) (s₂ := cube x J)
      Finset.inter_subset_left (f := u)
    have h2 := Finset.sum_sdiff (s₁ := cube x J ∩ cube y J) (s₂ := cube y J)
      Finset.inter_subset_right (f := u)
    have hs1 : cube x J \ (cube x J ∩ cube y J) = cube x J \ cube y J := by
      ext z; simp
    have hs2 : cube y J \ (cube x J ∩ cube y J) = cube y J \ cube x J := by
      ext z; simp
    rw [hs1] at h1
    rw [hs2] at h2
    linarith
  have hbound (a b : Site d) (hab : Near q a b) :
      0 ≤ ∑ z ∈ cube a J \ cube b J, u z ∧
      ∑ z ∈ cube a J \ cube b J, u z ≤
        2 * (d : ℝ) * (q : ℝ) * Cap * (2 * (J : ℝ) + 1) ^ (d - 1) := by
    refine ⟨Finset.sum_nonneg fun z _ => hu0 z, ?_⟩
    calc ∑ z ∈ cube a J \ cube b J, u z
        ≤ ∑ _z ∈ cube a J \ cube b J, Cap := Finset.sum_le_sum fun z _ => huC z
      _ = ((cube a J \ cube b J).card : ℝ) * Cap := by simp
      _ ≤ (2 * (d : ℝ) * (q : ℝ) * (2 * (J : ℝ) + 1) ^ (d - 1)) * Cap := by
        refine mul_le_mul_of_nonneg_right ?_ hCap
        exact_mod_cast cube_sdiff_card hd hab hq
      _ = _ := by ring
  have hb1 := hbound x y hxy
  have hb2 := hbound y x hxy.symm
  unfold boxAvg
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 * (J : ℝ) + 1) ^ d), hdiff]
  have habs : |∑ z ∈ cube x J \ cube y J, u z - ∑ z ∈ cube y J \ cube x J, u z| ≤
      2 * (d : ℝ) * (q : ℝ) * Cap * (2 * (J : ℝ) + 1) ^ (d - 1) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  refine (div_le_div_of_nonneg_right habs (by positivity)).trans_eq ?_
  rw [hpow]
  field_simp [hJ.ne']

/-! ## Support radii and positive lower-envelope patch -/

def D0 (δ : ℝ) : ℕ := ⌈1 / δ⌉₊ + 2

lemma D0_ge_two (δ : ℝ) : 2 ≤ D0 δ := by unfold D0; omega

lemma D0_ge_one (δ : ℝ) : 1 ≤ D0 δ := by unfold D0; omega

lemma D0_le {δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) : (D0 δ : ℝ) ≤ 4 / δ := by
  unfold D0
  push_cast
  have hc : (⌈1 / δ⌉₊ : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : (3 : ℝ) ≤ 3 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have h4 : (4 : ℝ) / δ = 1 / δ + 3 / δ := by ring
  linarith

lemma linkFactor_pos_near (g : Gas d) {α γ h δ : ℝ} {k : Site d}
    (hg : 0 < γ) (hh : 0 < h) (hd : γ * h = δ)
    (hk : 0 < linkFactor g α γ h k) : Near (D0 δ) 0 k := by
  have hm : k ∈ radiusSet d (reach γ h) := by
    by_contra hn
    have hz := linkFactor_zero g α hh hg (reach_ge hg hh) hn
    linarith
  intro i
  have hi := mem_radius.mp hm i
  simp only [Pi.zero_apply, zero_sub, abs_neg]
  refine hi.trans ?_
  have hr : reach γ h ≤ D0 δ := by
    unfold reach D0
    rw [hd]
    omega
  exact_mod_cast hr

lemma highFactor_pos_near (g : Gas d) {α γ h δ : ℝ} {k : Site d}
    (hα : 0 < α) (hg : 0 < γ) (hh : 0 < h) (hd : γ * h = δ)
    (hk : 0 < highFactor g α γ h k) : Near (D0 δ) 0 k := by
  have hδ : 0 < δ := hd ▸ mul_pos hg hh
  have hedge : 0 < edge true g.J δ (-k) := by
    unfold highFactor weight at hk
    rw [hd] at hk
    by_contra! hle
    have hnonpos : α * (δ ^ d * edge true g.J δ (-k) / h ^ d) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα.le
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle)
          (by positivity))
    linarith
  have hex : ∃ z ∈ band δ (-k), g.J z ≠ 0 := by
    by_contra! hz
    have h0 := (edge_bounds (J := g.J) hδ true (-k) (a := 0) (b := 0) fun y hy => by
      simp [hz y hy]).2
    linarith
  obtain ⟨z, hzb, hzne⟩ := hex
  have hzsupp : z ∈ Set.univ.pi fun _ : Fin d => Icc (-1 : ℝ) 1 := by
    by_contra hns
    exact hzne (g.long.support z hns)
  intro i
  simp only [Pi.zero_apply, zero_sub, abs_neg]
  have hz1 : |z i| ≤ 1 := abs_le.mpr (hzsupp i (mem_univ _))
  have hz2 : |z i - δ * ((-k) i : ℝ)| ≤ 2 * δ := hzb i
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, sub_neg_eq_add] at hz2
  have h3 : δ * |(k i : ℝ)| ≤ 1 + 2 * δ := by
    have ht : |δ * (k i : ℝ)| ≤ |z i + δ * (k i : ℝ)| + |z i| := by
      have := abs_sub (z i + δ * (k i : ℝ)) (z i)
      rw [add_sub_cancel_left] at this
      exact this
    rw [abs_mul, abs_of_pos hδ] at ht
    linarith
  have h4 : |(k i : ℝ)| ≤ 1 / δ + 2 := by
    have hdiv := (le_div_iff₀' hδ).mpr h3
    have hsimp : (1 + 2 * δ) / δ = 1 / δ + 2 := by field_simp [hδ.ne']
    linarith
  have h5 : |(k i : ℝ)| ≤ (D0 δ : ℝ) := by
    unfold D0
    push_cast
    linarith [Nat.le_ceil (1 / δ)]
  exact_mod_cast h5

theorem lower_patch (g : Gas d) {α : ℝ} (hα : 0 < α) :
    ∃ t_box > 0, t_box ≤ 1 / 4 ∧ ∃ b_cn > 0,
      ∀ δ : ℝ, 0 < δ → δ ≤ min (t_box / 2) (1 / 2) →
      let J := ⌊t_box / δ⌋₊
      1 ≤ J ∧ J ≤ D0 δ ∧ t_box ≤ (2 * (J : ℝ) + 1) * δ ∧
      ∀ γ h : ℝ, 0 < γ → 0 < h → γ * h = δ →
      ∀ x x' : Site d, Near J x x' →
        ∃ (K : Finset (Site d)) (lam : ℝ),
          0 ≤ lam ∧ b_cn ≤ lam * K.card ∧
          K ⊆ cube x (D0 δ) ∧ K ⊆ cube x' (D0 δ) ∧
          ∀ w ∈ K, lam ≤ h ^ d * linkFactor g α γ h (w - x) ∧
            lam ≤ h ^ d * linkFactor g α γ h (w - x') := by
  obtain ⟨yJ, rJ, hrJ, aJ, haJ, hpatch⟩ := positive_patch g
  obtain ⟨BJ, hBJ⟩ := g.long.bounded
  let t_box := min (rJ / 8) (1 / 4)
  have ht_pos : 0 < t_box := lt_min (by positivity) (by norm_num)
  have ht_le : t_box ≤ 1 / 4 := min_le_right _ _
  have ht_rJ : t_box ≤ rJ / 8 := min_le_left _ _
  refine ⟨t_box, ht_pos, ht_le, α * aJ * t_box ^ d, by positivity, ?_⟩
  intro δ hδ hδle
  have hδt : δ ≤ t_box / 2 := (le_min_iff.mp hδle).1
  have hδ1 : δ ≤ 1 / 2 := (le_min_iff.mp hδle).2
  let J := ⌊t_box / δ⌋₊
  have hJ1 : 1 ≤ J := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hδ).mpr (by linarith))
  have hJ_mul : (J : ℝ) * δ ≤ t_box := (le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))
  have hJ_gt : t_box < ((J : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one _)
  have hJ_D0 : J ≤ D0 δ := by
    have h1 : t_box / δ ≤ 1 / δ := div_le_div_of_nonneg_right (by linarith) hδ.le
    have h2 : J ≤ ⌈1 / δ⌉₊ := Nat.floor_le_of_le (h1.trans (Nat.le_ceil _))
    unfold D0
    omega
  have hJ_2 : t_box ≤ (2 * (J : ℝ) + 1) * δ := by nlinarith
  refine ⟨hJ1, hJ_D0, hJ_2, ?_⟩
  intro γ h hg hh hγh x x' hxx'
  let c0 : Site d := idx δ yJ
  let K : Finset (Site d) := cube (x + c0) J
  let lam : ℝ := α * aJ * δ ^ d
  have hlam_nn : 0 ≤ lam := by positivity
  have hlam_pos : 0 < lam := by positivity
  have hgood (k : Site d) (hk : Near (2 * J) c0 k) :
      lam ≤ h ^ d * linkFactor g α γ h k := by
    rw [← factor_neg]
    have hband : ∀ z ∈ band δ k, g.J z ∈ Icc aJ BJ := by
      intro z hz
      refine ⟨hpatch z ((dist_pi_lt_iff hrJ).mpr fun i => ?_), hBJ z⟩
      have hc0 := ((mem_box hδ).mpr (rfl : idx δ yJ = c0)) i (mem_univ _)
      have hzk := abs_le.mp (hz i)
      have hck := abs_le.mp (hk i)
      have hck' : |(c0 i : ℝ) - (k i : ℝ)| ≤ 2 * (J : ℝ) := by exact_mod_cast hk i
      have hck'' := abs_le.mp hck'
      rw [Real.dist_eq, abs_lt]
      have hδr : δ ≤ rJ / 16 := by linarith
      constructor <;> nlinarith [hc0.1, hc0.2, hzk.1, hzk.2, hck''.1, hck''.2]
    have hed : aJ ≤ edge false g.J δ k := (edge_bounds hδ false k hband).1
    unfold linkFactor weight
    rw [neg_neg, hγh]
    have hcancel : h ^ d * (α * (δ ^ d * edge false g.J δ k / h ^ d)) =
        α * edge false g.J δ k * δ ^ d := by field_simp [hh.ne']
    rw [hcancel]
    unfold lam
    nlinarith [pow_pos hδ d]
  have hKx (w : Site d) (hw : w ∈ K) : Near J c0 (w - x) := by
    have h1 := mem_cube.mp hw
    intro i
    have hi := h1 i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    have heq : x i + c0 i - w i = c0 i - (w i - x i) := by ring
    rwa [← heq]
  have hKx' (w : Site d) (hw : w ∈ K) : Near (2 * J) c0 (w - x') := by
    have h1 := hKx w hw
    intro i
    have h2 := h1 i
    have h3 := hxx' i
    have heq : c0 i - (w i - x' i) = (c0 i - (w i - x i)) - (x i - x' i) := by ring
    rw [Pi.sub_apply, heq]
    have habs := abs_sub (c0 i - (w i - x i)) (x i - x' i)
    have hcast : ((2 * J : ℕ) : ℤ) = (J : ℤ) + (J : ℤ) := by omega
    rw [hcast]
    exact habs.trans (add_le_add h2 h3)
  have hval (w : Site d) (hw : w ∈ K) :
      lam ≤ h ^ d * linkFactor g α γ h (w - x) ∧ lam ≤ h ^ d * linkFactor g α γ h (w - x') :=
    ⟨hgood (w - x) ((hKx w hw).mono (by omega)), hgood (w - x') (hKx' w hw)⟩
  refine ⟨K, lam, hlam_nn, ?_, ?_, ?_, hval⟩
  · have hcardK : (K.card : ℝ) = (2 * (J : ℝ) + 1) ^ d := by
      simp [K, card_cube]
    rw [hcardK]
    unfold lam
    rw [mul_assoc (α * aJ), ← mul_pow, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos.le hJ_2 d) (by positivity)
  · intro w hw
    have hpos : 0 < linkFactor g α γ h (w - x) := by
      have h1 := (hval w hw).1
      have hhd : 0 < h ^ d := pow_pos hh d
      nlinarith
    have hn := linkFactor_pos_near g hg hh hγh hpos
    refine mem_cube.mpr fun i => ?_
    have hi := hn i
    simp only [Pi.zero_apply, zero_sub, abs_neg, Pi.sub_apply] at hi
    rwa [abs_sub_comm]
  · intro w hw
    have hpos : 0 < linkFactor g α γ h (w - x') := by
      have h1 := (hval w hw).2
      have hhd : 0 < h ^ d := pow_pos hh d
      nlinarith
    have hn := linkFactor_pos_near g hg hh hγh hpos
    refine mem_cube.mpr fun i => ?_
    have hi := hn i
    simp only [Pi.zero_apply, zero_sub, abs_neg, Pi.sub_apply] at hi
    rwa [abs_sub_comm]

/-! ## Pointwise density classification inequalities -/

lemma pay_low_density {r u : ℝ} (hr : 0 < r) (hu0 : 0 ≤ u) (hu : u ≤ r / 2) :
    min 1 (r / 2) * u ≤ Wide.pay r u := by
  unfold Wide.pay
  refine le_min ?_ ?_
  · exact mul_le_of_le_one_left hu0 (min_le_left _ _)
  · calc min 1 (r / 2) * u ≤ (r / 2) * u := mul_le_mul_of_nonneg_right (min_le_right _ _) hu0
      _ ≤ (r / 2) * (r / 2) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ ≤ (u - r) ^ 2 := by nlinarith

lemma pay_high_density {r u Cap : ℝ} (hr : 0 < r) (hCap : 0 ≤ Cap)
    (hu : r / 2 ≤ u) (huC : u ≤ Cap) :
    min 1 (r / (2 * (Cap + r) ^ 2)) * (u - r) ^ 2 ≤ Wide.pay r u := by
  unfold Wide.pay
  refine le_min ?_ (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
  have hcr : 0 < Cap + r := by linarith
  have hsq : (u - r) ^ 2 ≤ (Cap + r) ^ 2 := by nlinarith
  calc min 1 (r / (2 * (Cap + r) ^ 2)) * (u - r) ^ 2
      ≤ (r / (2 * (Cap + r) ^ 2)) * (u - r) ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    _ ≤ (r / (2 * (Cap + r) ^ 2)) * (Cap + r) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = r / 2 := by field_simp [hcr.ne']
    _ ≤ u := hu

def cMid (r c b_cn : ℝ) : ℝ :=
  min (c * min (r / 16) ((5 * r / 256) ^ 2)) (b_cn * (min (r / 16) (5 * r / 256)) ^ 2 / 8)

lemma cMid_pos {r c b_cn : ℝ} (hr : 0 < r) (hc : 0 < c) (hb : 0 < b_cn) :
    0 < cMid r c b_cn := by
  unfold cMid
  refine lt_min ?_ ?_ <;> positivity

lemma mid_avg_lower {r c b_cn u m zi az : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hb : 0 < b_cn)
    (hm1 : r / 8 ≤ m) (hm2 : m ≤ r - 5 / 8 * (r / 16))
    (_hzi : 0 ≤ zi) (haz : 0 ≤ az)
    (hpay : c * Wide.pay r u ≤ zi) (hcn : b_cn * (u - m) ^ 2 ≤ 8 * (zi + az)) :
    cMid r c b_cn ≤ zi + az := by
  by_cases h1 : u ≤ r / 16
  · have hd : min (r / 16) (5 * r / 256) ≤ m - u := by
      have : r / 16 ≤ m - u := by linarith
      exact (min_le_left _ _).trans this
    have hsq : (min (r / 16) (5 * r / 256)) ^ 2 ≤ (u - m) ^ 2 := by
      have hnn : 0 ≤ min (r / 16) (5 * r / 256) := by positivity
      nlinarith
    have h2 : b_cn * (min (r / 16) (5 * r / 256)) ^ 2 ≤ 8 * (zi + az) :=
      (mul_le_mul_of_nonneg_left hsq hb.le).trans hcn
    exact (min_le_right _ _).trans (by linarith)
  · by_cases h2 : r - 5 / 16 * (r / 16) ≤ u
    · have hd : min (r / 16) (5 * r / 256) ≤ u - m := by
        have : 5 * r / 256 ≤ u - m := by linarith
        exact (min_le_right _ _).trans this
      have hsq : (min (r / 16) (5 * r / 256)) ^ 2 ≤ (u - m) ^ 2 := by
        have hnn : 0 ≤ min (r / 16) (5 * r / 256) := by positivity
        nlinarith
      have h3 : b_cn * (min (r / 16) (5 * r / 256)) ^ 2 ≤ 8 * (zi + az) :=
        (mul_le_mul_of_nonneg_left hsq hb.le).trans hcn
      exact (min_le_right _ _).trans (by linarith)
    · push Not at h1 h2
      have hp : min (r / 16) ((5 * r / 256) ^ 2) ≤ Wide.pay r u := by
        unfold Wide.pay
        refine le_min ((min_le_left _ _).trans h1.le) ((min_le_right _ _).trans ?_)
        nlinarith
      have h3 : c * min (r / 16) ((5 * r / 256) ^ 2) ≤ zi :=
        (mul_le_mul_of_nonneg_left hp hc.le).trans hpay
      exact (min_le_left _ _).trans (by linarith)

def cHigh (r c b_cn Cap : ℝ) : ℝ :=
  max (1 / (c * min 1 (r / (2 * (Cap + r) ^ 2)))) (128 / b_cn)

lemma cHigh_pos {r c b_cn Cap : ℝ} (_hr : 0 < r) (_hc : 0 < c) (hb : 0 < b_cn) (_hCap : 0 ≤ Cap) :
    0 < cHigh r c b_cn Cap := by
  unfold cHigh
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

lemma high_avg_dev {r c b_cn Cap u m zi az : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hb : 0 < b_cn) (hCap : 0 ≤ Cap)
    (_hu0 : 0 ≤ u) (huC : u ≤ Cap) (hm : r - 17 / 8 * (r / 16) ≤ m)
    (hzi : 0 ≤ zi) (haz : 0 ≤ az)
    (hpay : c * Wide.pay r u ≤ zi) (hcn : b_cn * (u - m) ^ 2 ≤ 8 * (zi + az)) :
    (u - r) ^ 2 ≤ cHigh r c b_cn Cap * (zi + az) := by
  by_cases hu : r / 2 ≤ u
  · set k := c * min 1 (r / (2 * (Cap + r) ^ 2))
    have hk : 0 < k := by
      unfold k
      refine mul_pos hc (lt_min one_pos ?_)
      positivity
    have hp : k * (u - r) ^ 2 ≤ zi := by
      calc k * (u - r) ^ 2 = c * (min 1 (r / (2 * (Cap + r) ^ 2)) * (u - r) ^ 2) := by ring
        _ ≤ c * Wide.pay r u := mul_le_mul_of_nonneg_left (pay_high_density hr hCap hu huC) hc.le
        _ ≤ zi := hpay
    have h1 : (u - r) ^ 2 ≤ (1 / k) * (zi + az) := by
      rw [one_div_mul_eq_div, le_div_iff₀ hk]
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg hzi haz))
  · push Not at hu
    have hdiff : r / 4 ≤ m - u := by linarith
    have hsq1 : (u - r) ^ 2 ≤ 16 * (u - m) ^ 2 := by nlinarith
    have h1 : (u - r) ^ 2 ≤ (128 / b_cn) * (zi + az) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hzi haz))

lemma low_avg_hi_u {r b_cn Cap u m zi az : ℝ}
    (hr : 0 < r) (hb : 0 < b_cn) (hCap : 0 ≤ Cap)
    (hu : r / 2 < u) (huC : u ≤ Cap) (hm : m < r / 4)
    (hcn : b_cn * (u - m) ^ 2 ≤ 8 * (zi + az)) :
    u ≤ (8 * Cap / (b_cn * (r / 4) ^ 2)) * (zi + az) := by
  have hdiff : r / 4 ≤ u - m := by linarith
  have hsq : (r / 4) ^ 2 ≤ (u - m) ^ 2 := by nlinarith
  have h1 : b_cn * (r / 4) ^ 2 ≤ 8 * (zi + az) :=
    (mul_le_mul_of_nonneg_left hsq hb.le).trans hcn
  have hden : 0 < b_cn * (r / 4) ^ 2 := by positivity
  calc u ≤ Cap := huC
    _ = Cap * 1 := (mul_one _).symm
    _ ≤ Cap * ((8 * (zi + az)) / (b_cn * (r / 4) ^ 2)) :=
      mul_le_mul_of_nonneg_left ((one_le_div hden).mpr h1) hCap
    _ = (8 * Cap / (b_cn * (r / 4) ^ 2)) * (zi + az) := by ring

end QuantumVDW.Walls
