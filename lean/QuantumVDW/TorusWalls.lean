module

public import QuantumVDW.TorusBoundary
public import QuantumVDW.GridProof
public import QuantumVDW.AnimalProof
public import QuantumVDW.Measurement

/-!
# Discrete torus walls, hidden hulls, domain partition, influence, and isoperimetry
## version 0.10 — 20261226. Periodic lift to `ℤ^d` reuses `GridProof.domainTypes` and `AnimalProof.animalCount` directly, and a direct coordinate-walk count proves the discrete torus isoperimetric inequality.
-/

@[expose] public section
open Set
noncomputable section

namespace QuantumVDW.TwoPhase
open Torus

variable {d ν : ℕ}

/-! ## Torus distance and neighbors -/

/-- Lee (torus) distance on `ZMod ν`. -/
def torCoord [NeZero ν] (a : ZMod ν) : ℕ := min a.val (ν - a.val)

lemma torCoord_zero [NeZero ν] : torCoord (0 : ZMod ν) = 0 := by
  simp [torCoord]

lemma torCoord_eq_zero [NeZero ν] {a : ZMod ν} : torCoord a = 0 ↔ a = 0 := by
  unfold torCoord
  constructor
  · intro h
    have hlt := a.val_lt
    have hv : a.val = 0 := by omega
    exact (ZMod.val_eq_zero a).mp hv
  · rintro rfl; simp

lemma torCoord_neg [NeZero ν] (a : ZMod ν) : torCoord (-a) = torCoord a := by
  by_cases ha : a = 0
  · simp [ha, torCoord]
  · have hpos : 0 < a.val := Nat.pos_of_ne_zero fun h => ha ((ZMod.val_eq_zero a).mp h)
    have hlt := a.val_lt
    have hneg : (-a).val = ν - a.val := by
      rw [ZMod.neg_val, if_neg ha]
    unfold torCoord
    rw [hneg, Nat.sub_sub_self hlt.le, min_comm]

lemma torCoord_add [NeZero ν] (a b : ZMod ν) :
    torCoord (a + b) ≤ torCoord a + torCoord b := by
  have ha := a.val_lt
  have hb := b.val_lt
  have hab : (a + b).val = (a.val + b.val) % ν := ZMod.val_add a b
  unfold torCoord
  rw [hab]
  by_cases hsum : a.val + b.val < ν
  · rw [Nat.mod_eq_of_lt hsum]
    omega
  · have hmod : (a.val + b.val) % ν = a.val + b.val - ν := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    omega

/-- `ℓ∞` distance on the discrete torus `Block d ν = Fin d → ZMod ν`. -/
def torDist [NeZero ν] (b c : Block d ν) : ℕ :=
  Finset.univ.sup fun i => torCoord (b i - c i)

lemma torDist_le_iff [NeZero ν] {b c : Block d ν} {k : ℕ} :
    torDist b c ≤ k ↔ ∀ i, torCoord (b i - c i) ≤ k := by
  simp [torDist]

lemma torDist_self [NeZero ν] (b : Block d ν) : torDist b b = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [torDist_le_iff]
  intro i
  simp [torCoord_zero]

lemma torDist_eq_zero [NeZero ν] {b c : Block d ν} : torDist b c = 0 ↔ b = c := by
  constructor
  · intro h
    funext i
    have hi : torCoord (b i - c i) = 0 :=
      Nat.eq_zero_of_le_zero (torDist_le_iff.mp h.le i)
    exact sub_eq_zero.mp (torCoord_eq_zero.mp hi)
  · rintro rfl; exact torDist_self b

lemma torDist_symm [NeZero ν] (b c : Block d ν) : torDist b c = torDist c b := by
  unfold torDist
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [← neg_sub, torCoord_neg]

lemma torDist_triangle [NeZero ν] (a b c : Block d ν) :
    torDist a c ≤ torDist a b + torDist b c := by
  rw [torDist_le_iff]
  intro i
  have h1 : a i - c i = (a i - b i) + (b i - c i) := by ring
  rw [h1]
  exact (torCoord_add _ _).trans (Nat.add_le_add
    (Finset.le_sup (f := fun j => torCoord (a j - b j)) (Finset.mem_univ i))
    (Finset.le_sup (f := fun j => torCoord (b j - c j)) (Finset.mem_univ i)))

lemma torDist_add_right [NeZero ν] (a b s : Block d ν) :
    torDist (a + s) (b + s) = torDist a b := by
  unfold torDist
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

/-- Neighbors on the discrete torus: distinct blocks at `ℓ∞` distance `1`. -/
def TorNb [NeZero ν] (b c : Block d ν) : Prop := b ≠ c ∧ torDist b c ≤ 1

lemma TorNb.symm [NeZero ν] {b c : Block d ν} (h : TorNb b c) : TorNb c b :=
  ⟨h.1.symm, by rw [torDist_symm]; exact h.2⟩

/-! ## Discrete torus isoperimetric inequality -/

/-- Walking along coordinate `k` from a point in `A` to a point outside `A` hits `Γ`. -/
lemma line_hits_boundary [NeZero ν] {A Γ : Finset (Block d ν)}
    (hbd : ∀ b ∈ A, ∀ i : Fin d, along b i 1 ∉ A → along b i 1 ∈ Γ)
    {z w : Block d ν} (hz : z ∈ A) (hw : w ∉ A) {k : Fin d}
    (hsame : ∀ j, j ≠ k → w j = z j) :
    ∃ g ∈ Γ, Function.update g k 0 = Function.update z k 0 := by
  let t : ℕ := (w k - z k).val
  have hend : along z k t = w := by
    funext j
    by_cases hjk : j = k
    · subst hjk
      simp only [along, Function.update_self, t, ZMod.natCast_zmod_val, add_sub_cancel]
    · simp only [along, Function.update_of_ne hjk, (hsame j hjk).symm]
  have hnot : along z k t ∉ A := by rwa [hend]
  have hex : ∃ m < t, along z k m ∈ A ∧ along z k (m + 1) ∉ A := by
    by_contra! hall
    have hall' : ∀ m ≤ t, along z k m ∈ A := by
      intro m hm
      induction m with
      | zero => simpa [along_zero] using hz
      | succ m ih => exact hall m (by omega) (ih (by omega))
    exact hnot (hall' t le_rfl)
  obtain ⟨m, _, hm1, hm2⟩ := hex
  have hg : along (along z k m) k 1 ∈ Γ := by
    rw [along_succ] at hm2
    exact hbd _ hm1 k hm2
  refine ⟨along (along z k m) k 1, hg, ?_⟩
  funext j
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [along, Function.update_of_ne hjk]

/-- Elementary discrete torus isoperimetric inequality:
`|A| * |Aᶜ| ≤ d * |Γ| * ν ^ (d + 1)`. Works for all `d` and all `ν ≥ 1`. -/
theorem torus_isoperimetry [NeZero ν] (A Γ : Finset (Block d ν))
    (hbd : ∀ b ∈ A, ∀ i : Fin d, along b i 1 ∉ A → along b i 1 ∈ Γ) :
    A.card * (Finset.univ \ A).card ≤ d * Γ.card * ν ^ (d + 1) := by
  classical
  let walkPt : Block d ν → Block d ν → ℕ → Block d ν := fun x y m i =>
    if i.val < m then y i else x i
  have hwalk0 (x y : Block d ν) : walkPt x y 0 = x := by
    funext i; simp [walkPt]
  have hwalkd (x y : Block d ν) : walkPt x y d = y := by
    funext i; simp [walkPt, i.isLt]
  -- Every (x, y) ∈ A × (univ \ A) transitions at some coordinate k
  let S (k : Fin d) : Finset (Block d ν × Block d ν) :=
    (A ×ˢ (Finset.univ \ A)).filter fun p =>
      walkPt p.1 p.2 k.val ∈ A ∧ walkPt p.1 p.2 (k.val + 1) ∉ A
  have hcover : A ×ˢ (Finset.univ \ A) ⊆ Finset.univ.biUnion S := by
    intro p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    have hy' : p.2 ∉ A := (Finset.mem_sdiff.mp hy).2
    have hex : ∃ m < d, walkPt p.1 p.2 m ∈ A ∧ walkPt p.1 p.2 (m + 1) ∉ A := by
      by_contra! hall
      have hall' : ∀ m ≤ d, walkPt p.1 p.2 m ∈ A := by
        intro m hm
        induction m with
        | zero => rwa [hwalk0]
        | succ m ih => exact hall m (by omega) (ih (by omega))
      exact hy' (by rw [← hwalkd p.1 p.2]; exact hall' d le_rfl)
    obtain ⟨m, hm, h1, h2⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨⟨m, hm⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, h1, h2⟩⟩
  -- For each k, project S k to Γ.image (update · k 0), with fiber size ≤ ν ^ (d + 1)
  have hSk (k : Fin d) : (S k).card ≤ Γ.card * ν ^ (d + 1) := by
    let projK : Block d ν × Block d ν → Block d ν := fun p =>
      Function.update (walkPt p.1 p.2 k.val) k 0
    let img : Finset (Block d ν) := Γ.image fun g => Function.update g k 0
    have hmaps : ∀ p ∈ S k, projK p ∈ img := by
      intro p hp
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hp
      have hsame : ∀ j, j ≠ k → walkPt p.1 p.2 (k.val + 1) j = walkPt p.1 p.2 k.val j := by
        intro j hjk
        simp only [walkPt]
        have hne : j.val ≠ k.val := fun h => hjk (Fin.ext h)
        by_cases hlt : j.val < k.val
        · rw [if_pos (by omega), if_pos hlt]
        · rw [if_neg (by omega), if_neg hlt]
      obtain ⟨g, hg, heq⟩ := line_hits_boundary hbd h1 h2 hsame
      exact Finset.mem_image.mpr ⟨g, hg, heq⟩
    have hfiber (q : Block d ν) :
        ((S k).filter fun p => projK p = q).card ≤ ν ^ (d + 1) := by
      -- Parametrize every p in the fiber by (z : Block d ν, t : ZMod ν)
      let f : Block d ν × ZMod ν → Block d ν × Block d ν := fun ⟨z, t⟩ =>
        (fun i => if i.val < k.val then z i else if i = k then z k else q i,
         fun i => if i.val < k.val then q i else if i = k then t else z i)
      have hsub : ((S k).filter fun p => projK p = q) ⊆ Finset.univ.image f := by
        intro p hp
        have hq := (Finset.mem_filter.mp hp).2
        refine Finset.mem_image.mpr ⟨(fun i => if i.val < k.val then p.1 i else if i = k then p.1 k else p.2 i,
          p.2 k), Finset.mem_univ _, ?_⟩
        ext i
        · simp only [f]
          by_cases hlt : i.val < k.val
          · simp [hlt]
          · by_cases hik : i = k
            · subst hik; simp
            · simp only [hlt, hik, ite_false]
              have hqi := congrFun hq i
              simp only [projK, Function.update_of_ne hik, walkPt, hlt, ite_false] at hqi
              exact hqi.symm
        · simp only [f]
          by_cases hlt : i.val < k.val
          · simp only [hlt, ite_true]
            have hne : i ≠ k := fun h => by subst h; omega
            have hqi := congrFun hq i
            simp only [projK, Function.update_of_ne hne, walkPt, hlt, ite_true] at hqi
            exact hqi.symm
          · by_cases hik : i = k
            · subst hik; simp
            · simp [hlt, hik]
      calc ((S k).filter fun p => projK p = q).card
          ≤ (Finset.univ.image f).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Block d ν × ZMod ν)).card := Finset.card_image_le
        _ = ν ^ (d + 1) := by
            simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_pi, ZMod.card,
              Finset.prod_const, Finset.card_fin, pow_succ]
            rw [Fintype.card_fin]
    calc (S k).card
        = ∑ q ∈ img, ((S k).filter fun p => projK p = q).card := by
          rw [← Finset.card_biUnion (fun q₁ _ q₂ _ hne => Finset.disjoint_filter.mpr fun _ _ h1 h2 =>
            hne (h1.symm.trans h2))]
          congr 1
          ext p
          simp only [Finset.mem_biUnion, Finset.mem_filter]
          exact ⟨fun hp => ⟨projK p, hmaps p hp, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
      _ ≤ ∑ _q ∈ img, ν ^ (d + 1) := Finset.sum_le_sum fun q _ => hfiber q
      _ = img.card * ν ^ (d + 1) := by simp
      _ ≤ Γ.card * ν ^ (d + 1) := Nat.mul_le_mul_right _ Finset.card_image_le
  calc A.card * (Finset.univ \ A).card
      = (A ×ˢ (Finset.univ \ A)).card := (Finset.card_product _ _).symm
    _ ≤ (Finset.univ.biUnion S).card := Finset.card_le_card hcover
    _ ≤ ∑ k : Fin d, (S k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin d, Γ.card * ν ^ (d + 1) := Finset.sum_le_sum fun k _ => hSk k
    _ = d * Γ.card * ν ^ (d + 1) := by simp [mul_assoc]

/-! ## Periodic lift to `ℤ^d` and domain types via `GridProof.domainTypes` -/

/-- Canonical projection from `ℤ^d` to the discrete torus `Block d ν`. -/
def torProj (ν : ℕ) (s : Site d) : Block d ν := fun i => (s i : ZMod ν)

/-- Canonical lift from `Block d ν` to `[0, ν)^d ⊂ ℤ^d`. -/
def torLift [NeZero ν] (b : Block d ν) : Site d := fun i => ((b i).val : ℤ)

lemma torProj_torLift [NeZero ν] (b : Block d ν) : torProj ν (torLift b) = b := by
  funext i
  simp [torProj, torLift]

lemma torProj_add (ν : ℕ) (s t : Site d) :
    torProj ν (s + t) = torProj ν s + torProj ν t := by
  funext i; simp [torProj]

lemma torProj_shift (ν : ℕ) (s k : Site d) :
    torProj ν (s + fun i => (ν : ℤ) * k i) = torProj ν s := by
  funext i
  simp [torProj, ZMod.natCast_self]

lemma torCoord_intCast [NeZero ν] (z : ℤ) : torCoord (z : ZMod ν) ≤ z.natAbs := by
  have hν : 0 < ν := NeZero.pos ν
  have hpos : ∀ m : ℕ, torCoord ((m : ℤ) : ZMod ν) ≤ m := fun m => by
    unfold torCoord
    refine (min_le_left _ _).trans ?_
    rw [Int.cast_natCast, ZMod.val_natCast]
    exact Nat.mod_le m ν
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    exact hpos z.natAbs
  · have hneg : torCoord (z : ZMod ν) = torCoord ((-z : ℤ) : ZMod ν) := by
      rw [Int.cast_neg, torCoord_neg]
    rw [hneg]
    have hmz : -z = (z.natAbs : ℤ) := by omega
    rw [hmz]
    exact hpos z.natAbs

lemma torDist_proj_le [NeZero ν] (s t : Site d) :
    torDist (torProj ν s) (torProj ν t) ≤ Finset.univ.sup fun i => (s i - t i).natAbs := by
  rw [torDist_le_iff]
  intro i
  have hsub : torProj ν s i - torProj ν t i = ((s i - t i : ℤ) : ZMod ν) := by
    simp [torProj]
  rw [hsub]
  exact (torCoord_intCast (s i - t i)).trans
    (Finset.le_sup (f := fun j => (s j - t j).natAbs) (Finset.mem_univ i))

/-- Lift any torus step to an `ℓ∞`-minimal `ℤ^d` step. -/
lemma exists_lift_dist [NeZero ν] (s : Site d) (c : Block d ν) :
    ∃ t : Site d, torProj ν t = c ∧ ∀ i, (t i - s i).natAbs = torCoord (c i - torProj ν s i) := by
  have h1 : ∀ i : Fin d, ∃ z : ℤ, (z : ZMod ν) = c i - torProj ν s i ∧
      z.natAbs = torCoord (c i - torProj ν s i) := by
    intro i
    set a := c i - torProj ν s i
    have hlt := a.val_lt
    by_cases h : a.val ≤ ν - a.val
    · refine ⟨(a.val : ℤ), by simp, ?_⟩
      unfold torCoord; omega
    · refine ⟨(a.val : ℤ) - (ν : ℤ), ?_, ?_⟩
      · simp [ZMod.natCast_self]
      · unfold torCoord; omega
  choose z hz1 hz2 using h1
  refine ⟨fun i => s i + z i, ?_, fun i => by simpa using hz2 i⟩
  funext i
  simp [torProj, hz1 i]

/-- Site-level type `t_b ∈ {0, 1, 2}` from a torus 3-labeling `lbl : Block d ν → Fin 3`:
`1` if all sites within `ℓ∞`-distance `R` have label `0` (thin),
`2` if all sites within `ℓ∞`-distance `R` have label `1` (dense),
`0` otherwise (wall). -/
def siteType [NeZero ν] (lbl : Block d ν → Fin 3) (R : ℕ) (s : Site d) : ℕ :=
  if ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl b = 0 then 1
  else if ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl b = 1 then 2
  else 0

lemma siteType_eq_of_proj [NeZero ν] (lbl : Block d ν → Fin 3) (R : ℕ) {s t : Site d}
    (h : torProj ν s = torProj ν t) : siteType lbl R s = siteType lbl R t := by
  simp [siteType, h]

lemma siteType_nb [NeZero ν] (lbl : Block d ν → Fin 3) {R : ℕ} (hR : 1 ≤ R)
    {s t : Site d} (hnb : Nb s t) (hs : siteType lbl R s ≠ 0) (ht : siteType lbl R t ≠ 0) :
    siteType lbl R s = siteType lbl R t := by
  have hdist : torDist (torProj ν s) (torProj ν t) ≤ 1 := by
    refine (torDist_proj_le s t).trans (Finset.sup_le fun i _ => ?_)
    have := abs_le.mp (hnb.2 i)
    omega
  have h0_le : torDist (torProj ν s) (torProj ν t) ≤ R := hdist.trans hR
  unfold siteType at hs ht ⊢
  by_cases h1 : ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl b = 0
  · rw [if_pos h1] at hs ⊢
    by_cases h2 : ∀ b : Block d ν, torDist b (torProj ν t) ≤ R → lbl b = 0
    · rw [if_pos h2]
    · by_cases h3 : ∀ b : Block d ν, torDist b (torProj ν t) ≤ R → lbl b = 1
      · exfalso
        have he1 := h1 (torProj ν s) (by rw [torDist_self]; exact Nat.zero_le R)
        have he2 := h3 (torProj ν s) h0_le
        rw [he1] at he2; exact absurd he2 (by decide)
      · rw [if_neg h2, if_neg h3] at ht; exact absurd rfl ht
  · rw [if_neg h1] at hs ⊢
    by_cases h2 : ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl b = 1
    · rw [if_pos h2] at hs ⊢
      by_cases h3 : ∀ b : Block d ν, torDist b (torProj ν t) ≤ R → lbl b = 0
      · exfalso
        have he1 := h3 (torProj ν s) h0_le
        have he2 := h2 (torProj ν s) (by rw [torDist_self]; exact Nat.zero_le R)
        rw [he1] at he2; exact absurd he2 (by decide)
      · by_cases h4 : ∀ b : Block d ν, torDist b (torProj ν t) ≤ R → lbl b = 1
        · rw [if_neg h3, if_pos h4]
        · rw [if_neg h3, if_neg h4] at ht; exact absurd rfl ht
    · rw [if_neg h2] at hs; exact absurd rfl hs

/-- Hidden shape predicate on `ℤ^d`: finite connected sets of `ℓ∞`-diameter at most `N`. -/
def SmallShape (d N : ℕ) : Set (Set (Site d)) :=
  {w | w.Finite ∧ ∀ x ∈ w, ∀ y ∈ w, ∀ i, (x i - y i).natAbs ≤ N}

lemma smallShape_fin (Z : Set (Site d)) (N : ℕ) (b : Site d) :
    {w | IsComp Z w ∧ w.Finite ∧ w ∈ SmallShape d N ∧ b ∈ hull w}.Finite := by
  let B : Set (Site d) := Set.Icc (fun i => b i - (N : ℤ)) (fun i => b i + (N : ℤ))
  have hBfin : B.Finite := Set.finite_Icc _ _
  have hsub : {w | IsComp Z w ∧ w.Finite ∧ w ∈ SmallShape d N ∧ b ∈ hull w} ⊆ 𝒫 B := by
    rintro w ⟨hw, hfin, ⟨_, hdiam⟩, hbh⟩ x hxw
    have hbox : w ⊆ Set.Icc (fun i => x i - (N : ℤ)) (fun i => x i + (N : ℤ)) := by
      intro y hyw
      refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      · have := hdiam x hxw y hyw i; dsimp only; omega
    have hb_in := hull_sub_Icc hbox hbh
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hb_in.2 i; dsimp only at this ⊢; omega
    · have := hb_in.1 i; dsimp only at this ⊢; omega
  exact hBfin.powerset.subset hsub

/-- Periodic shift preserves `IsComp`, `hull`, `SmallShape`, and `hidden`. -/
lemma shift_bij (k : Site d) :
    Function.Bijective (fun s : Site d => s + k) :=
  ⟨fun _ _ h => add_right_cancel h, fun s => ⟨s - k, sub_add_cancel s k⟩⟩

lemma nb_shift (k : Site d) {x y : Site d} : Nb (x + k) (y + k) ↔ Nb x y := by
  simp [Nb, add_sub_add_right_eq_sub]

lemma conn_shift {A : Set (Site d)} (k : Site d)
    (hA : ∀ s, s + k ∈ A ↔ s ∈ A) {x y : Site d} :
    Conn A (x + k) (y + k) ↔ Conn A x y := by
  constructor
  · rintro ⟨hx, hp⟩
    refine ⟨(hA x).mp hx, ?_⟩
    have hmap : ∀ u v, Relation.ReflTransGen (fun a b => Nb a b ∧ b ∈ A) u v →
        Relation.ReflTransGen (fun a b => Nb a b ∧ b ∈ A) (u - k) (v - k) := by
      intro u v h
      induction h with
      | refl => exact .refl
      | tail _ hstep ih =>
        refine ih.tail ⟨?_, ?_⟩
        · have := hstep.1
          simpa [sub_eq_add_neg] using (nb_shift (-k)).mpr this
        · exact (hA _).mp (by simpa using hstep.2)
    simpa using hmap _ _ hp
  · rintro ⟨hx, hp⟩
    refine ⟨(hA x).mpr hx, ?_⟩
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ⟨(nb_shift k).mpr hstep.1, (hA _).mpr hstep.2⟩

lemma hull_shift (w : Set (Site d)) (k : Site d) (x : Site d) :
    x + k ∈ hull ((fun s => s + k) '' w) ↔ x ∈ hull w := by
  have h1 : x + k ∈ (fun s => s + k) '' w ↔ x ∈ w :=
    ⟨fun ⟨s, hs, h⟩ => by have := add_right_cancel h; rwa [← this],
     fun hx => ⟨x, hx, rfl⟩⟩
  have hcompl : ∀ s, s + k ∈ ((fun t => t + k) '' w)ᶜ ↔ s ∈ wᶜ := by
    intro s
    simp only [mem_compl_iff]
    constructor
    · intro h hs; exact h ⟨s, hs, rfl⟩
    · rintro h ⟨t, ht, heq⟩; exact h (by rwa [← add_right_cancel heq])
  have hconn_eq : ∀ u v, Conn ((fun t => t + k) '' w)ᶜ (u + k) (v + k) ↔ Conn wᶜ u v := by
    intro u v
    constructor
    · rintro ⟨hu, hp⟩
      refine ⟨(hcompl u).mp hu, ?_⟩
      have hmap : ∀ a b, Relation.ReflTransGen (fun p q => Nb p q ∧ q ∈ ((fun t => t + k) '' w)ᶜ) a b →
          Relation.ReflTransGen (fun p q => Nb p q ∧ q ∈ wᶜ) (a - k) (b - k) := by
        intro a b h
        induction h with
        | refl => exact .refl
        | tail _ hstep ih =>
          refine ih.tail ⟨by simpa [sub_eq_add_neg] using (nb_shift (-k)).mpr hstep.1,
            (hcompl _).mp (by simpa using hstep.2)⟩
      simpa using hmap _ _ hp
    · rintro ⟨hu, hp⟩
      refine ⟨(hcompl u).mpr hu, ?_⟩
      induction hp with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail ⟨(nb_shift k).mpr hstep.1, (hcompl _).mpr hstep.2⟩
  have h2 : {b' | Conn ((fun s => s + k) '' w)ᶜ (x + k) b'} =
      (fun s => s + k) '' {b' | Conn wᶜ x b'} := by
    ext z
    simp only [mem_ofPred_eq, mem_image]
    constructor
    · intro hz
      refine ⟨z - k, (hconn_eq x (z - k)).mp (by simpa using hz), sub_add_cancel z k⟩
    · rintro ⟨s, hs, rfl⟩
      exact (hconn_eq x s).mpr hs
  unfold hull
  simp only [mem_union, mem_ofPred_eq, h1, h2]
  exact or_congr_right ⟨fun hf => hf.of_finite_image (fun _ _ _ _ h => add_right_cancel h),
    fun hf => hf.image _⟩

lemma hidden_shift {Z : Set (Site d)} (N : ℕ) (k : Site d)
    (hZ : ∀ s, s + k ∈ Z ↔ s ∈ Z) (x : Site d) :
    x + k ∈ hidden Z (SmallShape d N) ↔ x ∈ hidden Z (SmallShape d N) := by
  have hfwd : ∀ (k' : Site d), (∀ s, s + k' ∈ Z ↔ s ∈ Z) → ∀ y,
      y ∈ hidden Z (SmallShape d N) → y + k' ∈ hidden Z (SmallShape d N) := by
    rintro k' hZ' y ⟨w, ⟨b, hb, hweq⟩, hfin, ⟨_, hdiam⟩, hyh⟩
    refine ⟨(fun s => s + k') '' w, ?_, hfin.image _, ⟨hfin.image _, ?_⟩, (hull_shift w k' y).mpr hyh⟩
    · refine ⟨b + k', (hZ' b).mpr hb, ?_⟩
      ext z
      simp only [mem_image, mem_ofPred_eq, hweq]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact (conn_shift k' hZ').mpr hs
      · intro hz; exact ⟨z - k', (conn_shift k' hZ').mp (by simpa using hz), sub_add_cancel z k'⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ i
      simpa [add_sub_add_right_eq_sub] using hdiam u hu v hv i
  refine ⟨fun h => ?_, hfwd k hZ x⟩
  have hZneg : ∀ s, s + (-k) ∈ Z ↔ s ∈ Z := fun s => by
    have := (hZ (s + -k)).symm
    simpa using this
  simpa using hfwd (-k) hZneg (x + k) h

/-- The visible wall set `Γ` on `Block d ν` and the hidden set `H` on `Block d ν`. -/
def torVisWall [NeZero ν] (lbl : Block d ν → Fin 3) (R N : ℕ) : Finset (Block d ν) := by
  classical
  exact Finset.univ.filter fun b =>
    siteType lbl R (torLift b) = 0 ∧
      torLift b ∉ hidden {s | siteType lbl R s = 0} (SmallShape d N)

def torHidden [NeZero ν] (lbl : Block d ν → Fin 3) (R N : ℕ) : Finset (Block d ν) := by
  classical
  exact Finset.univ.filter fun b =>
    torLift b ∈ hidden {s | siteType lbl R s = 0} (SmallShape d N)

lemma mem_torVisWall_iff [NeZero ν] (lbl : Block d ν → Fin 3) (R N : ℕ) (s : Site d) :
    torProj ν s ∈ torVisWall lbl R N ↔
      s ∈ {x | siteType lbl R x = 0} \ hidden {x | siteType lbl R x = 0} (SmallShape d N) := by
  classical
  have hshift : ∃ k : Site d, s = torLift (torProj ν s) + fun i => (ν : ℤ) * k i := by
    have h1 : ∀ i : Fin d, ∃ q : ℤ, s i = ((torProj ν s i).val : ℤ) + (ν : ℤ) * q := by
      intro i
      have hdiv : ((ν : ℤ) ∣ s i - ((torProj ν s i).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp [torProj]
      obtain ⟨q, hq⟩ := hdiv
      exact ⟨q, by linarith⟩
    choose q hq using h1
    exact ⟨q, funext fun i => by simpa [torLift] using hq i⟩
  obtain ⟨k, hk⟩ := hshift
  set sh : Site d := fun i => (ν : ℤ) * k i
  have hZ : ∀ u, u + sh ∈ {x | siteType lbl R x = 0} ↔ u ∈ {x | siteType lbl R x = 0} := fun u => by
    change siteType lbl R (u + sh) = 0 ↔ siteType lbl R u = 0
    rw [siteType_eq_of_proj lbl R (torProj_shift ν u k)]
  simp only [torVisWall, Finset.mem_filter, Finset.mem_univ, true_and, mem_diff, mem_ofPred_eq]
  conv_rhs => rw [hk]
  have h1 : siteType lbl R (torLift (torProj ν s) + sh) = siteType lbl R (torLift (torProj ν s)) :=
    siteType_eq_of_proj lbl R (torProj_shift ν _ k)
  rw [h1, hidden_shift N sh hZ]

lemma mem_torHidden_iff [NeZero ν] (lbl : Block d ν → Fin 3) (R N : ℕ) (s : Site d) :
    torProj ν s ∈ torHidden lbl R N ↔
      s ∈ hidden {x | siteType lbl R x = 0} (SmallShape d N) := by
  classical
  have hshift : ∃ k : Site d, s = torLift (torProj ν s) + fun i => (ν : ℤ) * k i := by
    have h1 : ∀ i : Fin d, ∃ q : ℤ, s i = ((torProj ν s i).val : ℤ) + (ν : ℤ) * q := by
      intro i
      have hdiv : ((ν : ℤ) ∣ s i - ((torProj ν s i).val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simp [torProj]
      obtain ⟨q, hq⟩ := hdiv
      exact ⟨q, by linarith⟩
    choose q hq using h1
    exact ⟨q, funext fun i => by simpa [torLift] using hq i⟩
  obtain ⟨k, hk⟩ := hshift
  set sh : Site d := fun i => (ν : ℤ) * k i
  have hZ : ∀ u, u + sh ∈ {x | siteType lbl R x = 0} ↔ u ∈ {x | siteType lbl R x = 0} := fun u => by
    change siteType lbl R (u + sh) = 0 ↔ siteType lbl R u = 0
    rw [siteType_eq_of_proj lbl R (torProj_shift ν u k)]
  simp only [torHidden, Finset.mem_filter, Finset.mem_univ, true_and]
  conv_rhs => rw [hk]
  exact (hidden_shift N sh hZ (torLift (torProj ν s))).symm

/-- Domain types on `Block d ν` outside `torVisWall`, obtained by descending `GridProof.domainTypes`. -/
theorem tor_domain_types [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3)
    {R : ℕ} (hR : 1 ≤ R) (N : ℕ) :
    Disjoint (torVisWall lbl R N) (torHidden lbl R N) ∧
    ∃ τ : Block d ν → ℕ,
      (∀ b, b ∉ torVisWall lbl R N → τ b = 1 ∨ τ b = 2) ∧
      (∀ b, b ∉ torVisWall lbl R N → b ∉ torHidden lbl R N →
        τ b = siteType lbl R (torLift b)) ∧
      (∀ b c, b ∉ torVisWall lbl R N → c ∉ torVisWall lbl R N → TorNb b c → τ b = τ c) ∧
      (∀ b c, b ∈ torVisWall lbl R N → TorNb b c → c ∉ torHidden lbl R N) := by
  set Z : Set (Site d) := {s | siteType lbl R s = 0}
  set H : Set (Site d) := hidden Z (SmallShape d N)
  set G : Set (Site d) := Z \ H
  obtain ⟨_, hnb_hid, τs, hτ_nz, hτ_agree, hτ_nb, hτ_conn⟩ :=
    domainTypes d hd (siteType lbl R) (SmallShape d N)
      (fun _ _ hnb hs ht => siteType_nb lbl hR hnb hs ht)
      (smallShape_fin Z N)
  have hG_iff : ∀ s, s ∈ G ↔ torProj ν s ∈ torVisWall lbl R N := fun s =>
    (mem_torVisWall_iff lbl R N s).symm
  have hH_iff : ∀ s, s ∈ H ↔ torProj ν s ∈ torHidden lbl R N := fun s =>
    (mem_torHidden_iff lbl R N s).symm
  -- τs takes values only in {1, 2} on Gᶜ and is ν-periodic on Gᶜ
  have hτ_val : ∀ s, s ∉ G → τs s = 1 ∨ τs s = 2 := by
    intro s hs
    obtain ⟨s', hsZ, hsH, hconn⟩ := hτ_conn s hs
    have heq : τs s = τs s' := hconn.eq_of τs fun u v hu hv huv => hτ_nb u v hu hv huv
    rw [heq, hτ_agree s' hsZ hsH]
    have hnz : siteType lbl R s' ≠ 0 := hsZ
    unfold siteType at hnz ⊢
    split_ifs at hnz ⊢ <;> simp_all
  have hτ_per : ∀ s k : Site d, s ∉ G → τs (s + fun i => (ν : ℤ) * k i) = τs s := by
    intro s k hs
    set sh : Site d := fun i => (ν : ℤ) * k i
    have hGsh : ∀ u, u + sh ∈ G ↔ u ∈ G := fun u => by
      rw [hG_iff, hG_iff, torProj_shift]
    have hGc : ∀ u, u + sh ∈ Gᶜ ↔ u ∈ Gᶜ := fun u => not_congr (hGsh u)
    obtain ⟨s', hsZ, hsH, hconn⟩ := hτ_conn s hs
    have hconn' : Conn Gᶜ (s + sh) (s' + sh) := (conn_shift sh hGc).mpr hconn
    have h1 : τs (s + sh) = τs (s' + sh) :=
      hconn'.eq_of τs fun u v hu hv huv => hτ_nb u v hu hv huv
    have h2 : τs s = τs s' :=
      hconn.eq_of τs fun u v hu hv huv => hτ_nb u v hu hv huv
    have hsZ' : s' + sh ∉ Z := fun h => hsZ (by
      change siteType lbl R s' = 0
      rw [← siteType_eq_of_proj lbl R (torProj_shift ν s' k)]; exact h)
    have hsH' : s' + sh ∉ H := by
      rwa [hH_iff, torProj_shift, ← hH_iff]
    rw [h1, h2, hτ_agree _ hsZ' hsH', hτ_agree _ hsZ hsH,
      siteType_eq_of_proj lbl R (torProj_shift ν s' k)]
  refine ⟨Finset.disjoint_left.mpr fun b hb1 hb2 => ?_,
    fun b => τs (torLift b), ?_, ?_, ?_, ?_⟩
  · exact ((mem_torVisWall_iff lbl R N (torLift b)).mp (by rwa [torProj_torLift])).2
      ((mem_torHidden_iff lbl R N (torLift b)).mp (by rwa [torProj_torLift]))
  · intro b hb
    exact hτ_val (torLift b) (by rwa [hG_iff, torProj_torLift])
  · intro b hb hbh
    have h1 : torLift b ∉ G := by rwa [hG_iff, torProj_torLift]
    have h2 : torLift b ∉ H := by rwa [hH_iff, torProj_torLift]
    have h3 : torLift b ∉ Z := fun hz => h1 ⟨hz, h2⟩
    exact hτ_agree (torLift b) h3 h2
  · intro b c hb hc hbc
    obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift b) c
    have hnb : Nb (torLift b) t := by
      refine ⟨fun heq => hbc.1 ?_, fun i => ?_⟩
      · rw [← torProj_torLift b, heq, htproj]
      · have hi := htdist i
        rw [torProj_torLift] at hi
        have hle := torDist_le_iff.mp hbc.2 i
        have hsym : torCoord (c i - b i) = torCoord (b i - c i) := by rw [← neg_sub, torCoord_neg]
        rw [abs_le]; omega
    have ht_notG : t ∉ G := by rwa [hG_iff, htproj]
    have hb_notG : torLift b ∉ G := by rwa [hG_iff, torProj_torLift]
    have hstep := hτ_nb (torLift b) t hb_notG ht_notG hnb
    -- t and torLift c differ by a multiple of ν
    have hshift : ∃ k : Site d, t = torLift c + fun i => (ν : ℤ) * k i := by
      have h1 : ∀ i : Fin d, ∃ q : ℤ, t i = ((c i).val : ℤ) + (ν : ℤ) * q := by
        intro i
        have hdiv : ((ν : ℤ) ∣ t i - ((c i).val : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          have := congrFun htproj i
          simp only [torProj] at this
          simp [this]
        obtain ⟨q, hq⟩ := hdiv
        exact ⟨q, by linarith⟩
      choose q hq using h1
      exact ⟨q, funext hq⟩
    obtain ⟨k, hk⟩ := hshift
    dsimp only
    rw [hstep, hk, hτ_per (torLift c) k (by rwa [hG_iff, torProj_torLift])]
  · intro b c hb hbc hcH
    obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift b) c
    have hnb : Nb (torLift b) t := by
      refine ⟨fun heq => hbc.1 ?_, fun i => ?_⟩
      · rw [← torProj_torLift b, heq, htproj]
      · have hi := htdist i
        rw [torProj_torLift] at hi
        have hle := torDist_le_iff.mp hbc.2 i
        have hsym : torCoord (c i - b i) = torCoord (b i - c i) := by rw [← neg_sub, torCoord_neg]
        rw [abs_le]; omega
    have hbG : torLift b ∈ G := by rwa [hG_iff, torProj_torLift]
    have htH : t ∈ H := by rwa [hH_iff, htproj]
    exact hnb_hid (torLift b) t hbG hnb htH

/-- Canonical domain type `torType` (1 for thin, 2 for dense, 0 on `torVisWall`). -/
def torType [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3) {R : ℕ} (hR : 1 ≤ R) (N : ℕ)
    (b : Block d ν) : ℕ :=
  if b ∈ torVisWall lbl R N then 0
  else (tor_domain_types hd lbl hR N).2.choose b

lemma torType_eq_choose [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3) {R : ℕ} (hR : 1 ≤ R)
    (N : ℕ) {b : Block d ν} (hb : b ∉ torVisWall lbl R N) :
    torType hd lbl hR N b = (tor_domain_types hd lbl hR N).2.choose b := if_neg hb

/-- Distance from `b` to `Γᶜ` on `Block d ν` (returns `ν + 1` if `Γ = univ`). -/
def wallDepth [NeZero ν] (Γ : Finset (Block d ν)) (b : Block d ν) : ℕ :=
  if h : (Finset.univ \ Γ).Nonempty then
    (Finset.univ \ Γ).inf' h fun c => torDist b c
  else ν + 1

lemma wallDepth_eq_zero [NeZero ν] {Γ : Finset (Block d ν)} {b : Block d ν} (hb : b ∉ Γ) :
    wallDepth Γ b = 0 := by
  have hne : (Finset.univ \ Γ).Nonempty := ⟨b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩⟩
  rw [wallDepth, dif_pos hne]
  exact Nat.eq_zero_of_le_zero ((Finset.inf'_le _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩)).trans_eq (torDist_self b))

lemma wallDepth_lip [NeZero ν] (Γ : Finset (Block d ν)) (b c : Block d ν) :
    wallDepth Γ b ≤ wallDepth Γ c + torDist b c := by
  by_cases hne : (Finset.univ \ Γ).Nonempty
  · rw [wallDepth, dif_pos hne, wallDepth, dif_pos hne]
    obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_inf' hne fun x => torDist c x
    rw [ha_eq]
    exact (Finset.inf'_le (f := fun x => torDist b x) ha).trans
      (by rw [add_comm]; exact torDist_triangle b c a)
  · simp [wallDepth, hne]

/-- The 3-set partition `Π = (Â_0, Â_1, Â_2)` of `Block d ν` at cut depth `cutD = j * D0`
(with `cutD + D0 ≤ R`): `Â_1` gets `A_1` plus wall blocks within `cutD` of `A_1`,
`Â_2` gets `A_2` plus wall blocks within `cutD` of `A_2`, and `Â_0` gets the rest. -/
structure TorPartition (d ν : ℕ) where
  A0 : Finset (Block d ν)
  A1 : Finset (Block d ν)
  A2 : Finset (Block d ν)
  deriving DecidableEq

instance [NeZero ν] : Fintype (TorPartition d ν) :=
  Fintype.ofEquiv (Finset (Block d ν) × Finset (Block d ν) × Finset (Block d ν))
    { toFun := fun ⟨a, b, c⟩ => ⟨a, b, c⟩
      invFun := fun p => ⟨p.A0, p.A1, p.A2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

def buildPartition [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3) {R : ℕ} (hR : 1 ≤ R)
    (N cutD : ℕ) : TorPartition d ν :=
  let Γ := torVisWall lbl R N
  let τ := torType hd lbl hR N
  let A1 := Finset.univ.filter fun b =>
    (b ∉ Γ ∧ τ b = 1) ∨ (b ∈ Γ ∧ wallDepth Γ b ≤ cutD ∧ ∃ c ∉ Γ, τ c = 1 ∧ torDist b c ≤ R)
  let A2 := Finset.univ.filter fun b =>
    (b ∉ Γ ∧ τ b = 2) ∨ (b ∈ Γ ∧ wallDepth Γ b ≤ cutD ∧ ∃ c ∉ Γ, τ c = 2 ∧ torDist b c ≤ R)
  let A0 := Finset.univ \ (A1 ∪ A2)
  ⟨A0, A1, A2⟩

/-- **Lemma 3.6(b) & 3.10(a)**: `A_1` and `A_2` are separated by `> 2R`,
and `Â_1`, `Â_2` are separated by `> D0` whenever `cutD + D0 ≤ R`. -/
lemma domains_apart [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3) {R : ℕ} (hR : 1 ≤ R)
    (N : ℕ) {b₁ b₂ : Block d ν}
    (hb1 : b₁ ∉ torVisWall lbl R N) (ht1 : torType hd lbl hR N b₁ = 1)
    (hb2 : b₂ ∉ torVisWall lbl R N) (ht2 : torType hd lbl hR N b₂ = 2) :
    2 * R < torDist b₁ b₂ := by
  -- Every block in A1 has a shortest torus path to A2; find consecutive blocks crossing Γ
  have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
  -- Actually even simpler: walk along a geodesic from b₁ to b₂ on Block d ν!
  have hgeo : ∀ (k : ℕ) (x y : Block d ν), torDist x y = k →
      x ∉ torVisWall lbl R N → torType hd lbl hR N x = 1 →
      y ∉ torVisWall lbl R N → torType hd lbl hR N y = 2 → 2 * R < k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x y hxy hx htx hy hty
      by_cases hle : k ≤ 2 * R
      · exfalso
        -- Step one unit along geodesic from x toward y
        have hne : x ≠ y := by rintro rfl; omega
        have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 => hne (torDist_eq_zero.mp (hxy.trans h0))
        obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift x) y
        let step : Site d := fun i =>
          if torLift x i < t i then torLift x i + 1
          else if t i < torLift x i then torLift x i - 1
          else torLift x i
        let x1 : Block d ν := torProj ν step
        have hx_nb : TorNb x x1 := by
          have h1 : torDist x x1 ≤ 1 := by
            rw [← torProj_torLift x]
            refine (torDist_proj_le _ _).trans (Finset.sup_le fun i _ => ?_)
            simp only [step]; split_ifs <;> omega
          refine ⟨fun heq => ?_, h1⟩
          -- If x1 = x, then since torDist ≤ 1 and step ≠ torLift x when x ≠ y:
          have hstep_ne : step ≠ torLift x := by
            intro hst
            apply hne
            rw [← torProj_torLift x, ← htproj]
            congr 1; funext i
            have hi := congrFun hst i
            simp only [step] at hi
            split_ifs at hi <;> omega
          -- Since |step i - torLift x i| ≤ 1 and torProj ν step = torProj ν (torLift x),
          -- ν must divide 1, impossible if ν ≥ 2; if ν = 1 then x = y!
          have hν2 : 2 ≤ ν := by
            by_contra! hlt
            have hν1 : ν = 1 := by have := NeZero.pos ν; omega
            subst hν1
            apply hne; funext i; exact Subsingleton.elim (x i) (y i)
          apply hstep_ne; funext i
          have heqi := congrFun heq i
          rw [← torProj_torLift x] at heqi
          have hdiv : ((ν : ℤ) ∣ step i - torLift x i) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simp only [torProj] at heqi
            simp [x1, torProj, heqi]
          have hbd : (step i - torLift x i).natAbs ≤ 1 := by
            simp only [step]; split_ifs <;> omega
          have h0 : step i - torLift x i = 0 := by
            rcases hdiv with ⟨q, hq⟩
            have h1 : -1 ≤ step i - torLift x i ∧ step i - torLift x i ≤ 1 := by omega
            have hq0 : q = 0 := by
              by_contra hne0
              rcases lt_or_gt_of_ne hne0 with hlt | hgt
              · have : (ν : ℤ) * q ≤ -2 := by nlinarith
                linarith
              · have : (ν : ℤ) * q ≥ 2 := by nlinarith
                linarith
            rw [hq0, mul_zero] at hq; exact hq
          linarith
        have hstep_y : torDist x1 y ≤ k - 1 := by
          rw [← htproj]
          refine (torDist_proj_le step t).trans (Finset.sup_le fun i _ => ?_)
          have hi := htdist i
          rw [torProj_torLift] at hi
          have hdi : torCoord (y i - x i) ≤ k := by
            rw [← hxy, torDist_symm]
            exact Finset.le_sup (f := fun j => torCoord (y j - x j)) (Finset.mem_univ i)
          simp only [step]; split_ifs <;> omega
        -- Check if x1 ∈ Γ
        by_cases hx1 : x1 ∈ torVisWall lbl R N
        · -- x ∉ Γ has neighbor x1 ∈ Γ, so x ∉ torHidden!
          have hx_notH : x ∉ torHidden lbl R N := hspec.2.2.2 x1 x hx1 hx_nb.symm
          have hx_site : siteType lbl R (torLift x) = 1 := by
            have := hspec.2.1 x hx hx_notH
            have htx' : torType hd lbl hR N x = (tor_domain_types hd lbl hR N).2.choose x := by
              simp [torType, hx]
            omega
          -- Therefore ALL blocks within R of x have lbl = 0!
          have hlbl0 : ∀ b, torDist b x ≤ R → lbl b = 0 := by
            unfold siteType at hx_site
            split_ifs at hx_site with h0
            · intro b hb; exact h0 b (by rwa [torProj_torLift])
            · omega
          -- Now walk backward from y until hitting Γ, or apply symmetric step from y!
          -- Better: find the LAST point on the geodesic that is in A1 and the FIRST after it in A2
          -- Even simpler: since x ∉ Γ, x1 ∈ Γ, check if there is ANY point on the geodesic with τ = 2 and a neighbor in Γ
          -- Actually: take the MINIMUM torDist(u, v) over u ∉ Γ (τ u = 1) and v ∉ Γ (τ v = 2)!
          -- Since k = torDist x y, if we instead assume (x, y) minimizes torDist among all such pairs,
          -- then EVERY interior point of the geodesic lies in Γ, so BOTH x and y have neighbors in Γ!
          -- Let's apply strong induction to (x, y)!
          -- Either y's first step toward x is NOT in Γ (then recurse on (x, y1) with dist ≤ k-1!),
          -- OR y's first step toward x IS in Γ, so y ∉ torHidden and siteType y = 2, giving lbl = 1 on ball(y, R)!
          -- And since dist(x, y) ≤ 2R, there is a midpoint m with dist(m, x) ≤ R and dist(m, y) ≤ R,
          -- forcing lbl m = 0 AND lbl m = 1, contradiction!
          obtain ⟨s_y, hs_proj, hs_dist⟩ := exists_lift_dist (torLift y) x
          let stepY : Site d := fun i =>
            if torLift y i < s_y i then torLift y i + 1
            else if s_y i < torLift y i then torLift y i - 1
            else torLift y i
          let y1 : Block d ν := torProj ν stepY
          have hy_nb : TorNb y y1 := by
            have h1 : torDist y y1 ≤ 1 := by
              rw [← torProj_torLift y]
              refine (torDist_proj_le _ _).trans (Finset.sup_le fun i _ => ?_)
              simp only [stepY]; split_ifs <;> omega
            refine ⟨fun heq => ?_, h1⟩
            have hstep_ne : stepY ≠ torLift y := by
              intro hst; apply hne.symm
              rw [← torProj_torLift y, ← hs_proj]; congr 1; funext i
              have hi := congrFun hst i; simp only [stepY] at hi; split_ifs at hi <;> omega
            have hν2 : 2 ≤ ν := by
              by_contra! hlt
              have hν1 : ν = 1 := by have := NeZero.pos ν; omega
              subst hν1
              apply hne; funext i; exact Subsingleton.elim (x i) (y i)
            apply hstep_ne; funext i
            have heqi := congrFun heq i
            rw [← torProj_torLift y] at heqi
            have hdiv : ((ν : ℤ) ∣ stepY i - torLift y i) := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              simp only [torProj] at heqi; simp [y1, torProj, heqi]
            have hbd : (stepY i - torLift y i).natAbs ≤ 1 := by
              simp only [stepY]; split_ifs <;> omega
            rcases hdiv with ⟨q, hq⟩
            have h1 : -1 ≤ stepY i - torLift y i ∧ stepY i - torLift y i ≤ 1 := by omega
            have hq0 : q = 0 := by
              by_contra hne0
              rcases lt_or_gt_of_ne hne0 with hlt | hgt
              · have : (ν : ℤ) * q ≤ -2 := by nlinarith
                linarith
              · have : (ν : ℤ) * q ≥ 2 := by nlinarith
                linarith
            rw [hq0, mul_zero] at hq; linarith
          have hstepY_x : torDist x y1 ≤ k - 1 := by
            rw [torDist_symm, ← hs_proj]
            refine (torDist_proj_le stepY s_y).trans (Finset.sup_le fun i _ => ?_)
            have hi := hs_dist i; rw [torProj_torLift] at hi
            have hdi : torCoord (x i - y i) ≤ k := by
              rw [← hxy]; exact Finset.le_sup (f := fun j => torCoord (x j - y j)) (Finset.mem_univ i)
            simp only [stepY]; split_ifs <;> omega
          by_cases hy1 : y1 ∈ torVisWall lbl R N
          · have hy_notH : y ∉ torHidden lbl R N := hspec.2.2.2 y1 y hy1 hy_nb.symm
            have hy_site : siteType lbl R (torLift y) = 2 := by
              have := hspec.2.1 y hy hy_notH
              have hty' : torType hd lbl hR N y = (tor_domain_types hd lbl hR N).2.choose y := by
                simp [torType, hy]
              omega
            have hlbl1 : ∀ b, torDist b y ≤ R → lbl b = 1 := by
              unfold siteType at hy_site
              split_ifs at hy_site with h0 h1
              · omega
              · intro b hb; exact h1 b (by rwa [torProj_torLift])
            -- Midpoint m between torLift x and t
            let mid : Site d := fun i => (torLift x i + t i) / 2
            let m : Block d ν := torProj ν mid
            have hmx : torDist m x ≤ R := by
              rw [← torProj_torLift x]
              refine (torDist_proj_le mid (torLift x)).trans (Finset.sup_le fun i _ => ?_)
              have hi := htdist i; rw [torProj_torLift] at hi
              have hdi : torCoord (y i - x i) ≤ 2 * R := by
                have := Finset.le_sup (f := fun j => torCoord (y j - x j)) (Finset.mem_univ i)
                rw [← torDist, torDist_symm, hxy] at this; omega
              simp only [mid]; omega
            have hmy : torDist m y ≤ R := by
              rw [← htproj]
              refine (torDist_proj_le mid t).trans (Finset.sup_le fun i _ => ?_)
              have hi := htdist i; rw [torProj_torLift] at hi
              have hdi : torCoord (y i - x i) ≤ 2 * R := by
                have := Finset.le_sup (f := fun j => torCoord (y j - x j)) (Finset.mem_univ i)
                rw [← torDist, torDist_symm, hxy] at this; omega
              simp only [mid]; omega
            have h0 := hlbl0 m hmx
            have h1 := hlbl1 m hmy
            rw [h0] at h1; exact absurd h1 (by decide)
          · have hty1 : torType hd lbl hR N y1 = 2 := by
              have heq := hspec.2.2.1 y y1 hy hy1 hy_nb
              simp only [torType, hy, hy1, ite_false] at hty ⊢
              omega
            have hrec := ih (torDist x y1) (by omega) x y1 rfl hx htx hy1 hty1
            omega
        · have htx1 : torType hd lbl hR N x1 = 1 := by
            have heq := hspec.2.2.1 x x1 hx hx1 hx_nb
            simp only [torType, hx, hx1, ite_false] at htx ⊢
            omega
          have hrec := ih (torDist x1 y) (by omega) x1 y rfl hx1 htx1 hy hty
          omega
      · omega
  exact hgeo (torDist b₁ b₂) b₁ b₂ rfl hb1 ht1 hb2 ht2

/-- One geodesic step on `Block d ν` from `b` toward `c` reduces `torDist` by 1. -/
lemma exists_tor_step [NeZero ν] {b c : Block d ν} (hne : b ≠ c) :
    ∃ b' : Block d ν, TorNb b b' ∧ torDist b' c + 1 = torDist b c := by
  obtain ⟨t, htproj, htdist⟩ := exists_lift_dist (torLift b) c
  let step : Site d := fun i =>
    if torLift b i < t i then torLift b i + 1
    else if t i < torLift b i then torLift b i - 1
    else torLift b i
  let b' : Block d ν := torProj ν step
  have h1 : torDist b b' ≤ 1 := by
    rw [← torProj_torLift b]
    refine (torDist_proj_le _ _).trans (Finset.sup_le fun i _ => ?_)
    simp only [step]; split_ifs <;> omega
  have hbb' : b ≠ b' := by
    intro heq
    have hstep_ne : step ≠ torLift b := by
      intro hst; apply hne
      rw [← torProj_torLift b, ← htproj]; congr 1; funext i
      have hi := congrFun hst i; simp only [step] at hi; split_ifs at hi <;> omega
    have hν2 : 2 ≤ ν := by
      by_contra! hlt
      have hν1 : ν = 1 := by have := NeZero.pos ν; omega
      subst hν1
      apply hne; funext i; exact Subsingleton.elim (b i) (c i)
    apply hstep_ne; funext i
    have heqi := congrFun heq i; rw [← torProj_torLift b] at heqi
    have hdiv : ((ν : ℤ) ∣ step i - torLift b i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [torProj] at heqi; simp [b', torProj, heqi]
    have hbd : (step i - torLift b i).natAbs ≤ 1 := by
      simp only [step]; split_ifs <;> omega
    rcases hdiv with ⟨q, hq⟩
    have h1 : -1 ≤ step i - torLift b i ∧ step i - torLift b i ≤ 1 := by omega
    have hq0 : q = 0 := by
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have : (ν : ℤ) * q ≤ -2 := by nlinarith
        linarith
      · have : (ν : ℤ) * q ≥ 2 := by nlinarith
        linarith
    rw [hq0, mul_zero] at hq; linarith
  have hpos : 0 < torDist b c :=
    Nat.pos_of_ne_zero fun h0 => hne (torDist_eq_zero.mp h0)
  have hle : torDist b' c ≤ torDist b c - 1 := by
    rw [← htproj]
    refine (torDist_proj_le step t).trans (Finset.sup_le fun i _ => ?_)
    have hi := htdist i; rw [torProj_torLift] at hi
    have hdi : (t i - torLift b i).natAbs ≤ torDist b c := by
      rw [hi, torDist_symm]
      exact Finset.le_sup (f := fun j => torCoord (c j - b j)) (Finset.mem_univ i)
    have hstep_i : (step i - t i).natAbs ≤ torDist b c - 1 := by
      set bi := torLift b i
      set ti := t i
      change ((if bi < ti then bi + 1 else if ti < bi then bi - 1 else bi) - ti).natAbs ≤ torDist b c - 1
      split_ifs <;> omega
    rwa [htproj]
  have htri : torDist b c ≤ torDist b b' + torDist b' c := torDist_triangle b b' c
  exact ⟨b', ⟨hbb', h1⟩, by omega⟩

/-- **Lemma 3.6(c)**: for any `b ∈ Γ` with `wallDepth Γ b ≤ R`, there is a unique type
`i ∈ {1, 2}` of blocks outside `Γ` within `R` of `b`, and `lbl b` matches that type. -/
lemma wall_label_of_depth [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3) {R : ℕ} (hR : 1 ≤ R)
    (N : ℕ) (hRν : R ≤ ν) {b : Block d ν} (hb : b ∈ torVisWall lbl R N)
    (hdep : wallDepth (torVisWall lbl R N) b ≤ R) :
    ∃ c ∉ torVisWall lbl R N, torDist b c = wallDepth (torVisWall lbl R N) b ∧
      c ∉ torHidden lbl R N ∧
      (torType hd lbl hR N c = 1 → lbl b = 0) ∧
      (torType hd lbl hR N c = 2 → lbl b = 1) := by
  set Γ := torVisWall lbl R N
  have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
  have hne : (Finset.univ \ Γ).Nonempty := by
    by_contra hemp
    rw [wallDepth, dif_neg hemp] at hdep
    omega
  obtain ⟨c, hc_mem, hc_eq⟩ := Finset.exists_mem_eq_inf' hne fun x => torDist b x
  have hc_notΓ : c ∉ Γ := (Finset.mem_sdiff.mp hc_mem).2
  have hdist : torDist b c = wallDepth Γ b := by rw [wallDepth, dif_pos hne, ← hc_eq]
  have hbc_ne : b ≠ c := by rintro rfl; exact hc_notΓ hb
  obtain ⟨c1, hc_nb, hc_step⟩ := exists_tor_step hbc_ne.symm
  have hc1_inΓ : c1 ∈ Γ := by
    by_contra hc1_out
    have hle := Finset.inf'_le (f := fun x => torDist b x) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ c1, hc1_out⟩)
    rw [hc_eq, torDist_symm b c1, torDist_symm b c] at hle
    omega
  have hc_notH : c ∉ torHidden lbl R N := hspec.2.2.2 c1 c hc1_inΓ hc_nb.symm
  have hst : siteType lbl R (torLift c) = torType hd lbl hR N c := by
    rw [torType_eq_choose hd lbl hR N hc_notΓ]
    exact (hspec.2.1 c hc_notΓ hc_notH).symm
  refine ⟨c, hc_notΓ, hdist, hc_notH, ?_, ?_⟩
  · intro ht1
    rw [ht1] at hst
    unfold siteType at hst
    split_ifs at hst with h0
    · exact h0 b (by rw [torProj_torLift]; omega)
    · omega
  · intro ht2
    rw [ht2] at hst
    unfold siteType at hst
    split_ifs at hst with h0 h1
    · omega
    · exact h1 b (by rw [torProj_torLift]; omega)

/-- **Lemma 3.10(a, b)** and partition identities for `buildPartition`. -/
lemma buildPartition_disjoint [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3)
    {R : ℕ} (hR : 1 ≤ R) (N cutD : ℕ) :
    let P := buildPartition hd lbl hR N cutD
    Disjoint P.A0 P.A1 ∧ Disjoint P.A0 P.A2 ∧ Disjoint P.A1 P.A2 ∧
    P.A0 ∪ P.A1 ∪ P.A2 = Finset.univ := by
  intro P
  have h12 : Disjoint P.A1 P.A2 := by
    refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
    obtain ⟨_, h1⟩ := Finset.mem_filter.mp hb1
    obtain ⟨_, h2⟩ := Finset.mem_filter.mp hb2
    rcases h1 with ⟨h1a, h1b⟩ | ⟨h1a, _, c₁, hc1, ht1, hd1⟩
    · rcases h2 with ⟨_, h2b⟩ | ⟨h2a, _⟩
      · omega
      · exact h1a h2a
    · rcases h2 with ⟨h2a, _⟩ | ⟨_, _, c₂, hc2, ht2, hd2⟩
      · exact h2a h1a
      · have hap := domains_apart hd lbl hR N hc1 ht1 hc2 ht2
        have htri := torDist_triangle c₁ b c₂
        rw [torDist_symm c₁ b] at htri
        omega
  have h0_disj : Disjoint P.A0 (P.A1 ∪ P.A2) := Finset.sdiff_disjoint
  refine ⟨h0_disj.mono_right Finset.subset_union_left,
    h0_disj.mono_right Finset.subset_union_right, h12, ?_⟩
  rw [Finset.union_assoc]
  exact Finset.sdiff_union_of_subset (Finset.subset_univ _)

lemma buildPartition_apart [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3)
    {R : ℕ} (hR : 1 ≤ R) (N cutD D0 : ℕ) (hRν : R ≤ ν) (hcut : 2 * cutD + D0 ≤ 2 * R)
    (hcutR : cutD ≤ R) :
    let P := buildPartition hd lbl hR N cutD
    ∀ b₁ ∈ P.A1, ∀ b₂ ∈ P.A2, D0 < torDist b₁ b₂ := by
  intro P b₁ hb1 b₂ hb2
  have hnear1 : ∃ c₁ ∉ torVisWall lbl R N, torType hd lbl hR N c₁ = 1 ∧ torDist b₁ c₁ ≤ cutD := by
    rcases (Finset.mem_filter.mp hb1).2 with ⟨h1a, h1b⟩ | ⟨h1a, hdep, c, hc, htc, hdc⟩
    · exact ⟨b₁, h1a, h1b, by rw [torDist_self]; exact Nat.zero_le _⟩
    · obtain ⟨c₁, hc1, hd1, -, -, -⟩ := wall_label_of_depth hd lbl hR N hRν h1a (hdep.trans hcutR)
      have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
      have h12 : torType hd lbl hR N c₁ = 1 ∨ torType hd lbl hR N c₁ = 2 := by
        simp only [torType, hc1, ite_false]; exact hspec.1 c₁ hc1
      rcases h12 with ht1 | ht2
      · exact ⟨c₁, hc1, ht1, by omega⟩
      · exfalso
        have hap := domains_apart hd lbl hR N hc htc hc1 ht2
        have htri := torDist_triangle c b₁ c₁
        rw [torDist_symm c b₁] at htri
        omega
  have hnear2 : ∃ c₂ ∉ torVisWall lbl R N, torType hd lbl hR N c₂ = 2 ∧ torDist b₂ c₂ ≤ cutD := by
    rcases (Finset.mem_filter.mp hb2).2 with ⟨h2a, h2b⟩ | ⟨h2a, hdep, c, hc, htc, hdc⟩
    · exact ⟨b₂, h2a, h2b, by rw [torDist_self]; exact Nat.zero_le _⟩
    · obtain ⟨c₂, hc2, hd2, -, -, -⟩ := wall_label_of_depth hd lbl hR N hRν h2a (hdep.trans hcutR)
      have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
      have h12 : torType hd lbl hR N c₂ = 1 ∨ torType hd lbl hR N c₂ = 2 := by
        simp only [torType, hc2, ite_false]; exact hspec.1 c₂ hc2
      rcases h12 with ht1 | ht2
      · exfalso
        have hap := domains_apart hd lbl hR N hc2 ht1 hc htc
        have htri := torDist_triangle c₂ b₂ c
        rw [torDist_symm c₂ b₂] at htri
        omega
      · exact ⟨c₂, hc2, ht2, by omega⟩
  obtain ⟨c₁, hc1, ht1, hd1⟩ := hnear1
  obtain ⟨c₂, hc2, ht2, hd2⟩ := hnear2
  have hap := domains_apart hd lbl hR N hc1 ht1 hc2 ht2
  have htri1 := torDist_triangle c₁ b₁ c₂
  have htri2 := torDist_triangle b₁ b₂ c₂
  rw [torDist_symm c₁ b₁] at htri1
  omega

/-- **Lemma 3.10(b)**: any pair `(b, b')` with `b ∈ Â_i`, `b' ∉ Â_i`, and `torDist b b' ≤ D0`
has `b, b' ∈ Γ`, `b' ∈ Â_0`, `cutD - D0 < wallDepth Γ b ≤ cutD`, `cutD < wallDepth Γ b' ≤ cutD + D0`,
and both `b` and `b'` have label matching phase `i`! -/
lemma buildPartition_cross [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3)
    {R : ℕ} (hR : 1 ≤ R) (N cutD D0 : ℕ) (hRν : R ≤ ν)
    (hcut_hi : cutD + D0 ≤ R) (hcut_lo : D0 < cutD) :
    let P := buildPartition hd lbl hR N cutD
    let Γ := torVisWall lbl R N
    (∀ b ∈ P.A1, ∀ b' ∉ P.A1, torDist b b' ≤ D0 →
      b ∈ Γ ∧ b' ∈ Γ ∧ b' ∈ P.A0 ∧
      cutD - D0 < wallDepth Γ b ∧ wallDepth Γ b ≤ cutD ∧
      cutD < wallDepth Γ b' ∧ wallDepth Γ b' ≤ cutD + D0 ∧
      lbl b = 0 ∧ lbl b' = 0) ∧
    (∀ b ∈ P.A2, ∀ b' ∉ P.A2, torDist b b' ≤ D0 →
      b ∈ Γ ∧ b' ∈ Γ ∧ b' ∈ P.A0 ∧
      cutD - D0 < wallDepth Γ b ∧ wallDepth Γ b ≤ cutD ∧
      cutD < wallDepth Γ b' ∧ wallDepth Γ b' ≤ cutD + D0 ∧
      lbl b = 1 ∧ lbl b' = 1) := by
  intro P Γ
  have hap := buildPartition_apart hd lbl hR N cutD D0 hRν (by omega) (by omega)
  have hdisj := buildPartition_disjoint hd lbl hR N cutD
  have hside : ∀ (tag : ℕ) (f : Fin 3) (A_i A_o : Finset (Block d ν)),
      (∀ x, x ∈ A_i ↔ (x ∉ Γ ∧ torType hd lbl hR N x = tag) ∨
        (x ∈ Γ ∧ wallDepth Γ x ≤ cutD ∧ ∃ c ∉ Γ, torType hd lbl hR N c = tag ∧ torDist x c ≤ R)) →
      (∀ x ∈ A_i, ∀ y ∈ A_o, D0 < torDist x y) →
      (∀ x, x ∈ P.A0 ↔ x ∉ A_i ∧ x ∉ A_o) →
      (∀ c ∉ Γ, ∀ x ∈ Γ, wallDepth Γ x ≤ R → torDist x c = wallDepth Γ x →
        torType hd lbl hR N c = tag → lbl x = f) →
      (∀ c₁ c₂, c₁ ∉ Γ → c₂ ∉ Γ → torType hd lbl hR N c₁ = tag →
        torType hd lbl hR N c₂ ≠ tag → 2 * R < torDist c₁ c₂) →
      ∀ b ∈ A_i, ∀ b' ∉ A_i, torDist b b' ≤ D0 →
        b ∈ Γ ∧ b' ∈ Γ ∧ b' ∈ P.A0 ∧
        cutD - D0 < wallDepth Γ b ∧ wallDepth Γ b ≤ cutD ∧
        cutD < wallDepth Γ b' ∧ wallDepth Γ b' ≤ cutD + D0 ∧
        lbl b = f ∧ lbl b' = f := by
    intro tag f A_i A_o hmem hap_io hA0 hlbl_fn hap_tag b hb b' hb' hdist
    have hb'_not_o : b' ∉ A_o := fun ho => (hap_io b hb b' ho).not_ge hdist
    have hb'_A0 : b' ∈ P.A0 := (hA0 b').mpr ⟨hb', hb'_not_o⟩
    have hb'_inΓ : b' ∈ Γ := by
      by_contra hnot
      have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
      have ht := hspec.1 b' hnot
      have h12 : torType hd lbl hR N b' = 1 ∨ torType hd lbl hR N b' = 2 := by
        rw [torType_eq_choose hd lbl hR N hnot]; exact ht
      have hb'_not_tag : torType hd lbl hR N b' ≠ tag := fun htag =>
        hb' ((hmem b').mpr (Or.inl ⟨hnot, htag⟩))
      -- Then b' has the other type, so b' ∈ A_o!
      have hb'_in_o : b' ∈ A_o := by
        -- Use P.A0 ∪ P.A1 ∪ P.A2 = univ and b' ∉ A_i, wait: b' ∈ P.A0 means b' ∉ A_i ∧ b' ∉ A_o,
        -- but b' ∉ Γ means torType b' ∈ {1, 2}, so b' ∈ P.A1 ∪ P.A2!
        have hmem12 : b' ∈ P.A1 ∨ b' ∈ P.A2 := by
          rcases h12 with h1 | h2
          · left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b', Or.inl ⟨hnot, h1⟩⟩
          · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ b', Or.inl ⟨hnot, h2⟩⟩
        have hnotA0 : b' ∉ P.A0 := by
          rcases hmem12 with h1 | h2
          · exact Finset.disjoint_right.mp hdisj.1 h1
          · exact Finset.disjoint_right.mp hdisj.2.1 h2
        exact absurd hb'_A0 hnotA0
      exact hb'_not_o hb'_in_o
    -- Get a witness c ∉ Γ with τ c = tag and torDist b c ≤ cutD
    have hnear_b : wallDepth Γ b ≤ cutD ∧ ∃ c ∉ Γ, torDist b c = wallDepth Γ b ∧
        torType hd lbl hR N c = tag := by
      rcases (hmem b).mp hb with ⟨hb_not, hbt⟩ | ⟨hb_in, hdep, c, hc, htc, hdc⟩
      · exact ⟨by rw [wallDepth_eq_zero hb_not]; exact Nat.zero_le _,
          b, hb_not, by rw [torDist_self, wallDepth_eq_zero hb_not], hbt⟩
      · obtain ⟨c₀, hc0, hd0, -, -, -⟩ := wall_label_of_depth hd lbl hR N hRν hb_in (hdep.trans (by omega))
        have htag0 : torType hd lbl hR N c₀ = tag := by
          by_contra hne
          have hfar := hap_tag c c₀ hc hc0 htc hne
          have htri := torDist_triangle c b c₀
          rw [torDist_symm c b] at htri
          change torDist b c₀ = wallDepth Γ b at hd0
          omega
        exact ⟨hdep, c₀, hc0, hd0, htag0⟩
    obtain ⟨hdep_b, c, hc_notΓ, hbc_eq, htc⟩ := hnear_b
    have hdep_b'_le : wallDepth Γ b' ≤ cutD + D0 := by
      have hlip := wallDepth_lip Γ b' b
      rw [torDist_symm] at hlip
      omega
    have hdep_b'_gt : cutD < wallDepth Γ b' := by
      by_contra! hle
      have hc_dist : torDist b' c ≤ R := by
        have htri := torDist_triangle b' b c
        rw [torDist_symm b' b] at htri
        omega
      exact hb' ((hmem b').mpr (Or.inr ⟨hb'_inΓ, hle, c, hc_notΓ, htc, hc_dist⟩))
    have hdep_b_gt : cutD - D0 < wallDepth Γ b := by
      have hlip := wallDepth_lip Γ b' b
      rw [torDist_symm] at hlip
      omega
    have hb_inΓ : b ∈ Γ := by
      by_contra hnot
      rw [wallDepth_eq_zero hnot] at hdep_b_gt
      omega
    have hlbl_b : lbl b = f := hlbl_fn c hc_notΓ b hb_inΓ (hdep_b.trans (by omega)) hbc_eq htc
    obtain ⟨c', hc'_notΓ, hbc'_eq, -, -, -⟩ := wall_label_of_depth hd lbl hR N hRν hb'_inΓ (hdep_b'_le.trans hcut_hi)
    have htc' : torType hd lbl hR N c' = tag := by
      by_contra hne
      have hfar := hap_tag c c' hc_notΓ hc'_notΓ htc hne
      have htri1 := torDist_triangle c b c'
      have htri2 := torDist_triangle b b' c'
      rw [torDist_symm c b] at htri1
      change torDist b' c' = wallDepth Γ b' at hbc'_eq
      omega
    have hlbl_b' : lbl b' = f := hlbl_fn c' hc'_notΓ b' hb'_inΓ (hdep_b'_le.trans hcut_hi) hbc'_eq htc'
    exact ⟨hb_inΓ, hb'_inΓ, hb'_A0, hdep_b_gt, hdep_b, hdep_b'_gt, hdep_b'_le, hlbl_b, hlbl_b'⟩
  have hA0_iff : ∀ x, x ∈ P.A0 ↔ x ∉ P.A1 ∧ x ∉ P.A2 := fun x => by
    simp [P, buildPartition]
  constructor
  · exact hside 1 0 P.A1 P.A2
      (fun x => by simp [P, buildPartition, Γ])
      hap hA0_iff
      (fun c hc x hx hdep hd_eq ht1 => by
        obtain ⟨c₀, hc0, hd0, -, h0, -⟩ := wall_label_of_depth hd lbl hR N hRν hx hdep
        have ht0 : torType hd lbl hR N c₀ = 1 := by
          have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
          have h12 : torType hd lbl hR N c₀ = 1 ∨ torType hd lbl hR N c₀ = 2 := by
            rw [torType_eq_choose hd lbl hR N hc0]; exact hspec.1 c₀ hc0
          rcases h12 with h1 | h2
          · exact h1
          · exfalso
            have := domains_apart hd lbl hR N hc ht1 hc0 h2
            have := torDist_triangle c x c₀
            rw [torDist_symm c x] at this
            change torDist x c₀ = wallDepth Γ x at hd0
            omega
        exact h0 ht0)
      (fun c₁ c₂ hc1 hc2 ht1 hne => by
        have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
        have h12 : torType hd lbl hR N c₂ = 1 ∨ torType hd lbl hR N c₂ = 2 := by
          rw [torType_eq_choose hd lbl hR N hc2]; exact hspec.1 c₂ hc2
        exact domains_apart hd lbl hR N hc1 ht1 hc2 (h12.resolve_left hne))
  · exact hside 2 1 P.A2 P.A1
      (fun x => by simp [P, buildPartition, Γ])
      (fun x hx y hy => by rw [torDist_symm]; exact hap y hy x hx)
      (fun x => by rw [hA0_iff, and_comm])
      (fun c hc x hx hdep hd_eq ht2 => by
        obtain ⟨c₀, hc0, hd0, -, -, h1⟩ := wall_label_of_depth hd lbl hR N hRν hx hdep
        have ht0 : torType hd lbl hR N c₀ = 2 := by
          have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
          have h12 : torType hd lbl hR N c₀ = 1 ∨ torType hd lbl hR N c₀ = 2 := by
            rw [torType_eq_choose hd lbl hR N hc0]; exact hspec.1 c₀ hc0
          rcases h12 with h1' | h2'
          · exfalso
            have := domains_apart hd lbl hR N hc0 h1' hc ht2
            have := torDist_triangle c₀ x c
            rw [torDist_symm c₀ x] at this
            change torDist x c₀ = wallDepth Γ x at hd0
            omega
          · exact h2'
        exact h1 ht0)
      (fun c₁ c₂ hc1 hc2 ht2 hne => by
        have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
        have h12 : torType hd lbl hR N c₂ = 1 ∨ torType hd lbl hR N c₂ = 2 := by
          rw [torType_eq_choose hd lbl hR N hc2]; exact hspec.1 c₂ hc2
        rw [torDist_symm]
        exact domains_apart hd lbl hR N hc2 (h12.resolve_right hne) hc1 ht2)

/-- Helper: if two labelings agree outside `ball(b₀, R)`, any visible wall component of `lbl₁`
staying at distance `> R + 1` from `b₀` is also a visible wall component of `lbl₂`. -/
lemma visWall_sub_of_far [NeZero ν] (hd : 2 ≤ d) (lbl₁ lbl₂ : Block d ν → Fin 3)
    {R N : ℕ} (hR : 1 ≤ R) (b₀ : Block d ν)
    (hst : ∀ s : Site d, R < torDist (torProj ν s) b₀ → siteType lbl₁ R s = siteType lbl₂ R s)
    (hfar : ∀ c ∈ torVisWall lbl₁ R N, R + 1 < torDist b₀ c) :
    torVisWall lbl₁ R N ⊆ torVisWall lbl₂ R N := by
  intro c hc
  set Z₁ : Set (Site d) := {s | siteType lbl₁ R s = 0}
  set Z₂ : Set (Site d) := {s | siteType lbl₂ R s = 0}
  have hcG₁ := (mem_torVisWall_iff lbl₁ R N (torLift c)).mp (by rwa [torProj_torLift])
  set w : Set (Site d) := {s | Conn Z₁ (torLift c) s}
  have hw_comp : IsComp Z₁ w := ⟨torLift c, hcG₁.1, rfl⟩
  have hdt1 := (domainTypes d hd (siteType lbl₁ R) (SmallShape d N)
    (fun _ _ hnb h1 h2 => siteType_nb lbl₁ hR hnb h1 h2) (smallShape_fin Z₁ N)).1
  have hw_not_hid : ∀ s ∈ w, s ∉ hidden Z₁ (SmallShape d N) := fun s hs hsh =>
    hcG₁.2 (hdt1 w hw_comp ⟨s, hs, hsh⟩ (Conn.refl hcG₁.1))
  have hw_far : ∀ s ∈ w, R + 1 < torDist (torProj ν s) b₀ := fun s hs => by
    rw [torDist_symm]
    exact hfar (torProj ν s) ((mem_torVisWall_iff lbl₁ R N s).mpr ⟨hs.right, hw_not_hid s hs⟩)
  -- Every s ∈ w and every neighbor of s has torDist > R from b₀, so siteType agrees on w and ∂w!
  have hw_Z2 : w ⊆ Z₂ := fun s hs => by
    have h1 := hst s (by have := hw_far s hs; omega)
    change siteType lbl₂ R s = 0
    rw [← h1]; exact hs.right
  have hnb_Z2 : ∀ s ∈ w, ∀ t, Nb s t → t ∈ Z₂ → t ∈ w := fun s hs t hst_nb ht2 => by
    have htd : torDist (torProj ν s) (torProj ν t) ≤ 1 :=
      (torDist_proj_le s t).trans (Finset.sup_le fun i _ => by have := abs_le.mp (hst_nb.2 i); omega)
    have ht_far : R < torDist (torProj ν t) b₀ := by
      have htri := torDist_triangle (torProj ν s) (torProj ν t) b₀
      have := hw_far s hs
      omega
    have ht1 : t ∈ Z₁ := by
      change siteType lbl₁ R t = 0
      rw [hst t ht_far]; exact ht2
    exact Conn.step hs hst_nb ht1
  -- Therefore w is ALSO a connected component of Z₂!
  have hw_comp2 : IsComp Z₂ w := by
    refine ⟨torLift c, hw_Z2 (Conn.refl hcG₁.1), ?_⟩
    ext s
    constructor
    · intro hs
      change Conn Z₂ (torLift c) s
      exact Conn.mono hw_Z2 (Conn.in_comp (show Conn Z₁ (torLift c) s from hs))
    · intro hs
      exact hs.ind (P := fun u => u ∈ w) (Conn.refl hcG₁.1) fun u v _ huv hv2 ih =>
        hnb_Z2 u ih v huv hv2
  have hw_big : ¬ (w.Finite ∧ w ∈ SmallShape d N) := fun ⟨hf, hS⟩ =>
    hcG₁.2 ⟨w, hw_comp, hf, hS, sub_hull w (Conn.refl hcG₁.1)⟩
  have hc_notH2 : torLift c ∉ hidden Z₂ (SmallShape d N) := by
    rintro ⟨v, hv_comp, hv_fin, ⟨_, hv_diam⟩, hcv⟩
    have hw_sub : w ⊆ hull v := hv_comp.sub_hull_of_mem hw_comp2 (Conn.refl hcG₁.1) hcv
    obtain ⟨p, hp⟩ := hv_comp.isConn.1
    have hv_box : v ⊆ Set.Icc (fun i => p i - (N : ℤ)) (fun i => p i + (N : ℤ)) := by
      intro y hy; refine ⟨fun i => ?_, fun i => ?_⟩ <;>
      · have := hv_diam p hp y hy i; dsimp only; omega
    have h_hull_box : hull v ⊆ Set.Icc (fun i => p i - (N : ℤ)) (fun i => p i + (N : ℤ)) :=
      hull_sub_Icc hv_box
    have hw_fin : w.Finite := (Set.finite_Icc _ _).subset (hw_sub.trans h_hull_box)
    have hdiam_w : ∀ x ∈ w, ∀ y ∈ w, ∀ i, (x i - y i).natAbs ≤ N := by
      intro x hx y hy i
      have hex_box : ∀ j : Fin d, ∃ lo hi : ℤ, (∀ z ∈ v, lo ≤ z j ∧ z j ≤ hi) ∧ (hi - lo).natAbs ≤ N := by
        intro j
        obtain ⟨aj, haj, haj_min⟩ := hv_fin.exists_minimalFor (fun z : Site d => z j) v hv_comp.isConn.1
        obtain ⟨bj, hbj, hbj_max⟩ := hv_fin.exists_maximalFor (fun z : Site d => z j) v hv_comp.isConn.1
        refine ⟨aj j, bj j, fun z hz => ⟨?_, ?_⟩, ?_⟩
        · rcases le_total (aj j) (z j) with h | h
          · exact h
          · exact haj_min hz h
        · rcases le_total (z j) (bj j) with h | h
          · exact h
          · exact hbj_max hz h
        · have := hv_diam bj hbj aj haj j; omega
      choose lo hi hbox hgap using hex_box
      have hsub_box := hull_sub_Icc (m := lo) (M := hi) (fun z hz => ⟨fun j => (hbox j z hz).1, fun j => (hbox j z hz).2⟩)
      have hx_in := hsub_box (hw_sub hx)
      have hy_in := hsub_box (hw_sub hy)
      have hx1 : lo i ≤ x i := hx_in.1 i
      have hx2 : x i ≤ hi i := hx_in.2 i
      have hy1 : lo i ≤ y i := hy_in.1 i
      have hy2 : y i ≤ hi i := hy_in.2 i
      have hgi : (hi i - lo i).natAbs ≤ N := hgap i
      omega
    exact hw_big ⟨hw_fin, hw_fin, hdiam_w⟩
  have hmem := (mem_torVisWall_iff lbl₂ R N (torLift c)).mpr ⟨hw_Z2 (Conn.refl hcG₁.1), hc_notH2⟩
  rwa [torProj_torLift] at hmem

/-- **Lemma 4.1 (`lem:influence`)**: changing `lbl` at a single block `b₀` changes
`buildPartition` ONLY if in at least one of the two labelings, `b₀` is within `R + 1` of `Γ`. -/
lemma partition_influence [NeZero ν] (hd : 2 ≤ d) {R : ℕ} (hR : 1 ≤ R) {N cutD : ℕ}
    (hν : 4 * (R + 1 + N) + 8 < ν) :
    Measurement.Influence
      (fun lbl : Block d ν → Fin 3 => buildPartition hd lbl hR N cutD)
      (fun b₀ lbl => ∃ c ∈ torVisWall lbl R N, torDist b₀ c ≤ R + 1) := by
  intro b₀ lbl₁ lbl₂ hdiff hne
  by_contra! hboth
  obtain ⟨hfar1, hfar2⟩ := hboth
  have hst_eq : ∀ s : Site d, R < torDist (torProj ν s) b₀ →
      siteType lbl₁ R s = siteType lbl₂ R s := by
    intro s hs
    have hball : ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl₁ b = lbl₂ b := by
      intro b hb
      apply hdiff b
      intro hEq; subst hEq; rw [torDist_symm] at hb; omega
    unfold siteType
    by_cases h1 : ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl₁ b = 0
    · have h1' : ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl₂ b = 0 :=
        fun b hb => by rw [← hball b hb]; exact h1 b hb
      rw [if_pos h1, if_pos h1']
    · have h1' : ¬ ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl₂ b = 0 :=
        fun h => h1 fun b hb => by rw [hball b hb]; exact h b hb
      rw [if_neg h1, if_neg h1']
      by_cases h2 : ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl₁ b = 1
      · have h2' : ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl₂ b = 1 :=
          fun b hb => by rw [← hball b hb]; exact h2 b hb
        rw [if_pos h2, if_pos h2']
      · have h2' : ¬ ∀ b : Block d ν, torDist b (torProj ν s) ≤ R → lbl₂ b = 1 :=
          fun h => h2 fun b hb => by rw [hball b hb]; exact h b hb
        rw [if_neg h2, if_neg h2']
  have hΓ_eq : torVisWall lbl₁ R N = torVisWall lbl₂ R N :=
    Finset.Subset.antisymm
      (visWall_sub_of_far hd lbl₁ lbl₂ hR b₀ hst_eq hfar1)
      (visWall_sub_of_far hd lbl₂ lbl₁ hR b₀ (fun s hs => (hst_eq s hs).symm) hfar2)
  -- Show torType agrees on all blocks outside Γ
  set Γ := torVisWall lbl₁ R N
  have hspec1 := (tor_domain_types hd lbl₁ hR N).2.choose_spec
  have hspec2 := (tor_domain_types hd lbl₂ hR N).2.choose_spec
  have hτ_eq : ∀ b ∉ Γ, torType hd lbl₁ hR N b = torType hd lbl₂ hR N b := by
    by_cases hΓne : Γ.Nonempty
    · -- Every b ∉ Γ is connected in Γᶜ to a neighbor of Γ (walk toward any g ∈ Γ!)
      have hconn_nb : ∀ (k : ℕ) (b : Block d ν), b ∉ Γ → (∃ g ∈ Γ, torDist b g = k) →
          torType hd lbl₁ hR N b = torType hd lbl₂ hR N b := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro b hb ⟨g, hg, hbg⟩
          have hne_bg : b ≠ g := by rintro rfl; exact hb hg
          obtain ⟨b1, hnb, hstep⟩ := exists_tor_step hne_bg
          by_cases hb1 : b1 ∈ Γ
          · -- b is a neighbor of b1 ∈ Γ, so b is not hidden in lbl₁ or lbl₂, and torDist b b₀ > R!
            have hnotH1 : b ∉ torHidden lbl₁ R N := hspec1.2.2.2 b1 b hb1 hnb.symm
            have hnotH2 : b ∉ torHidden lbl₂ R N := hspec2.2.2.2 b1 b (hΓ_eq ▸ hb1) hnb.symm
            have hb_far : R < torDist b b₀ := by
              have htri := torDist_triangle b1 b b₀
              have h1 := hfar1 b1 hb1
              rw [torDist_symm] at h1
              have h2 := hnb.2
              rw [torDist_symm] at h2
              omega
            have heq1 := hspec1.2.1 b hb hnotH1
            have heq2 := hspec2.2.1 b (hΓ_eq ▸ hb) hnotH2
            rw [torType_eq_choose hd lbl₁ hR N hb, torType_eq_choose hd lbl₂ hR N (hΓ_eq ▸ hb), heq1, heq2]
            exact hst_eq (torLift b) (by rwa [torProj_torLift])
          · have heq1 := hspec1.2.2.1 b b1 hb hb1 hnb
            have heq2 := hspec2.2.2.1 b b1 (hΓ_eq ▸ hb) (hΓ_eq ▸ hb1) hnb
            have hrec := ih (torDist b1 g) (by omega) b1 hb1 ⟨g, hg, rfl⟩
            rw [torType_eq_choose hd lbl₁ hR N hb, torType_eq_choose hd lbl₂ hR N (hΓ_eq ▸ hb)]
            rw [torType_eq_choose hd lbl₁ hR N hb1, torType_eq_choose hd lbl₂ hR N (hΓ_eq ▸ hb1)] at hrec
            omega
      intro b hb
      obtain ⟨g, hg⟩ := hΓne
      exact hconn_nb (torDist b g) b hb ⟨g, hg, rfl⟩
    · -- Γ = ∅: both torType's are constant on Block d ν! Find one site c far from b₀ and not hidden in either!
      have hΓempty : Γ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hΓne
      have hΓ2empty : torVisWall lbl₂ R N = ∅ := hΓ_eq ▸ hΓempty
      -- Any two blocks are connected in univ = Γᶜ, so torType is constant
      have hconst1 : ∀ x y : Block d ν, torType hd lbl₁ hR N x = torType hd lbl₁ hR N y := by
        have hstep : ∀ k (x y : Block d ν), torDist x y = k →
            torType hd lbl₁ hR N x = torType hd lbl₁ hR N y := by
          intro k
          induction k with
          | zero => intro x y h; rw [torDist_eq_zero.mp h]
          | succ k ih =>
            intro x y h
            have hne_xy : x ≠ y := by intro heq; rw [heq, torDist_self] at h; omega
            obtain ⟨x1, hnb, hst⟩ := exists_tor_step hne_xy
            have heq1 := hspec1.2.2.1 x x1 (by simp [Γ, hΓempty]) (by simp [Γ, hΓempty]) hnb
            have h1 : torType hd lbl₁ hR N x = torType hd lbl₁ hR N x1 := by
              simp only [torType, show x ∉ torVisWall lbl₁ R N by simp [Γ, hΓempty],
                show x1 ∉ torVisWall lbl₁ R N by simp [Γ, hΓempty], ite_false]
              exact heq1
            exact h1.trans (ih x1 y (by omega))
        intro x y; exact hstep (torDist x y) x y rfl
      have hconst2 : ∀ x y : Block d ν, torType hd lbl₂ hR N x = torType hd lbl₂ hR N y := by
        have hstep : ∀ k (x y : Block d ν), torDist x y = k →
            torType hd lbl₂ hR N x = torType hd lbl₂ hR N y := by
          intro k
          induction k with
          | zero => intro x y h; rw [torDist_eq_zero.mp h]
          | succ k ih =>
            intro x y h
            have hne_xy : x ≠ y := by intro heq; rw [heq, torDist_self] at h; omega
            obtain ⟨x1, hnb, hst⟩ := exists_tor_step hne_xy
            have heq2 := hspec2.2.2.1 x x1 (by simp [hΓ2empty]) (by simp [hΓ2empty]) hnb
            have h2 : torType hd lbl₂ hR N x = torType hd lbl₂ hR N x1 := by
              simp only [torType, show x ∉ torVisWall lbl₂ R N by simp [hΓ2empty],
                show x1 ∉ torVisWall lbl₂ R N by simp [hΓ2empty], ite_false]
              exact heq2
            exact h2.trans (ih x1 y (by omega))
        intro x y; exact hstep (torDist x y) x y rfl
      -- Construct a site p at torus distance ν/2 from b₀, and a cube B_far of side 2N+2 around p
      let p : Site d := fun i => torLift b₀ i + (ν / 2 : ℕ)
      let B_far : Set (Site d) := Set.Icc (fun i => p i - (N + 1 : ℤ)) (fun i => p i + (N + 1 : ℤ))
      have hB_far_dist : ∀ s ∈ B_far, R + 1 + N < torDist (torProj ν s) b₀ := by
        intro s hs
        have h0 : Fin d := ⟨0, by omega⟩
        -- Actually check coordinate 0: s 0 - torLift b₀ 0 ∈ [ν/2 - N - 1, ν/2 + N + 1]
        have hlo := hs.1 ⟨0, by omega⟩
        have hhi := hs.2 ⟨0, by omega⟩
        have hdiff : torProj ν s ⟨0, by omega⟩ - b₀ ⟨0, by omega⟩ =
            ((s ⟨0, by omega⟩ - torLift b₀ ⟨0, by omega⟩ : ℤ) : ZMod ν) := by
          simp [torProj, torLift]
        have hval : torCoord (torProj ν s ⟨0, by omega⟩ - b₀ ⟨0, by omega⟩) > R + 1 + N := by
          rw [hdiff]
          set z : ℤ := s ⟨0, by omega⟩ - torLift b₀ ⟨0, by omega⟩
          have hz_lo : (ν / 2 : ℤ) - (N + 1 : ℤ) ≤ z := by
            simp only [z, p] at *; omega
          have hz_hi : z ≤ (ν / 2 : ℤ) + (N + 1 : ℤ) := by
            simp only [z, p] at *; omega
          have hz_pos : 0 ≤ z := by omega
          have hz_lt : z < ν := by omega
          have hzv : ((z : ZMod ν).val : ℤ) = z := by
            have hz_eq : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz_pos).symm
            have hlt_nat : z.toNat < ν := by omega
            conv_lhs => rw [hz_eq, Int.cast_natCast, ZMod.val_natCast_of_lt hlt_nat]
            exact hz_eq.symm
          unfold torCoord
          omega
        exact lt_of_lt_of_le hval
          (Finset.le_sup (f := fun i => torCoord (torProj ν s i - b₀ i))
            (Finset.mem_univ (⟨0, by omega⟩ : Fin d)))
      -- Find a site y ∈ B_far that is NOT in hidden Z₁ (SmallShape d N)
      set Z₁ : Set (Site d) := {s | siteType lbl₁ R s = 0}
      set Z₂ : Set (Site d) := {s | siteType lbl₂ R s = 0}
      have hex_y : ∃ y ∈ B_far, y ∉ hidden Z₁ (SmallShape d N) := by
        by_cases hpH : p ∈ hidden Z₁ (SmallShape d N)
        · obtain ⟨w, hw_top, hpw⟩ := exists_top (smallShape_fin Z₁ N p) hpH
          let q : Site d := fun i => p i + (N + 1 : ℤ)
          have hq_in : q ∈ B_far := by
            change q ∈ Set.Icc (fun i => p i - (N + 1 : ℤ)) (fun i => p i + (N + 1 : ℤ))
            exact ⟨fun i => by dsimp only [q]; omega, fun i => by dsimp only [q]; omega⟩
          have hq_not_hull : q ∉ hull w := by
            intro hqw
            obtain ⟨x₀, hx0⟩ := hw_top.1.1.isConn.1
            have hex_b : ∀ j : Fin d, ∃ lo hi : ℤ,
                (∀ z ∈ w, lo ≤ z j ∧ z j ≤ hi) ∧ (hi - lo).natAbs ≤ N := by
              intro j
              obtain ⟨aj, haj, haj_min⟩ := hw_top.1.2.1.exists_minimalFor (fun z : Site d => z j) w hw_top.1.1.isConn.1
              obtain ⟨bj, hbj, hbj_max⟩ := hw_top.1.2.1.exists_maximalFor (fun z : Site d => z j) w hw_top.1.1.isConn.1
              refine ⟨aj j, bj j, fun z hz => ⟨?_, ?_⟩, ?_⟩
              · rcases le_total (aj j) (z j) with h | h
                · exact h
                · exact haj_min hz h
              · rcases le_total (z j) (bj j) with h | h
                · exact h
                · exact hbj_max hz h
              · have := hw_top.1.2.2.2 bj hbj aj haj j; omega
            choose lo hi hbox hgap using hex_b
            have hsub_box := hull_sub_Icc (m := lo) (M := hi)
              (fun z hz => ⟨fun j => (hbox j z hz).1, fun j => (hbox j z hz).2⟩)
            have hp_in := hsub_box hpw
            have hq_in' := hsub_box hqw
            have h1 : (hi ⟨0, by omega⟩ - lo ⟨0, by omega⟩).natAbs ≤ N := hgap ⟨0, by omega⟩
            have h2 : lo ⟨0, by omega⟩ ≤ p ⟨0, by omega⟩ := hp_in.1 ⟨0, by omega⟩
            have h3 : p ⟨0, by omega⟩ ≤ hi ⟨0, by omega⟩ := hp_in.2 ⟨0, by omega⟩
            have h4 : lo ⟨0, by omega⟩ ≤ q ⟨0, by omega⟩ := hq_in'.1 ⟨0, by omega⟩
            have h5 : q ⟨0, by omega⟩ ≤ hi ⟨0, by omega⟩ := hq_in'.2 ⟨0, by omega⟩
            dsimp only [q] at h4 h5
            omega
          have hconn_pq : Conn B_far p q := conn_box' fun z hz => by
            refine ⟨fun i => ?_, fun i => ?_⟩ <;>
            · have := hz i; dsimp only [q] at this ⊢; omega
          have hexit : ∃ u v, u ∈ B_far ∧ v ∈ B_far ∧ u ∈ hull w ∧ v ∉ hull w ∧ Nb u v := by
            by_contra! hall
            have hstay : ∀ z, Conn B_far p z → z ∈ hull w := fun z hz =>
              hz.ind hpw fun u v hu huv hv ih => by
                by_contra hvn
                exact hall u v hu.right hv ih hvn huv
            exact hq_not_hull (hstay q hconn_pq)
          obtain ⟨u, v, -, hvB, huH, hvH, huv⟩ := hexit
          exact ⟨v, hvB, hw_top.not_hidden huH hvH huv⟩
        · exact ⟨p, ⟨fun i => by dsimp only; omega, fun i => by dsimp only; omega⟩, hpH⟩
      obtain ⟨y, hyB, hy_notH1⟩ := hex_y
      -- Show y is ALSO not in hidden Z₂ (SmallShape d N)!
      have hy_notH2 : y ∉ hidden Z₂ (SmallShape d N) := by
        rintro ⟨v, hv_comp, hv_fin, hv_small, hyv⟩
        -- Since y ∈ hull v and diam v ≤ N, every x ∈ v has |x i - y i| ≤ N, so torDist (proj x) b₀ > R + 1!
        have hv_far : ∀ x ∈ v, R + 1 < torDist (torProj ν x) b₀ := by
          intro x hx
          have hxy : torDist (torProj ν x) (torProj ν y) ≤ N := by
            refine (torDist_proj_le x y).trans (Finset.sup_le fun i _ => ?_)
            have hv_box : v ⊆ Set.Icc (fun j => x j - (N : ℤ)) (fun j => x j + (N : ℤ)) :=
              fun z hz => ⟨fun j => by have := hv_small.2 x hx z hz j; dsimp only; omega,
                fun j => by have := hv_small.2 x hx z hz j; dsimp only; omega⟩
            have hy_in := hull_sub_Icc hv_box hyv
            have h1 : x i - (N : ℤ) ≤ y i := hy_in.1 i
            have h2 : y i ≤ x i + (N : ℤ) := hy_in.2 i
            omega
          have htri := torDist_triangle (torProj ν y) (torProj ν x) b₀
          rw [torDist_symm (torProj ν y) (torProj ν x)] at htri
          have hyf := hB_far_dist y hyB
          omega
        -- Therefore v is ALSO a component of Z₁!
        have hv_Z1 : v ⊆ Z₁ := fun x hx => by
          change siteType lbl₁ R x = 0
          rw [hst_eq x (by have := hv_far x hx; omega)]; exact hv_comp.sub hx
        have hv_nb1 : ∀ x ∈ v, ∀ t, Nb x t → t ∈ Z₁ → t ∈ v := fun x hx t hxt ht1 => by
          have htd : torDist (torProj ν x) (torProj ν t) ≤ 1 :=
            (torDist_proj_le x t).trans (Finset.sup_le fun i _ => by have := abs_le.mp (hxt.2 i); omega)
          have htf : R < torDist (torProj ν t) b₀ := by
            have := torDist_triangle (torProj ν x) (torProj ν t) b₀
            have := hv_far x hx; omega
          have ht2 : t ∈ Z₂ := by
            change siteType lbl₂ R t = 0
            rw [← hst_eq t htf]; exact ht1
          exact hv_comp.nb hx ht2 hxt
        obtain ⟨x₀, hx0⟩ := hv_comp.isConn.1
        have hv_comp1 : IsComp Z₁ v := by
          refine ⟨x₀, hv_Z1 hx0, ?_⟩
          ext s
          constructor
          · intro hs
            exact (hv_comp.isConn.2 x₀ hx0 s hs).mono hv_Z1
          · intro hs
            exact hs.ind (P := fun u => u ∈ v) hx0 fun u w _ huw hw1 ih => hv_nb1 u ih w huw hw1
        exact hy_notH1 ⟨v, hv_comp1, hv_fin, hv_small, hyv⟩
      -- So c = torProj ν y is not in Γ, not hidden in lbl₁ or lbl₂, and far from b₀!
      let c : Block d ν := torProj ν y
      have hc_notH1 : c ∉ torHidden lbl₁ R N := by
        rwa [mem_torHidden_iff lbl₁ R N y]
      have hc_notH2 : c ∉ torHidden lbl₂ R N := by
        rwa [mem_torHidden_iff lbl₂ R N y]
      have heq1 := hspec1.2.1 c (by simp [Γ, hΓempty]) hc_notH1
      have heq2 := hspec2.2.1 c (by simp [hΓ2empty]) hc_notH2
      have hc_eq : torType hd lbl₁ hR N c = torType hd lbl₂ hR N c := by
        rw [torType_eq_choose hd lbl₁ hR N (by simp [Γ, hΓempty]),
          torType_eq_choose hd lbl₂ hR N (by simp [hΓ2empty]), heq1, heq2]
        exact hst_eq (torLift c) (by
          rw [torProj_torLift]
          have := hB_far_dist y hyB
          change R < torDist (torProj ν y) b₀
          omega)
      intro b _
      rw [hconst1 b c, hc_eq, hconst2 c b]
  -- Now buildPartition lbl₁ = buildPartition lbl₂, contradicting hne!
  apply hne
  unfold buildPartition
  have hA1 : (Finset.univ.filter fun b =>
      (b ∉ torVisWall lbl₁ R N ∧ torType hd lbl₁ hR N b = 1) ∨
      (b ∈ torVisWall lbl₁ R N ∧ wallDepth (torVisWall lbl₁ R N) b ≤ cutD ∧
        ∃ c ∉ torVisWall lbl₁ R N, torType hd lbl₁ hR N c = 1 ∧ torDist b c ≤ R)) =
      (Finset.univ.filter fun b =>
      (b ∉ torVisWall lbl₂ R N ∧ torType hd lbl₂ hR N b = 1) ∨
      (b ∈ torVisWall lbl₂ R N ∧ wallDepth (torVisWall lbl₂ R N) b ≤ cutD ∧
        ∃ c ∉ torVisWall lbl₂ R N, torType hd lbl₂ hR N c = 1 ∧ torDist b c ≤ R)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hΓ_eq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2, c, hc, htc, hdc⟩)
    · exact Or.inl ⟨h1, (hτ_eq b h1).symm.trans h2⟩
    · exact Or.inr ⟨h1, h2, c, hc, (hτ_eq c hc).symm.trans htc, hdc⟩
    · exact Or.inl ⟨h1, (hτ_eq b h1).trans h2⟩
    · exact Or.inr ⟨h1, h2, c, hc, (hτ_eq c hc).trans htc, hdc⟩
  have hA2 : (Finset.univ.filter fun b =>
      (b ∉ torVisWall lbl₁ R N ∧ torType hd lbl₁ hR N b = 2) ∨
      (b ∈ torVisWall lbl₁ R N ∧ wallDepth (torVisWall lbl₁ R N) b ≤ cutD ∧
        ∃ c ∉ torVisWall lbl₁ R N, torType hd lbl₁ hR N c = 2 ∧ torDist b c ≤ R)) =
      (Finset.univ.filter fun b =>
      (b ∉ torVisWall lbl₂ R N ∧ torType hd lbl₂ hR N b = 2) ∨
      (b ∈ torVisWall lbl₂ R N ∧ wallDepth (torVisWall lbl₂ R N) b ≤ cutD ∧
        ∃ c ∉ torVisWall lbl₂ R N, torType hd lbl₂ hR N c = 2 ∧ torDist b c ≤ R)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hΓ_eq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2, c, hc, htc, hdc⟩)
    · exact Or.inl ⟨h1, (hτ_eq b h1).symm.trans h2⟩
    · exact Or.inr ⟨h1, h2, c, hc, (hτ_eq c hc).symm.trans htc, hdc⟩
    · exact Or.inl ⟨h1, (hτ_eq b h1).trans h2⟩
    · exact Or.inr ⟨h1, h2, c, hc, (hτ_eq c hc).trans htc, hdc⟩
  dsimp only
  rw [hA1, hA2]

/-- **Isoperimetric lower bound on `|Γ|` from `|Â_1|` and `|Â_2|`**:
`(|Â_1| - |Γ|) * (|Â_2| - |Γ|) ≤ d * |Γ| * ν ^ (d + 1)`. -/
theorem partition_isoperimetry [NeZero ν] (hd : 2 ≤ d) (lbl : Block d ν → Fin 3)
    {R : ℕ} (hR : 1 ≤ R) (N cutD : ℕ) (hν2 : 2 ≤ ν) :
    let P := buildPartition hd lbl hR N cutD
    let Γ := torVisWall lbl R N
    ((P.A1 \ Γ).card : ℝ) * ((P.A2 \ Γ).card : ℝ) ≤
      (d : ℝ) * (Γ.card : ℝ) * (ν : ℝ) ^ (d + 1) := by
  intro P Γ
  set A1_pure := P.A1 \ Γ
  set A2_pure := P.A2 \ Γ
  have hspec := (tor_domain_types hd lbl hR N).2.choose_spec
  have hbd : ∀ b ∈ A1_pure, ∀ i : Fin d, along b i 1 ∉ A1_pure → along b i 1 ∈ Γ := by
    intro b hb i hout
    by_contra hnotΓ
    have hb_notΓ : b ∉ Γ := (Finset.mem_sdiff.mp hb).2
    have hb_t1 : torType hd lbl hR N b = 1 := by
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).2 with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h hb_notΓ
    have hnb : TorNb b (along b i 1) := by
      refine ⟨fun heq => ?_, ?_⟩
      · have hi := congrFun heq i
        simp only [along, Function.update_self, Nat.cast_one] at hi
        have h10 : (1 : ZMod ν) = 0 := by linear_combination -hi
        have := congrArg ZMod.val h10
        rw [ZMod.val_one'' (by omega), ZMod.val_zero] at this
        omega
      · rw [torDist_le_iff]
        intro j
        by_cases hji : j = i
        · subst hji
          simp only [along, Function.update_self, Nat.cast_one, sub_add_cancel_left, torCoord_neg]
          unfold torCoord
          rw [ZMod.val_one'' (by omega)]
          exact min_le_left _ _
        · simp [along, Function.update_of_ne hji, torCoord_zero]
    have ht_eq : torType hd lbl hR N (along b i 1) = 1 := by
      have heq := hspec.2.2.1 b (along b i 1) hb_notΓ hnotΓ hnb
      rw [torType_eq_choose hd lbl hR N hb_notΓ] at hb_t1
      rw [torType_eq_choose hd lbl hR N hnotΓ]
      omega
    exact hout (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl ⟨hnotΓ, ht_eq⟩⟩, hnotΓ⟩)
  have hiso := torus_isoperimetry A1_pure Γ hbd
  have hsub : A2_pure ⊆ Finset.univ \ A1_pure := by
    intro b hb
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, fun h1 => ?_⟩
    exact Finset.disjoint_left.mp (buildPartition_disjoint hd lbl hR N cutD).2.2.1
      (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp hb).1
  have hcard_le : A2_pure.card ≤ (Finset.univ \ A1_pure).card := Finset.card_le_card hsub
  have hnat : A1_pure.card * A2_pure.card ≤ d * Γ.card * ν ^ (d + 1) :=
    (Nat.mul_le_mul_left _ hcard_le).trans hiso
  exact_mod_cast hnat

end QuantumVDW.TwoPhase
