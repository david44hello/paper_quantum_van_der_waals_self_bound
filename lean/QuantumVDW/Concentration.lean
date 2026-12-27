module

public import Mathlib

/-!
# Concentration of the density (first step of the proof of Proposition 6.1)
version 0.10 — 20261226.

For each `i` let `w i` be a finite probability law on `Ω i`, and let `X i k` be the density
`N / V i` of the outcome `k`. Let the finite volume pressures `pL i` converge pointwise to `p`,
and let `p` have the derivative `m` at `μ`. Then `∑ k, w i k * |X i k - m| → 0` in both cases:

* `T > 0`, if the exponential moments of `N / T` are given by the pressure differences
  (`tendsto_sum_mul_abs_sub_of_pos_temp`);
* `T = 0`, if each density of positive weight is a subgradient of `pL i` at `μ`
  (`tendsto_sum_mul_abs_sub_of_zero_temp`).

`tendsto_sum_mul_abs_sub` treats both cases in one statement for `T ≥ 0`.

The densities need not be bounded. The printed proof uses the bound to pass from convergence in
probability to the mean value. Here `max y 0 ≤ exp y` bounds the mean excess over `m + δ` directly
by `T / (V i * s)`, and for `T = 0` this excess is zero.
-/

@[expose] public section

open Filter Topology

namespace QuantumVDW.Concentration

/-! ### One finite law -/

section OneLaw

variable {α : Type*} [Fintype α] {w X : α → ℝ}

/-- Exponential Chebyshev bound for the mean excess, for a positive temperature. -/
theorem sum_mul_excess_le_of_mgf {T V t b : ℝ} (hT : 0 < T) (hV : 0 < V)
    (hw : ∀ k, 0 ≤ w k)
    (hmgf : ∑ k, w k * Real.exp (t * V * X k / T) ≤ Real.exp (V * b / T)) :
    ∑ k, w k * max (t * X k - b) 0 ≤ T / V := by
  have hTV : 0 < T / V := div_pos hT hV
  have hpoint : ∀ k, max (t * X k - b) 0 ≤
      T / V * (Real.exp (t * V * X k / T) * Real.exp (-(V * b / T))) := by
    intro k
    rw [← Real.exp_add]
    refine max_le ?_ (by positivity)
    have hexp := Real.add_one_le_exp (t * V * X k / T + -(V * b / T))
    have hrew : t * X k - b = T / V * (t * V * X k / T + -(V * b / T)) := by
      field_simp
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (by linarith) hTV.le
  calc ∑ k, w k * max (t * X k - b) 0
      ≤ ∑ k, w k * (T / V * (Real.exp (t * V * X k / T) * Real.exp (-(V * b / T)))) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpoint k) (hw k)
    _ = T / V * ((∑ k, w k * Real.exp (t * V * X k / T)) * Real.exp (-(V * b / T))) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ T / V * (Real.exp (V * b / T) * Real.exp (-(V * b / T))) := by
        gcongr
    _ = T / V := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- For temperature zero the excess vanishes at all outcomes of positive weight. -/
theorem sum_mul_excess_le_zero {t b : ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsub : ∀ k, 0 < w k → t * X k ≤ b) :
    ∑ k, w k * max (t * X k - b) 0 ≤ 0 := by
  refine Finset.sum_nonpos fun k _ => ?_
  rcases (hw k).eq_or_lt with hzero | hpos
  · simp [← hzero]
  · rw [max_eq_right (by linarith [hsub k hpos]), mul_zero]

/-- The mean distance from `m` is bounded by the mean excess on both sides. -/
theorem mul_sum_mul_abs_sub_le {m δ s : ℝ} (hw : ∀ k, 0 ≤ w k)
    (hsum : ∑ k, w k = 1) :
    s * ∑ k, w k * |X k - m| ≤ s * δ + ∑ k, w k * max (s * X k - s * (m + δ)) 0 +
      ∑ k, w k * max (-s * X k - -s * (m - δ)) 0 := by
  have hpoint : ∀ k, s * |X k - m| ≤ s * δ + max (s * X k - s * (m + δ)) 0 +
      max (-s * X k - -s * (m - δ)) 0 := by
    intro k
    have hup := le_max_left (s * X k - s * (m + δ)) 0
    have hup' := le_max_right (s * X k - s * (m + δ)) 0
    have hlow := le_max_left (-s * X k - -s * (m - δ)) 0
    have hlow' := le_max_right (-s * X k - -s * (m - δ)) 0
    rcases abs_cases (X k - m) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> rw [habs] <;> linarith
  calc s * ∑ k, w k * |X k - m| = ∑ k, w k * (s * |X k - m|) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ ∑ k, w k * (s * δ + max (s * X k - s * (m + δ)) 0 +
          max (-s * X k - -s * (m - δ)) 0) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpoint k) (hw k)
    _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]

/-- The mean value differs from `m` by at most the mean distance. -/
theorem abs_sum_mul_sub_le {m : ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    |∑ k, w k * X k - m| ≤ ∑ k, w k * |X k - m| := by
  have hrew : ∑ k, w k * X k - m = ∑ k, w k * (X k - m) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  rw [hrew]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (hw k)]

/-- Markov's inequality for the distance from `m`. -/
theorem mul_sum_filter_le {m ε : ℝ} (hw : ∀ k, 0 ≤ w k) :
    ε * ∑ k with ε ≤ |X k - m|, w k ≤ ∑ k, w k * |X k - m| := by
  rw [Finset.mul_sum]
  calc ∑ k with ε ≤ |X k - m|, ε * w k ≤ ∑ k with ε ≤ |X k - m|, w k * |X k - m| := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hk).2 (hw k)
    _ ≤ ∑ k, w k * |X k - m| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun k _ _ => mul_nonneg (hw k) (abs_nonneg _)

end OneLaw

/-! ### The pressure -/

/-- If `p' (μ) = m`, then for some step `s > 0` both chords have slopes within `δ` of `m`. -/
theorem exists_step {p : ℝ → ℝ} {μ m δ : ℝ} (hp : HasDerivAt p m μ) (hδ : 0 < δ) :
    ∃ s > 0, p (μ + s) - p μ < s * (m + δ) ∧ p (μ + -s) - p μ < -s * (m - δ) := by
  have hsmall := (hasDerivAt_iff_isLittleO_nhds_zero.1 hp).def (half_pos hδ)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
  have hhalf : 0 < r / 2 := half_pos hr
  have hright := hball (y := r / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf]; linarith)
  have hleft := hball (y := -(r / 2)) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hhalf]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos hhalf] at hright hleft
  have hright' := (abs_le.1 hright).2
  have hleft' := (abs_le.1 hleft).2
  have hprod : 0 < δ * (r / 2) := mul_pos hδ hhalf
  exact ⟨r / 2, hhalf, by linarith, by linarith⟩

/-! ### Families of laws -/

section Family

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  {w X : ∀ i, Ω i → ℝ} {pL : ι → ℝ → ℝ} {p : ℝ → ℝ} {μ m : ℝ}

/-- The common part of both cases. The hypothesis `hexc` says that the mean excess of `t * X i`
over any upper bound `b` of the pressure difference is at most `r i`, and `r i → 0`. -/
theorem tendsto_of_excess {r : ι → ℝ} (hw : ∀ i k, 0 ≤ w i k) (hsum : ∀ i, ∑ k, w i k = 1)
    (hp : HasDerivAt p m μ) (hlim : ∀ x, Tendsto (fun i => pL i x) l (𝓝 (p x)))
    (hr : Tendsto r l (𝓝 0))
    (hexc : ∀ᶠ i in l, ∀ t b, pL i (μ + t) - pL i μ ≤ b →
      ∑ k, w i k * max (t * X i k - b) 0 ≤ r i) :
    Tendsto (fun i => ∑ k, w i k * |X i k - m|) l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨s, hs, hup, hlow⟩ := exists_step hp (half_pos hε)
  have hupL := ((hlim (μ + s)).sub (hlim μ)).eventually_lt_const hup
  have hlowL := ((hlim (μ + -s)).sub (hlim μ)).eventually_lt_const hlow
  have hrL := hr.eventually_lt_const (show 0 < s * ε / 4 by positivity)
  filter_upwards [hupL, hlowL, hrL, hexc] with i hupi hlowi hri hexci
  have hmain := mul_sum_mul_abs_sub_le (X := X i) (m := m) (δ := ε / 2) (s := s) (hw i) (hsum i)
  have hexc₁ := hexci s _ hupi.le
  have hexc₂ := hexci (-s) _ hlowi.le
  have hnonneg : 0 ≤ ∑ k, w i k * |X i k - m| :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw i k) (abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  refine lt_of_mul_lt_mul_left ?_ hs.le
  linarith

/-- **Concentration for `T > 0`.** If the exponential moments of `V i * X i / T` are given by the
finite volume pressures, then the densities converge in mean to the derivative of the limiting
pressure. -/
theorem tendsto_sum_mul_abs_sub_of_pos_temp {T : ℝ} {V : ι → ℝ} (hT : 0 < T)
    (hV : Tendsto V l atTop) (hw : ∀ i k, 0 ≤ w i k) (hsum : ∀ i, ∑ k, w i k = 1)
    (hp : HasDerivAt p m μ) (hlim : ∀ x, Tendsto (fun i => pL i x) l (𝓝 (p x)))
    (hmgf : ∀ i s, ∑ k, w i k * Real.exp (s * V i * X i k / T) =
      Real.exp (V i * (pL i (μ + s) - pL i μ) / T)) :
    Tendsto (fun i => ∑ k, w i k * |X i k - m|) l (𝓝 0) := by
  refine tendsto_of_excess hw hsum hp hlim (hV.const_div_atTop T) ?_
  filter_upwards [hV.eventually_gt_atTop 0] with i hVi t b hb
  refine sum_mul_excess_le_of_mgf hT hVi (hw i) ((hmgf i t).le.trans ?_)
  gcongr

/-- **Concentration for `T = 0`.** If every density of positive weight is a subgradient of the
finite volume pressure at `μ`, then the densities converge in mean to the derivative of the
limiting pressure. -/
theorem tendsto_sum_mul_abs_sub_of_zero_temp (hw : ∀ i k, 0 ≤ w i k)
    (hsum : ∀ i, ∑ k, w i k = 1) (hp : HasDerivAt p m μ)
    (hlim : ∀ x, Tendsto (fun i => pL i x) l (𝓝 (p x)))
    (hsub : ∀ i k, 0 < w i k → ∀ s, pL i μ + s * X i k ≤ pL i (μ + s)) :
    Tendsto (fun i => ∑ k, w i k * |X i k - m|) l (𝓝 0) := by
  refine tendsto_of_excess (r := fun _ => 0) hw hsum hp hlim tendsto_const_nhds ?_
  refine Eventually.of_forall fun i t b hb => ?_
  exact sum_mul_excess_le_zero (hw i) fun k hk => by linarith [hsub i k hk t]

/-- **Concentration for all `T ≥ 0`**, in one statement. For `T > 0` only the moment identity is
needed, and for `T = 0` only the subgradient inequality. -/
theorem tendsto_sum_mul_abs_sub {T : ℝ} {V : ι → ℝ} (hT : 0 ≤ T)
    (hV : Tendsto V l atTop) (hw : ∀ i k, 0 ≤ w i k) (hsum : ∀ i, ∑ k, w i k = 1)
    (hp : HasDerivAt p m μ) (hlim : ∀ x, Tendsto (fun i => pL i x) l (𝓝 (p x)))
    (hmgf : 0 < T → ∀ i s, ∑ k, w i k * Real.exp (s * V i * X i k / T) =
      Real.exp (V i * (pL i (μ + s) - pL i μ) / T))
    (hsub : T = 0 → ∀ i k, 0 < w i k → ∀ s, pL i μ + s * X i k ≤ pL i (μ + s)) :
    Tendsto (fun i => ∑ k, w i k * |X i k - m|) l (𝓝 0) := by
  rcases hT.eq_or_lt with hzero | hpos
  · exact tendsto_sum_mul_abs_sub_of_zero_temp hw hsum hp hlim (hsub hzero.symm)
  · exact tendsto_sum_mul_abs_sub_of_pos_temp hpos hV hw hsum hp hlim (hmgf hpos)

/-- Convergence in mean implies that the mean density tends to `m`. -/
theorem tendsto_mean (hw : ∀ i k, 0 ≤ w i k) (hsum : ∀ i, ∑ k, w i k = 1)
    (hconc : Tendsto (fun i => ∑ k, w i k * |X i k - m|) l (𝓝 0)) :
    Tendsto (fun i => ∑ k, w i k * X i k) l (𝓝 m) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  exact squeeze_zero (fun i => norm_nonneg _)
    (fun i => abs_sum_mul_sub_le (hw i) (hsum i)) hconc

/-- Convergence in mean implies convergence in probability. -/
theorem tendsto_prob (hw : ∀ i k, 0 ≤ w i k)
    (hconc : Tendsto (fun i => ∑ k, w i k * |X i k - m|) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => ∑ k with ε ≤ |X i k - m|, w i k) l (𝓝 0) := by
  have hdiv : Tendsto (fun i => (∑ k, w i k * |X i k - m|) / ε) l (𝓝 0) := by
    simpa using hconc.div_const ε
  refine squeeze_zero (fun i => Finset.sum_nonneg fun k _ => hw i k) (fun i => ?_) hdiv
  rw [le_div_iff₀ hε, mul_comm]
  exact mul_sum_filter_le (hw i)

end Family

/-! ### Test for `T > 0`: the free lattice gas

There are `n` sites, and each one is empty or has one particle of energy `-μ`. The number of
particles has a binomial law, and the pressure is `T * log (1 + exp (μ / T))`. -/

section LatticeGas

/-- The pressure of the free lattice gas. -/
noncomputable def latticePressure (T μ : ℝ) : ℝ := T * Real.log (1 + Real.exp (μ / T))

/-- The probability of `k` particles on `n` sites. -/
noncomputable def latticeWeight (T μ : ℝ) (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (n.choose k : ℝ) * Real.exp (μ / T) ^ (k : ℕ) / (1 + Real.exp (μ / T)) ^ n

theorem latticeWeight_mgf {T : ℝ} (hT : 0 < T) (μ : ℝ) (n : ℕ) (s : ℝ) :
    ∑ k, latticeWeight T μ n k * Real.exp (s * n * ((k : ℕ) / n : ℝ) / T) =
      Real.exp (n * (latticePressure T (μ + s) - latticePressure T μ) / T) := by
  have hterm : ∀ k : Fin (n + 1),
      latticeWeight T μ n k * Real.exp (s * n * ((k : ℕ) / n : ℝ) / T) =
        Real.exp ((μ + s) / T) ^ (k : ℕ) * 1 ^ (n - (k : ℕ)) * (n.choose k : ℝ) /
          (1 + Real.exp (μ / T)) ^ n := by
    intro k
    have harg : s * n * ((k : ℕ) / n : ℝ) / T = (k : ℕ) * (s / T) := by
      rcases Nat.eq_zero_or_pos n with hn | hn
      · have hk : (k : ℕ) = 0 := by omega
        simp [hk]
      · have hn' : (n : ℝ) ≠ 0 := by positivity
        field_simp
    rw [harg, Real.exp_natCast_mul, add_div, Real.exp_add, latticeWeight, one_pow]
    ring
  have hexp : ∀ x : ℝ, Real.exp (n * Real.log (1 + Real.exp x)) = (1 + Real.exp x) ^ n := by
    intro x
    rw [Real.exp_natCast_mul, Real.exp_log (by positivity)]
  have hrhs : (n * (latticePressure T (μ + s) - latticePressure T μ) / T : ℝ) =
      n * Real.log (1 + Real.exp ((μ + s) / T)) - n * Real.log (1 + Real.exp (μ / T)) := by
    unfold latticePressure
    field_simp
  rw [hrhs, Real.exp_sub, hexp, hexp, Finset.sum_congr rfl fun k _ => hterm k,
    ← Finset.sum_div, add_comm 1 (Real.exp ((μ + s) / T)),
    add_pow (Real.exp ((μ + s) / T)) 1 n, Finset.sum_range]

theorem hasDerivAt_latticePressure {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    HasDerivAt (latticePressure T) (Real.exp (μ / T) / (1 + Real.exp (μ / T))) μ := by
  have hinner : HasDerivAt (fun x : ℝ => 1 + Real.exp (x / T)) (Real.exp (μ / T) * (1 / T)) μ :=
    (((hasDerivAt_id μ).div_const T).exp).const_add 1
  have houter := (hinner.log (by positivity)).const_mul T
  have hvalue : T * (Real.exp (μ / T) * (1 / T) / (1 + Real.exp (μ / T))) =
      Real.exp (μ / T) / (1 + Real.exp (μ / T)) := by
    field_simp
  rw [hvalue] at houter
  exact houter

/-- The density of the free lattice gas concentrates at `exp (μ / T) / (1 + exp (μ / T))`. -/
theorem latticeGas_concentration {T : ℝ} (hT : 0 < T) (μ : ℝ) :
    Tendsto (fun n : ℕ => ∑ k, latticeWeight T μ n k *
      |((k : ℕ) / n : ℝ) - Real.exp (μ / T) / (1 + Real.exp (μ / T))|) atTop (𝓝 0) := by
  refine tendsto_sum_mul_abs_sub_of_pos_temp (V := fun n : ℕ => (n : ℝ))
    (X := fun n (k : Fin (n + 1)) => ((k : ℕ) / n : ℝ)) (pL := fun _ => latticePressure T)
    hT tendsto_natCast_atTop_atTop (fun n k => ?_) (fun n => ?_)
    (hasDerivAt_latticePressure hT μ) (fun x => tendsto_const_nhds)
    (fun n s => latticeWeight_mgf hT μ n s)
  · unfold latticeWeight
    positivity
  · simpa using latticeWeight_mgf hT μ n 0

/-- The weak law of large numbers for `n` fair coins, with explicit numbers. -/
example : Tendsto (fun n : ℕ => ∑ k : Fin (n + 1), (n.choose k : ℝ) / 2 ^ n *
    |((k : ℕ) / n : ℝ) - 1 / 2|) atTop (𝓝 0) := by
  have hcoin := latticeGas_concentration one_pos 0
  norm_num [latticeWeight] at hcoin ⊢
  exact hcoin

end LatticeGas

/-! ### Test for `T = 0`: two ground states with different particle numbers

For `N` particles in the volume `n = 2 * j + 1` let the energy be `N ^ 2 / (2 * n)`. The pressure is
the maximum of `x * N / n - (N / n) ^ 2 / 2` over the integers `N`. At `μ = 1 / 2` both `N = j` and
`N = j + 1` are optimal. The finite volume pressures differ from their limit `x ^ 2 / 2`. -/

section TwoGroundStates

/-- The pressure in the volume `n`. The optimal density is the multiple of `1 / n` next to `x`. -/
noncomputable def integerPressure (n : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 / 2 - (x - (round (n * x) : ℝ) / n) ^ 2 / 2

/-- `integerPressure` is an upper bound for all trial states. -/
theorem trial_le_integerPressure {n : ℕ} (hn : 0 < n) (x : ℝ) (N : ℤ) :
    x * (N / n) - ((N : ℝ) / n) ^ 2 / 2 ≤ integerPressure n x := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hscale : ∀ K : ℤ, x - (K : ℝ) / n = (n * x - K) / n := by
    intro K
    field_simp
  have hsq : (x - (round (n * x) : ℝ) / n) ^ 2 ≤ (x - (N : ℝ) / n) ^ 2 := by
    rw [hscale, hscale, div_pow, div_pow]
    exact div_le_div_of_nonneg_right (sq_le_sq.2 (round_le (n * x) N)) (by positivity)
  unfold integerPressure
  linarith [sq_nonneg (x - (N : ℝ) / n)]

theorem tendsto_integerPressure (x : ℝ) :
    Tendsto (fun j : ℕ => integerPressure (2 * j + 1) x) atTop (𝓝 (x ^ 2 / 2)) := by
  have hbound : ∀ j : ℕ, |integerPressure (2 * j + 1) x - x ^ 2 / 2| ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    have hvol : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
    have hround := abs_sub_round (((2 * j + 1 : ℕ) : ℝ) * x)
    have hscale : x - (round (((2 * j + 1 : ℕ) : ℝ) * x) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) =
        (((2 * j + 1 : ℕ) : ℝ) * x - round (((2 * j + 1 : ℕ) : ℝ) * x)) /
          ((2 * j + 1 : ℕ) : ℝ) := by
      field_simp
    have hsq : (((2 * j + 1 : ℕ) : ℝ) * x - round (((2 * j + 1 : ℕ) : ℝ) * x)) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (((2 * j + 1 : ℕ) : ℝ) * x - round (((2 * j + 1 : ℕ) : ℝ) * x))]
    have hvol' : (j : ℝ) + 1 ≤ ((2 * j + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    unfold integerPressure
    rw [hscale, sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), div_pow]
    calc _ ≤ (((2 * j + 1 : ℕ) : ℝ) * x - round (((2 * j + 1 : ℕ) : ℝ) * x)) ^ 2 /
          ((2 * j + 1 : ℕ) : ℝ) ^ 2 := half_le_self (by positivity)
      _ ≤ 1 / ((j : ℝ) + 1) := div_le_div₀ zero_le_one hsq (by positivity) hvol'
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  exact squeeze_zero (fun j => norm_nonneg _) hbound tendsto_one_div_add_atTop_nhds_zero_nat

/-- At `μ = 1 / 2` the trial states with `j` and `j + 1` particles are optimal. -/
theorem integerPressure_half (j : ℕ) (k : Fin 2) :
    integerPressure (2 * j + 1) (1 / 2) =
      1 / 2 * (((j + (k : ℕ) : ℤ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) -
        (((j + (k : ℕ) : ℤ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) ^ 2 / 2 := by
  have hround : round (((2 * j + 1 : ℕ) : ℝ) * (1 / 2)) = (j : ℤ) + 1 := by
    rw [round_eq, Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  unfold integerPressure
  rw [hround]
  have hvol : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  fin_cases k <;> · push_cast; field_simp; ring

/-- Both ground states have weight `1 / 2`, and their densities tend to `p' (1 / 2) = 1 / 2`. -/
theorem twoGroundStates_concentration :
    Tendsto (fun j : ℕ => ∑ k : Fin 2, (1 / 2 : ℝ) *
      |((j + (k : ℕ) : ℤ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ) - 1 / 2|) atTop (𝓝 0) := by
  have hderiv : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (1 / 2) (1 / 2) := by
    have hpow := (hasDerivAt_pow 2 (1 / 2 : ℝ)).div_const 2
    norm_num at hpow ⊢
    exact hpow
  refine tendsto_sum_mul_abs_sub_of_zero_temp (Ω := fun _ : ℕ => Fin 2)
    (w := fun _ _ => 1 / 2) (pL := fun j => integerPressure (2 * j + 1))
    (X := fun j k => ((j + (k : ℕ) : ℤ) : ℝ) / ((2 * j + 1 : ℕ) : ℝ))
    (fun _ _ => by norm_num) (fun _ => by norm_num) hderiv tendsto_integerPressure ?_
  intro j k _ s
  have htrial := trial_le_integerPressure (Nat.succ_pos (2 * j)) (1 / 2 + s) (j + (k : ℕ))
  have hopt := integerPressure_half j k
  simp only [Nat.succ_eq_add_one] at htrial
  rw [hopt]
  linarith

end TwoGroundStates

end QuantumVDW.Concentration
