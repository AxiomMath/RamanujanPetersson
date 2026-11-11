module

public import RamanujanPetersson.EllipticCurve.Supersingular.HasseInvariant

/-!
# The Deuring polynomial

`H_m = ∑_{i=0}^{m} (m choose i)² Xⁱ` (`RamanujanPetersson.deuringPolynomial`). Elementary facts,
and **Igusa's theorem**: for a prime `p = 2m + 1` the reduction of `H_m` mod `p` has `m` distinct
roots in an algebraically closed field of characteristic `p`, none equal to `0` or `1`.

The proof of separability follows Igusa (1958) (see also Silverman, proof of V.4.1(b), and
Husemöller, §13.3): `H_m` is the hypergeometric polynomial `₂F₁(-m, -m; 1; X)`, so it satisfies
`X (1 - X) H'' + (1 + (2m - 1) X) H' - m² H = 0` over `ℤ`. A multiple root `λ₀` of `H_m` in
characteristic `p = 2m + 1` satisfies `λ₀ ≠ 0, 1`, and the equation then forces the Taylor
coefficients of `H_m` at `λ₀` to vanish up to order `m = deg H_m`, which is impossible.

## Main results

* `deuringPolynomial_ode`: the differential equation of `H_m`.
* `deuringPolynomial_map_roots_nodup`: Igusa's theorem, `H_m` mod `p` has no multiple roots.
* `card_deuringPolynomial_rootSet`: `H_m` has exactly `m` distinct roots in an algebraically closed
  field of characteristic `p = 2m + 1`.
-/

@[expose] public noncomputable section

open Polynomial

namespace RamanujanPetersson

/-- The `k`-th coefficient of `H_m` is `(m choose k)²`. -/
theorem coeff_deuringPolynomial (m k : ℕ) :
    (deuringPolynomial m).coeff k = ((m.choose k : ℤ)) ^ 2 := by
  simp only [deuringPolynomial, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  by_cases hk : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega), Finset.sum_eq_zero]
    · simp
    · intro b hb
      have : k ≠ b := by have := Finset.mem_range.1 hb; omega
      simp [this]

/-- `H_m(0) = 1`. -/
theorem deuringPolynomial_eval_zero (m : ℕ) : (deuringPolynomial m).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_deuringPolynomial]; simp

/-- `H_m(1) = (2m choose m)`. -/
theorem deuringPolynomial_eval_one (m : ℕ) :
    (deuringPolynomial m).eval 1 = ((2 * m).choose m : ℤ) := by
  have := Nat.sum_range_choose_sq m
  simp only [deuringPolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow,
    mul_one]
  rw [two_mul] at this ⊢
  exact_mod_cast this

/-- `H_m` has degree `m`. -/
theorem deuringPolynomial_natDegree (m : ℕ) : (deuringPolynomial m).natDegree = m := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_deuringPolynomial, Nat.choose_eq_zero_of_lt hN]; simp
  · rw [coeff_deuringPolynomial]; simp

/-- `H_m` is monic. -/
theorem deuringPolynomial_monic (m : ℕ) : (deuringPolynomial m).Monic := by
  rw [Monic, leadingCoeff, deuringPolynomial_natDegree, coeff_deuringPolynomial]; simp

/-- In any field, `H_m(0) = 1`; in particular `0` is not a root of `H_m`. -/
theorem deuringPolynomial_map_eval_zero {K : Type*} [Field K] (m : ℕ) :
    ((deuringPolynomial m).map (Int.castRingHom K)).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_deuringPolynomial]; simp

/-- For `p = 2m + 1` prime and `K` of characteristic `p`, `1` is not a root of `H_m`
(`H_m(1) = (2m choose m)` and `2m < p`). -/
theorem deuringPolynomial_map_eval_one_ne_zero {K : Type*} [Field K] (m : ℕ)
    [Fact (2 * m + 1).Prime] [CharP K (2 * m + 1)] :
    ((deuringPolynomial m).map (Int.castRingHom K)).eval 1 ≠ 0 := by
  have h : ((deuringPolynomial m).map (Int.castRingHom K)).eval 1 =
      (((2 * m).choose m : ℕ) : K) := by
    rw [eval_map, ← map_one (Int.castRingHom K), eval₂_at_apply,
      deuringPolynomial_eval_one]
    simp
  rw [h]
  intro h0
  have hdvd := (CharP.cast_eq_zero_iff K (2 * m + 1) _).1 h0
  have hp : (2 * m + 1).Prime := Fact.out
  have h2 : (2 * m).choose m * (Nat.factorial m * Nat.factorial m) = Nat.factorial (2 * m) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * m) (k := m) (by omega)
    rw [show 2 * m - m = m by omega] at this
    rw [← this]; ring
  have : (2 * m + 1) ∣ Nat.factorial (2 * m) := h2 ▸ Dvd.dvd.mul_right hdvd _
  have := (Nat.Prime.dvd_factorial hp).1 this
  omega

/-- `X * f'` has `k`-th coefficient `k * f_k`. -/
theorem coeff_X_mul_derivative {R : Type*} [CommRing R] (f : R[X]) (k : ℕ) :
    (X * derivative f).coeff k = (k : R) * f.coeff k := by
  cases k with
  | zero => simp
  | succ k => simp [coeff_X_mul, coeff_derivative]; ring

/-- `X² * f''` has `k`-th coefficient `k (k - 1) f_k`. -/
theorem coeff_X_sq_mul_derivative_derivative {R : Type*} [CommRing R] (f : R[X]) (k : ℕ) :
    (X ^ 2 * derivative (derivative f)).coeff k = (k : R) * ((k : R) - 1) * f.coeff k := by
  rcases k with _ | _ | k
  · simp
  · simp [pow_two, mul_assoc, coeff_X_mul]
  · simp [pow_two, mul_assoc, coeff_X_mul, coeff_derivative]; ring

/-- The Deuring differential equation over `ℤ`:
`X (1 - X) H'' + (1 + (2m - 1) X) H' - m² H = 0`. -/
theorem deuringPolynomial_ode (m : ℕ) :
    X * (1 - X) * derivative (derivative (deuringPolynomial m)) +
      (1 + C (2 * (m : ℤ) - 1) * X) * derivative (deuringPolynomial m) -
      C ((m : ℤ) ^ 2) * deuringPolynomial m = 0 := by
  have e : X * (1 - X) * derivative (derivative (deuringPolynomial m)) +
      (1 + C (2 * (m : ℤ) - 1) * X) * derivative (deuringPolynomial m) -
      C ((m : ℤ) ^ 2) * deuringPolynomial m =
      X * derivative (derivative (deuringPolynomial m)) -
      X ^ 2 * derivative (derivative (deuringPolynomial m)) + derivative (deuringPolynomial m) +
      C (2 * (m : ℤ) - 1) * (X * derivative (deuringPolynomial m)) -
      C ((m : ℤ) ^ 2) * deuringPolynomial m := by ring
  rw [e]
  ext k
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_X_mul_derivative,
    coeff_X_sq_mul_derivative_derivative, coeff_derivative, coeff_deuringPolynomial]
  by_cases hk : k ≤ m
  · have h1 : ((m.choose (k + 1) : ℕ) : ℤ) * (k + 1) = (m.choose k : ℕ) * ((m : ℤ) - k) := by
      have := Nat.choose_succ_right_eq m k
      have h2 : ((m - k : ℕ) : ℤ) = (m : ℤ) - k := by omega
      rw [← h2]; exact_mod_cast this
    linear_combination
      (((m.choose (k + 1) : ℕ) : ℤ) * (k + 1) + (m.choose k : ℕ) * ((m : ℤ) - k)) * h1
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The derivative commutes with the Taylor shift: `(taylor a f)' = taylor a f'`. -/
theorem derivative_taylor' {R : Type*} [CommRing R] (a : R) (f : R[X]) :
    derivative (taylor a f) = taylor a (derivative f) := by
  simp [taylor_apply, derivative_comp]

/-- If `P` satisfies `X (1 - X) P'' + (1 + (2m - 1) X) P' - m² P = 0`, `P(a) = P'(a) = 0`,
`a (1 - a) ≠ 0`, and `1, …, m` are nonzero in `K`, then the Taylor coefficients of `P` at `a` of
order `≤ m` vanish. -/
theorem taylor_coeff_eq_zero_of_ode {K : Type*} [Field K] (m : ℕ) (P : K[X])
    (hP : X * (1 - X) * derivative (derivative P) +
      (1 + C (2 * (m : K) - 1) * X) * derivative P - C ((m : K) ^ 2) * P = 0)
    (a : K) (ha : a * (1 - a) ≠ 0) (h0 : P.eval a = 0) (h1 : (derivative P).eval a = 0)
    (hk : ∀ k : ℕ, 0 < k → k ≤ m → (k : K) ≠ 0) :
    ∀ k ≤ m, (taylor a P).coeff k = 0 := by
  have hd : ∀ f : K[X], taylorAlgHom a (derivative f) = derivative (taylorAlgHom a f) :=
    fun f => (derivative_taylor' a f).symm
  have hC : ∀ x : K, taylorAlgHom a (C x) = C x := taylor_C a
  have hX : taylorAlgHom a X = X + C a := taylor_X a
  have hQ := congrArg (taylorAlgHom a) hP
  simp only [map_sub, map_add, map_mul, map_one, map_zero, map_pow, hd, hX, hC] at hQ
  have hP' : taylorAlgHom a P = taylor a P := rfl
  rw [hP'] at hQ
  set Q := taylor a P with hQdef
  have hQ' : C (a * (1 - a)) * derivative (derivative Q) +
      C (1 - a - a) * (X * derivative (derivative Q)) - X ^ 2 * derivative (derivative Q) +
      C (1 + (2 * (m : K) - 1) * a) * derivative Q +
      C (2 * (m : K) - 1) * (X * derivative Q) - C ((m : K) ^ 2) * Q = 0 := by
    simp only [map_mul, map_sub, map_add, map_one, map_pow, map_ofNat, map_natCast]
    simp only [map_ofNat, map_natCast] at hQ
    linear_combination hQ
  have hc : ∀ k : ℕ, a * (1 - a) * (Q.coeff (k + 2) * (k + 2) * (k + 1)) +
      (1 - a - a) * ((k : K) * (Q.coeff (k + 1) * (k + 1))) - (k : K) * ((k : K) - 1) * Q.coeff k +
      (1 + (2 * (m : K) - 1) * a) * (Q.coeff (k + 1) * (k + 1)) +
      (2 * (m : K) - 1) * ((k : K) * Q.coeff k) - (m : K) ^ 2 * Q.coeff k = 0 := by
    intro k
    have := congrArg (fun p => p.coeff k) hQ'
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, coeff_X_mul_derivative,
      coeff_X_sq_mul_derivative_derivative, coeff_derivative] at this
    push_cast at this
    linear_combination this
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkm
    match k, ih, hkm with
    | 0, _, _ => rw [taylor_coeff_zero]; exact h0
    | 1, _, _ => rw [taylor_coeff_one]; exact h1
    | j + 2, ih, hkm =>
      have e0 := ih j (by omega) (by omega)
      have e1 := ih (j + 1) (by omega) (by omega)
      have h := hc j
      rw [e0, e1] at h
      have n1 : ((j : K) + 1) ≠ 0 := by
        have := hk (j + 1) (by omega) (by omega); push_cast at this; exact this
      have n2 : ((j : K) + 2) ≠ 0 := by
        have := hk (j + 2) (by omega) (by omega); push_cast at this; exact this
      have : a * (1 - a) * (Q.coeff (j + 2) * ((j : K) + 2) * ((j : K) + 1)) = 0 := by
        linear_combination h
      simpa [ha, n1, n2] using this

/-- Igusa's theorem: for `p = 2m + 1` prime and `K` of characteristic `p`, the image of `H_m` in
`K[X]` has no multiple roots. -/
theorem deuringPolynomial_map_roots_nodup {K : Type*} [Field K] (m : ℕ)
    [Fact (2 * m + 1).Prime] [CharP K (2 * m + 1)] :
    ((deuringPolynomial m).map (Int.castRingHom K)).roots.Nodup := by
  classical
  set P := (deuringPolynomial m).map (Int.castRingHom K) with hPdef
  have hmon : P.Monic := (deuringPolynomial_monic m).map _
  have hnat : P.natDegree = m := by
    rw [hPdef, (deuringPolynomial_monic m).natDegree_map, deuringPolynomial_natDegree]
  have hP0 : P ≠ 0 := hmon.ne_zero
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  by_contra hlt
  push Not at hlt
  rw [count_roots, one_lt_rootMultiplicity_iff_isRoot hP0] at hlt
  obtain ⟨h0, h1⟩ := hlt
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := deuringPolynomial_map_eval_zero (K := K) m
    rw [← hPdef] at this
    simp [IsRoot, this] at h0
  have ha1 : a ≠ 1 := by
    rintro rfl
    exact deuringPolynomial_map_eval_one_ne_zero (K := K) m h0
  have ode : X * (1 - X) * derivative (derivative P) +
      (1 + C (2 * (m : K) - 1) * X) * derivative P - C ((m : K) ^ 2) * P = 0 := by
    have := congrArg (Polynomial.map (Int.castRingHom K)) (deuringPolynomial_ode m)
    simpa [hPdef, derivative_map, C_ofNat] using this
  have key := taylor_coeff_eq_zero_of_ode m P ode a
    (mul_ne_zero ha0 (sub_ne_zero.2 (Ne.symm ha1))) h0 h1 (by
      intro k hk0 hkm h
      have := (CharP.cast_eq_zero_iff K (2 * m + 1) k).1 h
      have := Nat.le_of_dvd hk0 this
      omega) m le_rfl
  rw [← hnat, coeff_taylor_natDegree, leadingCoeff, hmon.coeff_natDegree] at key
  exact one_ne_zero key

/-- For `p = 2m + 1` prime and `K` algebraically closed of characteristic `p`, `H_m` has exactly
`m` distinct roots in `K`. -/
theorem card_deuringPolynomial_rootSet {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    (m : ℕ) [Fact (2 * m + 1).Prime] [CharP K (2 * m + 1)] :
    ((deuringPolynomial m).map (Int.castRingHom K)).roots.toFinset.card = m := by
  have hmon : ((deuringPolynomial m).map (Int.castRingHom K)).Monic :=
    (deuringPolynomial_monic m).map _
  have hnat : ((deuringPolynomial m).map (Int.castRingHom K)).natDegree = m := by
    rw [(deuringPolynomial_monic m).natDegree_map, deuringPolynomial_natDegree]
  rw [Multiset.toFinset_card_of_nodup (deuringPolynomial_map_roots_nodup m),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, hnat]

end RamanujanPetersson
