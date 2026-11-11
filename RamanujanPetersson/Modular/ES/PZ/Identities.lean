module

public import RamanujanPetersson.Modular.ES.PZ.Region
public import RamanujanPetersson.Modular.ES.PZ.IdentBounds
public import RamanujanPetersson.Modular.ES.PZ.IdentUpper
public import RamanujanPetersson.Modular.ES.PZ.IdentB1
public import RamanujanPetersson.Modular.ES.PZ.IdentB2
public import RamanujanPetersson.Modular.ES.PZ.IdentTwelve

/-!
# Pointwise identities for the Popa–Zagier coefficient functions

Identities and support bounds for the coefficient functions `pzFun`, `pzE`, `pzH`, `pzX`, `pzY`,
`pzZ` of a matrix `[[a, b], [c, d]]` with integer entries, from Lemma 5 and Theorem 4(a) of
Popa–Zagier (arXiv:1711.00327). The identities `pzFun_twelve`, `pzFun_B1`, `pzFun_B2` hold for all
integer entries, with no hypothesis on the determinant.

## Main results

* `pzFun_twelve`: Lemma 5(b), eq. (12) = eq. (13), as functions on `±`-classes.
* `pzFun_B1`, `pzFun_B2`: the two pointwise identities that make up property (B).
* `pzHat_upper_sum`: property (A) on the `T`-orbit of an upper triangular matrix.
* `pzFun_bound`: Lemma 5(a), at determinant `n ≥ 1` the support of `pzFun` consists of matrices
  with entries bounded by `n` in absolute value.
-/

@[expose] public section

namespace RamanujanPetersson

/-- **Lemma 5(b)** (eq. (12) = eq. (13)): `T̃ = -E + H + (X - SXS) + (Y - U²YU) + (Z - U²ZU)` as
functions on `±`-classes. -/
theorem pzFun_twelve (M : Mat2) :
    pzHat pzFun M = -pzHat pzE M + pzHat pzH M
      + (pzHat pzX M - pzHat pzX (matSinv * M * matSinv))
      + (pzHat pzY M - pzHat pzY (matUinv * matUinv * M * matUinv))
      + (pzHat pzZ M - pzHat pzZ (matUinv * matUinv * M * matUinv)) := by
  exact pzFun_twelve_main M

/-- Property (B), first half, pointwise: the coefficients of `T̃ (1 + S)` are invariant under left
multiplication by `U` (Theorem 4(a), first line of (14)). -/
theorem pzFun_B1 (N : Mat2) :
    pzHat pzFun (matUinv * N) + pzHat pzFun (matUinv * N * matSinv)
      = pzHat pzFun N + pzHat pzFun (N * matSinv) := by
  exact pzFun_B1_main N

/-- Property (B), second half, pointwise: the coefficients of `T̃ (1 + U + U²)` are invariant under
left multiplication by `S` (second line of (14)). -/
theorem pzFun_B2 (N : Mat2) :
    pzHat pzFun (matSinv * N) + pzHat pzFun (matSinv * N * matUinv)
        + pzHat pzFun (matSinv * N * (matUinv * matUinv))
      = pzHat pzFun N + pzHat pzFun (N * matUinv) + pzHat pzFun (N * (matUinv * matUinv)) := by
  exact pzFun_B2_main N

/-- Property (A) on an upper triangular `T`-orbit: for `M = [[a, b], [0, d]]` with `a, d > 0`,
`∑ᶠ k : ℤ, (T̃̂(TᵏM) - T̃̂(S⁻¹TᵏM)) = 1`, where `T̃̂ = pzHat pzFun`. -/
theorem pzHat_upper_sum (a d b : ℤ) (ha : 0 < a) (hd : 0 < d) :
    ∑ᶠ k : ℤ, (pzHat pzFun !![a, b + k * d; 0, d]
        - pzHat pzFun (matSinv * !![a, b + k * d; 0, d])) = 1 := by
  exact pzHat_upper_sum' a d b ha hd

/-- If `pzFun M ≠ 0` then `M = [[a, b], [c, d]]` has `c > 0`, or `c = 0` and `a > 0`. -/
theorem pzFun_normalized {M : Mat2} (h : pzFun M ≠ 0) : 0 < M 1 0 ∨ (M 1 0 = 0 ∧ 0 < M 0 0) := by
  exact pzFun_normalized' h

/-- Lemma 5(a): if `det M = n ≥ 1` and `pzFun M ≠ 0`, every entry of `M` has absolute value at most
`n`. -/
theorem pzFun_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzFun M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzFun_bound' hn hM h i j

/-- If `det M = n ≥ 1` and `pzE M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzE_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzE M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzE_bound' hn hM h i j

/-- If `det M = n ≥ 1` and `pzH M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzH_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzH M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzH_bound' hn hM h i j

/-- If `det M = n ≥ 1` and `pzX M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzX_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzX M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzX_bound' hn hM h i j

/-- If `det M = n ≥ 1` and `pzY M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzY_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzY M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzY_bound' hn hM h i j

/-- If `det M = n ≥ 1` and `pzZ M ≠ 0`, every entry of `M` has absolute value at most `n`. -/
theorem pzZ_bound {n : ℕ} (hn : 1 ≤ n) {M : Mat2} (hM : M.det = n) (h : pzZ M ≠ 0)
    (i j : Fin 2) : |M i j| ≤ n := by
  exact pzZ_bound' hn hM h i j

/-- `E` is supported on elliptic matrices with `c > 0`: if `pzE M ≠ 0` then `(tr M)² < 4 det M` and
`0 < M 1 0`. -/
theorem pzE_ne_zero {M : Mat2} (h : pzE M ≠ 0) : M.trace ^ 2 < 4 * M.det ∧ 0 < M 1 0 := by
  exact pzE_ne_zero' h

/-- `H` is supported on `[[a, b], [0, d]]` with `a > 0` and `0 ≤ b ≤ d - a`. -/
theorem pzH_ne_zero {M : Mat2} (h : pzH M ≠ 0) :
    M 1 0 = 0 ∧ 0 < M 0 0 ∧ 0 ≤ M 0 1 ∧ M 0 1 ≤ M 1 1 - M 0 0 := by
  exact pzH_ne_zero' h

/-- `pzH` takes the value `1/6` at a positive scalar matrix `[[a, 0], [0, a]]`. -/
theorem pzH_scalar (a : ℤ) (ha : 0 < a) : pzH !![a, 0; 0, a] = 1 / 6 := by
  exact pzH_scalar' a ha

end RamanujanPetersson
