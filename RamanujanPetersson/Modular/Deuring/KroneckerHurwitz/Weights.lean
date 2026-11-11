module

public import RamanujanPetersson.Modular.Basic

/-!
# Kronecker–Hurwitz relation: weights and the local identity

Tuples `x = (p, q, k, j)` encode integer matrices `[[j - p, -q], [k, j]]` of determinant
`kq - jp + j²`. `wt p k q` is the weight of the half-reduced form `[k, p, q]` (`0 ≤ p ≤ k ≤ q`,
weights `1/2` on each boundary, `1/4` and `1/6` at the corners), `kap p q k` the weight of the cone
`{p ≤ k, q ≥ k}` of the Popa–Zagier tessellation, and the local identity expresses the cone as a
triangle, its reflected triangle and two sub-cones.

## Main definitions

* `KH.wt`: the weight of the half-reduced form `[k, p, q]`.
* `KH.kap`: the weight of the cone `{p ≤ k, q ≥ k}`.

## Main results

* `KH.local_id`: for `k, j > 0`, `kap p q k` equals
  `wt p k q + wt (q - k) j (j - p) + kap (p + k) (p - j + q) k + kap (p + q) q (k + j)`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

/-- The weight `wt p k q` of the half-reduced form `[k, p, q]`: `0` unless `0 ≤ p ≤ k ≤ q`, `1/6`
if `p = k = q`, and otherwise `(1/2)^e`, where `e` is the number of the equalities `p = 0`,
`p = k`, `k = q` that hold. -/
def wt (p k q : ℤ) : ℚ :=
  if 0 ≤ p ∧ p ≤ k ∧ k ≤ q then
    (if p = k ∧ k = q then 1 / 6 else
      (1 / 2 : ℚ) ^ ((if p = 0 then 1 else 0) + (if p = k then 1 else 0) +
        (if k = q then 1 else 0)))
  else 0

/-- The weight `kap p q k` of the cone `{p ≤ k, q ≥ k}`: `0` unless `p ≤ k ≤ q`, `1/6` if
`p = k = q`, `1/2` if exactly one of `p = k`, `k = q` holds, and `1` otherwise. -/
def kap (p q k : ℤ) : ℚ :=
  if p ≤ k ∧ k ≤ q then
    (if p = k ∧ k = q then 1 / 6 else if p = k ∨ k = q then 1 / 2 else 1)
  else 0

set_option maxHeartbeats 1000000 in
-- the 243-case split below, each case closed by `omega` or `simp`, needs more than the default
/-- The local identity: for `k, j > 0`, `kap p q k` equals
`wt p k q + wt (q - k) j (j - p) + kap (p + k) (p - j + q) k + kap (p + q) q (k + j)`. -/
theorem local_id (p q k j : ℤ) (hk : 0 < k) (hj : 0 < j) :
    kap p q k = wt p k q + wt (q - k) j (j - p) + kap (p + k) (p - j + q) k +
      kap (p + q) q (k + j) := by
  rcases lt_trichotomy p 0 with h1 | h1 | h1 <;> rcases lt_trichotomy p k with h2 | h2 | h2 <;>
  rcases lt_trichotomy q k with h3 | h3 | h3 <;>
  rcases lt_trichotomy (q - k) j with h4 | h4 | h4 <;>
  rcases lt_trichotomy (p + q) (k + j) with h5 | h5 | h5 <;>
  first | omega | (simp (disch := omega) [wt, kap, ite_eq_left, ite_eq_right]; try norm_num)

end RamanujanPetersson.KH
