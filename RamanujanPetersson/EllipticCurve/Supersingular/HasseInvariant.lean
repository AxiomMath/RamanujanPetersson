module

public import Mathlib
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic

/-!
# The Hasse invariant of a Weierstrass curve

For a prime `p` and a Weierstrass curve `W` over a commutative ring `R`, the *Hasse invariant*
`W.hasseInvariant p` is the coefficient of `X ^ (p - 1)` in `Ψ₂Sq ^ ((p - 1) / 2)`, where
`Ψ₂Sq = 4X³ + b₂X² + 2b₄X + b₆` is Mathlib's `WeierstrassCurve.Ψ₂Sq` (the square of the
`2`-division polynomial `2y + a₁x + a₃`). For `y² = f(x)` this is `4 ^ ((p - 1) / 2)` times the
classical Hasse invariant, the coefficient of `x ^ (p - 1)` in `f ^ ((p - 1) / 2)` (Silverman, *The
Arithmetic of Elliptic Curves*, V.4.1).

## Main definitions

* `RamanujanPetersson.deuringPolynomial`: the Deuring polynomial `H_m = ∑ᵢ (m choose i)² Xⁱ`.
* `WeierstrassCurve.hasseInvariant`: the Hasse invariant of a Weierstrass curve.
* `WeierstrassCurve.legendre`: the Legendre curve `y² = x (x - 1) (x - λ)`.

## Main results

* `WeierstrassCurve.hasseInvariant_variableChange`: in characteristic `p`, a change of variables
  multiplies the Hasse invariant by `u⁻¹ ^ (p - 1)`.
* `WeierstrassCurve.hasseInvariant_legendre`: the Hasse invariant of the Legendre curve
  `y² = x (x - 1) (x - λ)` is `(-4) ^ m · H_m(λ)`, `m = (p - 1) / 2`, where
  `H_m = ∑ᵢ (m choose i)² Xⁱ` is the Deuring polynomial.
-/

@[expose] public noncomputable section

open Polynomial

namespace RamanujanPetersson

/-- The Deuring polynomial `H_m = ∑_{i=0}^{m} (m choose i)² Xⁱ ∈ ℤ[X]`. For an odd prime
`p = 2m + 1`, its roots in characteristic `p` are the Legendre parameters `λ` of the supersingular
curves `y² = x (x - 1) (x - λ)` (Silverman V.4.1(b)). -/
def deuringPolynomial (m : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range (m + 1), C ((m.choose i : ℤ) ^ 2) * X ^ i

end RamanujanPetersson

namespace WeierstrassCurve

variable {R : Type*} [CommRing R]

/-- The Hasse invariant of `W` at `p`: the coefficient of `X ^ (p - 1)` in
`W.Ψ₂Sq ^ ((p - 1) / 2)`. -/
def hasseInvariant (p : ℕ) (W : WeierstrassCurve R) : R :=
  (W.Ψ₂Sq ^ ((p - 1) / 2)).coeff (p - 1)

/-- The Legendre curve `y² = x (x - 1) (x - λ)` (TauCeti's `freyCurve 1 (-λ)`). -/
abbrev legendre (l : R) : WeierstrassCurve R :=
  TauCeti.freyCurve 1 (-l)

/-- Over a commutative ring of prime characteristic `p`, the coefficient of `X ^ (p - 1)` of a
polynomial of degree `< 2 * p - 1` is unchanged by the translation `X ↦ X + r`. -/
theorem coeff_pred_comp_X_add_C {p : ℕ} [Fact p.Prime] [CharP R p] (g : R[X])
    (hg : g.natDegree < 2 * p - 1) (r : R) :
    (g.comp (X + C r)).coeff (p - 1) = g.coeff (p - 1) := by
  have hp := (Fact.out : p.Prime)
  have hp2 := hp.two_le
  conv_lhs => rw [g.as_sum_range' _ hg]
  simp only [← C_mul_X_pow_eq_monomial, sum_comp, mul_comp, C_comp, X_pow_comp,
    finsetSum_coeff, coeff_C_mul, coeff_X_add_C_pow]
  rw [Finset.sum_eq_single (p - 1)]
  · simp
  · intro i hi hne
    rcases lt_or_gt_of_ne hne with h | h
    · simp [Nat.choose_eq_zero_of_lt h]
    · have hd : p ∣ i.choose (p - 1) := by
        apply hp.dvd_choose (by omega) (by simp at hi; omega) (by omega)
      have : ((i.choose (p - 1) : ℕ) : R) = 0 := (CharP.cast_eq_zero_iff R p _).2 hd
      simp [this]
  · intro h; simp at h; omega

/-- Under a change of variables `C = (u, r, s, t)`, `(C • W).Ψ₂Sq = u⁻⁶ · W.Ψ₂Sq (u² X + r)`. -/
theorem Ψ₂Sq_variableChange (W : WeierstrassCurve R) (C : VariableChange R) :
    (C • W).Ψ₂Sq = Polynomial.C (((C.u⁻¹ : Rˣ) : R) ^ 6) *
      W.Ψ₂Sq.comp (Polynomial.C (((C.u : Rˣ) : R) ^ 2) * X + Polynomial.C C.r) := by
  have h : Polynomial.C (((C.u⁻¹ : Rˣ) : R)) * Polynomial.C (((C.u : Rˣ) : R)) = 1 := by
    rw [← map_mul]; simp
  simp only [Ψ₂Sq, variableChange_b₂, variableChange_b₄, variableChange_b₆, add_comp, mul_comp,
    C_comp, X_comp, pow_comp, ofNat_comp, map_mul, map_add, map_pow, map_ofNat]
  generalize Polynomial.C (((C.u⁻¹ : Rˣ) : R)) = V at h
  generalize Polynomial.C (((C.u : Rˣ) : R)) = U at h
  linear_combination (V * U + 1) * (-4 * X ^ 3 * (V^4 * U^4 + V^2 * U^2 + 1)
    - (Polynomial.C W.b₂ + 12 * Polynomial.C C.r) * X ^ 2 * V ^ 2 * (V^2 * U^2 + 1)
    - 2 * V ^ 4 * (Polynomial.C W.b₄ + Polynomial.C C.r * Polynomial.C W.b₂ +
      6 * Polynomial.C C.r ^ 2) * X) * h

/-- In characteristic `p`, a change of variables `C = (u, r, s, t)` multiplies the Hasse invariant
by `u⁻¹ ^ (p - 1)`. -/
theorem hasseInvariant_variableChange {p : ℕ} [Fact p.Prime] [CharP R p]
    (W : WeierstrassCurve R) (C : VariableChange R) :
    (C • W).hasseInvariant p = ((C.u⁻¹ : Rˣ) : R) ^ (p - 1) * W.hasseInvariant p := by
  have hp := (Fact.out : p.Prime)
  rcases hp.eq_two_or_odd' with rfl | ⟨k, hk⟩
  · simp [hasseInvariant, coeff_one]
  have hdeg : (W.Ψ₂Sq ^ ((p - 1) / 2)).natDegree < 2 * p - 1 := by
    have h3 : W.Ψ₂Sq.natDegree ≤ 3 := by unfold Ψ₂Sq; compute_degree
    have := natDegree_pow_le (p := W.Ψ₂Sq) (n := (p - 1) / 2)
    have := Nat.mul_le_mul_left ((p - 1) / 2) h3
    omega
  have hm : (C • W).Ψ₂Sq ^ ((p - 1) / 2) =
      Polynomial.C (((C.u⁻¹ : Rˣ) : R) ^ (6 * ((p - 1) / 2))) *
        ((W.Ψ₂Sq ^ ((p - 1) / 2)).comp (X + Polynomial.C C.r)).comp
          (Polynomial.C (((C.u : Rˣ) : R) ^ 2) * X) := by
    rw [Ψ₂Sq_variableChange, mul_pow, ← C_pow, ← pow_mul, ← pow_comp, comp_assoc]
    congr 2
    simp
  have hv : ((C.u⁻¹ : Rˣ) : R) * (C.u : Rˣ) = 1 := by simp
  unfold hasseInvariant
  rw [hm, coeff_C_mul, comp_C_mul_X_coeff, coeff_pred_comp_X_add_C _ hdeg]
  have e : p - 1 = 2 * k := by omega
  have e2 : (p - 1) / 2 = k := by omega
  rw [e2, e]
  calc _ = ((C.u⁻¹ : Rˣ) : R) ^ (2 * k) * (((C.u⁻¹ : Rˣ) : R) * (C.u : Rˣ)) ^ (4 * k) *
        (W.Ψ₂Sq ^ k).coeff (2 * k) := by ring
    _ = _ := by rw [hv]; simp

/-- `Ψ₂Sq` of the Legendre curve is `4 X (X - 1) (X - λ)`. -/
theorem Ψ₂Sq_legendre (l : R) :
    (legendre l).Ψ₂Sq =
      Polynomial.C 4 * (X * ((X + Polynomial.C (-1)) * (X + Polynomial.C (-l)))) := by
  simp [Ψ₂Sq, b₂, b₄, b₆, map_ofNat]
  ring

/-- The middle coefficient of `((X - 1) (X - λ)) ^ m`: `(-1) ^ m ∑ᵢ (m choose i) ^ 2 λⁱ`. -/
theorem coeff_legendre_pow (l : R) (m : ℕ) :
    (((X + Polynomial.C (-1 : R)) * (X + Polynomial.C (-l))) ^ m).coeff m =
      (-1) ^ m * ∑ i ∈ Finset.range (m + 1), ((m.choose i : ℕ) : R) ^ 2 * l ^ i := by
  rw [mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
  simp only [coeff_X_add_C_pow]
  have h1 : m - (m - i) = i := by omega
  rw [h1, Nat.choose_symm hi]
  have : (-1 : R) ^ (m - i) * (-l) ^ i = (-1) ^ m * l ^ i := by
    have : (-1 : R) ^ m = (-1) ^ (m - i) * (-1) ^ i := by rw [← pow_add]; congr 1; omega
    rw [this, neg_pow l i]; ring
  linear_combination (((m.choose i : ℕ) : R) ^ 2) * this

/-- For odd `p`, the Hasse invariant of the Legendre curve `y² = x (x - 1) (x - λ)` is
`(-4) ^ m · H_m(λ)` with `m = (p - 1) / 2` (Silverman V.4.1(b)). -/
theorem hasseInvariant_legendre {p : ℕ} (hp : Odd p) (l : R) :
    (legendre l).hasseInvariant p =
      (-4) ^ ((p - 1) / 2) *
        ((RamanujanPetersson.deuringPolynomial ((p - 1) / 2)).map (Int.castRingHom R)).eval l := by
  obtain ⟨k, hk⟩ := hp
  have e : p - 1 = 2 * k := by omega
  have e2 : (p - 1) / 2 = k := by omega
  rw [e2]
  unfold hasseInvariant
  rw [e2, e, Ψ₂Sq_legendre, mul_pow, mul_pow, ← C_pow, coeff_C_mul, show 2 * k = k + k by ring,
    coeff_X_pow_mul, coeff_legendre_pow]
  simp [RamanujanPetersson.deuringPolynomial, Polynomial.map_sum, eval_finsetSum, neg_pow (4 : R)]
  ring

end WeierstrassCurve
