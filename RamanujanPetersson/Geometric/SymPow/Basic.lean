module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# The matrix of the action of `GL₂` on binary forms of degree `k`

A `2 × 2` matrix `g` acts on the binary forms of degree `k` by the linear substitution
`x ↦ g₀₀ x + g₁₀ y`, `y ↦ g₀₁ x + g₁₁ y`; `symPowMatrix k g` is its matrix in the basis
`xⁱ y^(k-i)`, `i ≤ k`. It is multiplicative and sends `1` to `1`.

## Main definitions

* `substAlg g`: the substitution algebra homomorphism of `g`.
* `symPowMatrix k g`: the matrix of `g` acting on binary forms of degree `k`.

## Main results

* `symPowMatrix_mul`: `symPowMatrix k (g * h) = symPowMatrix k g * symPowMatrix k h`.
* `symPowMatrix_one`: `symPowMatrix k 1 = 1`.
-/

@[expose] public noncomputable section

open MvPolynomial Matrix

namespace RamanujanPetersson

namespace SymPow

variable {R : Type*} [CommRing R]

/-- The exponent vector of `xⁱ y^(k-i)`. -/
def expo (k i : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 (k - i)

/-- `x^i y^(k-i)`. -/
def monoP (R : Type*) [CommRing R] (k i : ℕ) : MvPolynomial (Fin 2) R := X 0 ^ i * X 1 ^ (k - i)

/-- Image of the `j`-th variable under the substitution given by `g`. -/
def lin (g : Matrix (Fin 2) (Fin 2) R) (j : Fin 2) : MvPolynomial (Fin 2) R :=
  C (g 0 j) * X 0 + C (g 1 j) * X 1

/-- The substitution algebra homomorphism. -/
def substAlg (g : Matrix (Fin 2) (Fin 2) R) : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
  aeval (lin g)

/-- The matrix of `g` acting on binary forms of degree `k`. -/
def symPowMatrix (k : ℕ) (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin (k+1)) (Fin (k+1)) R :=
  fun i j => (substAlg g (monoP R k j)).coeff (expo k i)

/-- `xⁱ y^(k-i)` is the monomial with exponent vector `expo k i`. -/
lemma monoP_eq (k i : ℕ) : monoP R k i = monomial (expo k i) 1 := by
  simp [monoP, expo, X_pow_eq_monomial, monomial_mul_monomial]

/-- `substAlg g (xⁱ y^(k-i)) = (lin g 0)ⁱ (lin g 1)^(k-i)`. -/
lemma substAlg_monoP (g : Matrix (Fin 2) (Fin 2) R) (k i : ℕ) :
    substAlg g (monoP R k i) = lin g 0 ^ i * lin g 1 ^ (k - i) := by
  simp [monoP, substAlg]

/-- For `i ≤ k`, the exponent vector `expo k i` has degree `k`. -/
lemma degree_expo {k i : ℕ} (h : i ≤ k) : Finsupp.degree (expo k i) = k := by
  simp [Finsupp.degree_eq_sum, expo, Fin.sum_univ_two]; omega

/-- For `i, j ≤ k`, `expo k i = expo k j` implies `i = j`. -/
lemma expo_injective {k i j : ℕ} (_hi : i ≤ k) (_hj : j ≤ k) (h : expo k i = expo k j) : i = j := by
  have := congrArg (fun f => f 0) h
  simpa [expo] using this

/-- `lin g j` is homogeneous of degree `1`. -/
lemma isHomogeneous_lin (g : Matrix (Fin 2) (Fin 2) R) (j : Fin 2) :
    (lin g j).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

/-- For `i ≤ k`, `substAlg g (xⁱ y^(k-i))` is homogeneous of degree `k`. -/
lemma isHomogeneous_substAlg_monoP (g : Matrix (Fin 2) (Fin 2) R) {k i : ℕ} (hi : i ≤ k) :
    (substAlg g (monoP R k i)).IsHomogeneous k := by
  rw [substAlg_monoP]
  have := ((isHomogeneous_lin g 0).pow i).mul ((isHomogeneous_lin g 1).pow (k - i))
  convert this using 1; omega

/-- A homogeneous polynomial `p` of degree `k` in two variables is `∑_{i ≤ k} cᵢ xⁱ y^(k-i)`, where
`cᵢ` is the coefficient of `xⁱ y^(k-i)` in `p`. -/
lemma expand {k : ℕ} {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k) :
    p = ∑ i : Fin (k+1), C (p.coeff (expo k i)) * monoP R k i := by
  ext d
  simp only [monoP_eq, coeff_sum, coeff_C_mul, coeff_monomial]
  by_cases hd : d 0 + d 1 = k
  · rw [Finset.sum_eq_single ⟨d 0, by omega⟩]
    · have : expo k (d 0) = d := by
        ext a; fin_cases a <;> simp [expo]; omega
      simp [this]
    · intro b _ hb
      have : expo k b ≠ d := by
        intro h; apply hb; apply Fin.ext
        have := congrArg (fun f => f 0) h
        simpa [expo] using this
      simp [this.symm]
    · simp
  · rw [hp.coeff_eq_zero (by simpa [Finsupp.degree_eq_sum, Fin.sum_univ_two] using hd)]
    symm; apply Finset.sum_eq_zero
    intro b _
    have : expo k b ≠ d := by
      intro h; apply hd
      have h0 := congrArg (fun f => f 0) h
      have h1 := congrArg (fun f => f 1) h
      simp [expo] at h0 h1; have := b.2; omega
    simp [this.symm]

/-- `substAlg g ∘ substAlg h = substAlg (g * h)`. -/
lemma substAlg_mul (g h : Matrix (Fin 2) (Fin 2) R) :
    (substAlg g).comp (substAlg h) = substAlg (g * h) := by
  apply MvPolynomial.algHom_ext
  intro j
  simp only [AlgHom.comp_apply, substAlg, aeval_X, lin, map_add, map_mul, aeval_C,
    algebraMap_eq, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- `symPowMatrix k (g * h) = symPowMatrix k g * symPowMatrix k h`. -/
lemma symPowMatrix_mul (k : ℕ) (g h : Matrix (Fin 2) (Fin 2) R) :
    symPowMatrix k (g * h) = symPowMatrix k g * symPowMatrix k h := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [symPowMatrix]
  rw [← substAlg_mul, AlgHom.comp_apply]
  have e := expand (isHomogeneous_substAlg_monoP h (Nat.lt_succ_iff.mp j.2))
  conv_lhs => rw [e]
  simp only [map_sum, coeff_sum, map_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : substAlg g (C ((substAlg h (monoP R k j)).coeff (expo k l))) =
      C ((substAlg h (monoP R k j)).coeff (expo k l)) := by
    simp [substAlg]
  rw [this, coeff_C_mul, mul_comm]

/-- `substAlg 1` is the identity. -/
lemma substAlg_one : substAlg (1 : Matrix (Fin 2) (Fin 2) R) = AlgHom.id R _ := by
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j <;> simp [substAlg, lin]

/-- `symPowMatrix k 1 = 1`. -/
lemma symPowMatrix_one (k : ℕ) : symPowMatrix k (1 : Matrix (Fin 2) (Fin 2) R) = 1 := by
  ext i j
  simp only [symPowMatrix, substAlg_one, AlgHom.id_apply, monoP_eq, coeff_monomial,
    Matrix.one_apply]
  have hi := Nat.lt_succ_iff.mp i.2
  have hj := Nat.lt_succ_iff.mp j.2
  by_cases h : i = j
  · subst h; simp
  · have : expo k i ≠ expo k j := fun hh => h (Fin.ext (expo_injective hi hj hh))
    simp [this, h]

end SymPow

end RamanujanPetersson
