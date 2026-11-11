module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import RamanujanPetersson.Weil.LinearAlgebra.Charpoly.PointCountPositivity
public import RamanujanPetersson.Weil.LinearAlgebra.Charpoly.DualCharpolyTransfer
public import StacksFrontier.RingTheory.PowerSeries.LogDerivative
public import StacksFrontier.RingTheory.PowerSeries.ZetaRationality

/-!
# Characteristic polynomials in dimension two

## Main results

* `coeff_logDerivative_charpoly_reverse`: the `m`-th coefficient of the logarithmic derivative of
  `det(1 - tφ)` is `-tr(φ^m)`.
* `charpoly_eq_of_finrank_two`: `charpoly ψ = X² - tr ψ X + det ψ` in dimension two.
* `det_eq_of_isCharpolyDual`: `det φ = c` for a two-dimensional `φ` whose characteristic polynomial
  is `c`-self-dual, with the square roots of `c` of even multiplicity.
-/

@[expose] public section

open Polynomial

namespace RamanujanPetersson

section Reverse

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The reverse of `∏ (X - a)` is `∏ (1 - a X)`. -/
theorem reverse_multiset_prod_X_sub_C' (s : Multiset R) :
    ((s.map fun a => Polynomial.X - C a).prod).reverse =
      (s.map fun a => 1 - C a * Polynomial.X).prod := by
  have h1 : (1 : R[X]).reverse = 1 := by simpa using reverse_C (1 : R)
  induction s using Multiset.induction_on with
  | empty => simpa using h1
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons,
      Multiset.prod_cons]
    congr 1
    have hX : (Polynomial.X : R[X]).reverse = 1 := by
      rw [← one_mul Polynomial.X, reverse_mul_X, h1]
    rw [sub_eq_add_neg, ← C_neg, reverse_add_C, hX, natDegree_X, pow_one, C_neg]
    ring

omit [IsDomain R] in
/-- Reversing commutes with an injective change of coefficients. -/
theorem reverse_map_of_injective' {S : Type*} [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) (p : R[X]) : (p.map φ).reverse = p.reverse.map φ := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hφ, reflect_map]

end Reverse

open PowerSeries in
/-- The coefficient of `t ^ m`, `m ≠ 0`, of the logarithmic derivative of `∏_{a ∈ s} (1 - a t)`
is `-∑_{a ∈ s} a ^ m`. -/
theorem coeff_logDerivative_multiset_prod_one_sub_C_mul_X' {R : Type*} [CommRing R]
    (s : Multiset R) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.coeff m (logDerivative (s.map fun a => (1 - PowerSeries.C a * PowerSeries.X :
      R⟦X⟧)).prod) = -(s.map (· ^ m)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 : PowerSeries.constantCoeff (1 - PowerSeries.C a * PowerSeries.X : R⟦X⟧) = 1 := by
      simp
    have h2 : PowerSeries.constantCoeff
        (s.map fun a => (1 - PowerSeries.C a * PowerSeries.X : R⟦X⟧)).prod = 1 := by
      rw [map_multiset_prod, Multiset.map_map]
      simp
    rw [Multiset.map_cons, Multiset.prod_cons, logDerivative_mul h1 h2, map_add, ih,
      coeff_logDerivative_one_sub_C_mul_X]
    simp only [hm, ↓reduceIte, Multiset.map_cons, Multiset.sum_cons]
    ring

/-- The `m`-th coefficient of the logarithmic derivative of `det (1 - t φ)` is `-tr (φ ^ m)`. -/
theorem coeff_logDerivative_charpoly_reverse {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (φ : Module.End K V) {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.coeff m (PowerSeries.logDerivative
      ((φ.charpoly.reverse : K[X]) : PowerSeries K)) = -LinearMap.trace K V (φ ^ m) := by
  let L := AlgebraicClosure K
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hc : PowerSeries.constantCoeff ((φ.charpoly.reverse : K[X]) : PowerSeries K) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
      coeff_zero_reverse, φ.charpoly_monic.leadingCoeff]
  apply hinj
  rw [← PowerSeries.coeff_map, ← PowerSeries.logDerivative_map _ hc,
    ← Polynomial.polynomial_map_coe, map_neg,
    LinearMap.map_trace_pow_eq_sum_roots_charpoly_map_pow]
  have hsplit : φ.charpoly.map (algebraMap K L) =
      ((φ.charpoly.map (algebraMap K L)).roots.map fun a => Polynomial.X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (φ.charpoly_monic.map _)
      IsAlgClosed.card_roots_eq_natDegree).symm
  have hrev : (φ.charpoly.reverse).map (algebraMap K L) =
      (((φ.charpoly.map (algebraMap K L)).roots.map fun a => 1 - C a * Polynomial.X)).prod := by
    rw [← reverse_map_of_injective' hinj, hsplit, reverse_multiset_prod_X_sub_C',
      roots_multiset_prod_X_sub_C]
  rw [hrev, ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map,
    ← coeff_logDerivative_multiset_prod_one_sub_C_mul_X' _ hm]
  congr 3
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [Polynomial.coe_C, Polynomial.coe_X]

/-- In dimension two, `charpoly ψ = X² - tr ψ X + det ψ`. -/
theorem charpoly_eq_of_finrank_two {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (hV : Module.finrank K V = 2) (ψ : Module.End K V) :
    haveI : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
    ψ.charpoly = Polynomial.X ^ 2 - C (LinearMap.trace K V ψ) * Polynomial.X +
      C (LinearMap.det ψ) := by
  haveI : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq K V hV
  rw [← LinearMap.charpoly_toMatrix ψ b, Matrix.charpoly_fin_two,
    ← LinearMap.trace_eq_matrix_trace K b, LinearMap.det_toMatrix]

/-- A two-dimensional endomorphism whose characteristic polynomial is `c`-self-dual, with the
square roots of `c` of even multiplicity, has determinant `c`. -/
theorem det_eq_of_isCharpolyDual {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hV : Module.finrank K V = 2) (φ : Module.End K V)
    (c : K) (hdet : LinearMap.det φ ≠ 0)
    (hdual : Weil.Polynomial.IsCharpolyDual (AlgebraicClosure K) c φ.charpoly φ.charpoly)
    (heven : ∀ γ : AlgebraicClosure K, γ ^ 2 = algebraMap K (AlgebraicClosure K) c →
      Even ((φ.charpoly.map (algebraMap K (AlgebraicClosure K))).rootMultiplicity γ)) :
    LinearMap.det φ = c := by
  let L := AlgebraicClosure K
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  set χ := φ.charpoly.map (algebraMap K L) with hχ
  set c' := algebraMap K L c with hc'
  have hmon : χ.Monic := φ.charpoly_monic.map _
  have hcard : Multiset.card χ.roots = 2 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hχ, Polynomial.natDegree_map,
      LinearMap.charpoly_natDegree, hV]
  obtain ⟨a, b, hab⟩ := Multiset.card_eq_two.1 hcard
  have hsplit : χ = (χ.roots.map fun a => Polynomial.X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon IsAlgClosed.card_roots_eq_natDegree).symm
  have hχab : χ = (Polynomial.X - C a) * (Polynomial.X - C b) := by
    rw [hsplit, hab]; simp
  have hdetab : algebraMap K L (LinearMap.det φ) = a * b := by
    rw [LinearMap.det_eq_sign_charpoly_coeff, hV, map_mul]
    have : (algebraMap K L) (φ.charpoly.coeff 0) = χ.coeff 0 := by
      rw [hχ, Polynomial.coeff_map]
    rw [this, hχab, Polynomial.coeff_zero_eq_eval_zero]
    simp
    ring
  have hne : a * b ≠ 0 := by
    rw [← hdetab]; exact fun h => hdet (hinj (by simpa using h))
  have ha : a ≠ 0 := left_ne_zero_of_mul hne
  have hb : b ≠ 0 := right_ne_zero_of_mul hne
  have hroots : χ.roots = χ.roots.map (fun μ => c' / μ) := by
    have h := congrArg Polynomial.roots (show χ = _ from hdual)
    rw [show (χ.roots.map fun μ => Polynomial.X - C (c' / μ)) =
      (χ.roots.map (fun μ => c' / μ)).map (fun a => Polynomial.X - C a) from by
        rw [Multiset.map_map]; rfl, Polynomial.roots_multiset_prod_X_sub_C] at h
    exact h
  rw [hab] at hroots
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hroots
  classical
  have hfin : c' = a * b := by
    have hamem : a ∈ (c' / a ::ₘ {c' / b} : Multiset L) := by rw [← hroots]; simp
    have hbmem : b ∈ (c' / a ::ₘ {c' / b} : Multiset L) := by rw [← hroots]; simp
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hamem hbmem
    rcases hamem with h1 | h1
    · have h1' : a * a = c' := (eq_div_iff ha).1 h1
      rcases hbmem with h2 | h2
      · have : b = a := by rw [h2, ← h1]
        rw [this]; exact h1'.symm
      · have h2' : b * b = c' := (eq_div_iff hb).1 h2
        by_cases hab' : a = b
        · rw [← hab']; exact h1'.symm
        · exfalso
          have hev := heven a (by rw [pow_two]; exact h1')
          rw [← Polynomial.count_roots, hab] at hev
          simp [hab'] at hev
    · exact ((eq_div_iff hb).1 h1).symm
  exact hinj (hdetab.trans hfin.symm)

end RamanujanPetersson
