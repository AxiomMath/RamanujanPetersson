module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CharpolyConjugateProductReal

/-!
# Characteristic polynomials of scalar multiples and of contragredients

If `‖z‖² = q`, then `q / z` is the complex conjugate of `z`. Hence, if every element `z` of a
multiset `M` has `‖z‖² = q`, the product `∏_{z ∈ M} (X - z)(X - q/z)` is invariant under complex
conjugation. This file also relates the characteristic polynomial of `c A` to that of `A`, and that
of a scalar multiple of the contragredient `g ↦ ((ρ g)⁻¹)ᵀ` to the dual characteristic polynomial
of `ρ g`, and defines the twist of a matrix representation by a scalar character.

## Main definitions

* `characterTwist ρ χ`: the representation `g ↦ χ(g) ρ(g)`.

## Main results

* `charpoly_smul_comp_C_mul_X`: `charpoly (c A) (c X) = cⁿ charpoly A (X)` for `A` of size `n`.
* `roots_charpoly_smul`: for `c ≠ 0`, the roots of `charpoly (c A)` are `c` times those of
  `charpoly A`.
* `scaled_inv_eq_conj`: `q z⁻¹ = z̄` if `‖z‖² = q > 0`.
* `map_conj_prod_mul_scaled_inverse`: the conjugation invariance above.
-/

@[expose] public noncomputable section

open Matrix Polynomial
open Stacks.EtaleCohomology

namespace RamanujanPeterssonNebentypus

/-- The characteristic polynomial of `c • A`, composed with `c X`, is `c ^ n` times the
characteristic polynomial of `A`, where `n` is the size of `A`. -/
theorem charpoly_smul_comp_C_mul_X
    {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]
    (c : R) (A : Matrix n n R) :
    (c • A).charpoly.comp (Polynomial.C c * Polynomial.X) =
      Polynomial.C (c ^ Fintype.card n) * A.charpoly := by
  have hmat :
      (Polynomial.compRingHom (Polynomial.C c * Polynomial.X)).mapMatrix
          (charmatrix (c • A)) =
        Polynomial.C c • charmatrix A := by
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply,
      charmatrix_apply, charmatrix_apply, Polynomial.coe_compRingHom_apply]
    by_cases h : i = j
    · subst h
      simp [Matrix.diagonal_apply_eq, Polynomial.sub_comp, mul_sub,
        Matrix.smul_apply]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.smul_apply]
  rw [Matrix.charpoly, ← Polynomial.coe_compRingHom_apply, RingHom.map_det,
    hmat, Matrix.det_smul, ← Matrix.charpoly, ← Polynomial.C_pow]

/-- For `c ≠ 0`, the roots of the characteristic polynomial of `c • A` are `c` times those of the
characteristic polynomial of `A`, with multiplicity. -/
theorem roots_charpoly_smul
    {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    {c : K} (hc : c ≠ 0) (A : Matrix n n K) :
    (c • A).charpoly.roots =
      A.charpoly.roots.map (c * ·) := by
  have h := congrArg Polynomial.roots
    (charpoly_smul_comp_C_mul_X c A)
  rw [Polynomial.roots_C_mul _ (pow_ne_zero _ hc),
    show Polynomial.C c * Polynomial.X =
      Polynomial.C c * Polynomial.X + Polynomial.C 0 by simp,
    Polynomial.roots_comp_C_mul_X_add_C _ _ _ (IsUnit.mk0 c hc)] at h
  rw [← h, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id (c • A).charpoly.roots]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp [Ring.inverse_eq_inv', hc]

/-- For `c ≠ 0` and `ι : E →+* ℂ`, the roots of the characteristic polynomial of `c • M`, mapped by
`ι`, are `ι c` times those of the characteristic polynomial of `M`, mapped by `ι`. -/
theorem roots_charpoly_map_smul
    {E : Type*} [Field E] (ι : E →+* ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    {c : E} (hc : c ≠ 0) (M : Matrix n n E) :
    ((c • M).charpoly.map ι).roots =
      (M.charpoly.map ι).roots.map (ι c * ·) := by
  have hmap : (c • M).map ι = ι c • M.map ι := by
    ext i j
    simp
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, hmap,
    roots_charpoly_smul ((map_ne_zero ι).2 hc)]

/-- Every root of the characteristic polynomial of an invertible matrix `M`, mapped to `ℂ` by `ι`,
is nonzero. -/
theorem ne_zero_of_mem_roots_charpoly_map
    {E : Type*} [Field E] (ι : E →+* ℂ)
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : GL n E) {z : ℂ}
    (hz : z ∈ ((M : Matrix n n E).charpoly.map ι).roots) :
    z ≠ 0 := by
  rintro rfl
  have hroot := (Polynomial.mem_roots (Polynomial.map_monic_ne_zero
    (Matrix.charpoly_monic (M : Matrix n n E)))).1 hz
  rw [Polynomial.IsRoot, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_map, map_eq_zero] at hroot
  have hdet := Matrix.det_eq_sign_charpoly_coeff
    (M : Matrix n n E)
  rw [hroot, mul_zero] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit |>.ne_zero hdet

/-- The twist `g ↦ ρ g * χ g` of a representation `ρ : G →* GL n O` by a character `χ : G →* Oˣ`,
acting by scalar matrices. -/
def characterTwist
    {G O n : Type*} [Group G] [CommRing O] [Fintype n] [DecidableEq n]
    (ρ : G →* GL n O) (χ : G →* Oˣ) : G →* GL n O where
  toFun g :=
    ρ g * Units.map
      (Matrix.scalar n : O →+* Matrix n n O).toMonoidHom (χ g)
  map_one' := by simp
  map_mul' g h := by
    ext : 1
    simp only [map_mul, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (Matrix.scalar_commute (χ g : O)
        (fun o' => Commute.all _ o') (ρ h).val).eq]

/-- The matrix of `characterTwist ρ χ g` is `χ g • ρ g`. -/
@[simp] theorem characterTwist_val
    {G O n : Type*} [Group G] [CommRing O] [Fintype n] [DecidableEq n]
    (ρ : G →* GL n O) (χ : G →* Oˣ) (g : G) :
    (characterTwist ρ χ g).val = (χ g : O) • (ρ g).val := by
  show (ρ g).val * Matrix.scalar n (χ g : O) = _
  rw [Matrix.smul_eq_diagonal_mul]
  exact (Matrix.scalar_commute (χ g : O) (fun o' => Commute.all _ o')
    (ρ g).val).eq.symm

/-- The characteristic polynomial of `q •` (the contragredient of `ρ` at `g`), composed with `q X`,
is `q ^ r` times the dual characteristic polynomial of `ρ g`. -/
theorem charpoly_smul_contragredient_comp
    {G F : Type*} [Group G] [Field F]
    {r : ℕ} (ρ : G →* GL (Fin r) F) (g : G) (q : F) :
    (Matrix.charpoly
      (q • ((contragredient ρ g : GL (Fin r) F) :
        Matrix (Fin r) (Fin r) F))).comp (C q * Polynomial.X) =
        C (q ^ r) * dualCharpoly
          (Matrix.charpoly ((ρ g : GL (Fin r) F) :
            Matrix (Fin r) (Fin r) F)) := by
  rw [charpoly_smul_comp_C_mul_X, charpoly_contragredient]
  simp

/-- For a multiset `M` of nonzero elements,
`dualCharpoly (∏_{z ∈ M} (X - z)) = ∏_{z ∈ M} (X - z⁻¹)`. -/
theorem dualCharpoly_prod_X_sub_C
    {F : Type*} [Field F] (M : Multiset F)
    (hM : ∀ z ∈ M, z ≠ 0) :
    dualCharpoly (M.map (fun z => Polynomial.X - C z)).prod =
      (M.map (fun z => Polynomial.X - C z⁻¹)).prod := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero]
    unfold dualCharpoly
    simp only [AddMonoidAlgebra.coeff_one_zero, inv_one, C_1, one_mul]
    apply Polynomial.ext
    intro n
    rw [coeff_reverse]
    by_cases hn : n = 0 <;> simp [revAt, hn]
  | cons a M ih =>
    have ha : a ≠ 0 := hM a (Multiset.mem_cons_self a M)
    have ih' := ih (fun z hz => hM z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons, Multiset.prod_cons, dualCharpoly_mul,
      dualCharpoly_X_sub_C ha, ih']

/-- If `‖z‖ ^ 2 = q > 0`, then `q z⁻¹` is the complex conjugate of `z`. -/
theorem scaled_inv_eq_conj (z : ℂ) (q : ℝ) (hq : 0 < q)
    (hz : ‖z‖ ^ 2 = q) :
    (q : ℂ) * z⁻¹ = (starRingEnd ℂ) z := by
  have hqC : (q : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt hq
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  push_cast
  field_simp [hqC]

/-- If `‖z‖ ^ 2 = q > 0` for every `z ∈ M`, then `∏_{z ∈ M} (X - z) · ∏_{z ∈ M} (X - q z⁻¹)` is
invariant under complex conjugation of its coefficients. -/
theorem map_conj_prod_mul_scaled_inverse
    (M : Multiset ℂ) (q : ℝ) (hq : 0 < q)
    (hM : ∀ z ∈ M, ‖z‖ ^ 2 = q) :
    (((M.map fun z => Polynomial.X - C z).prod *
      (M.map fun z => Polynomial.X - C ((q : ℂ) * z⁻¹)).prod).map
        (starRingEnd ℂ)) =
      (M.map fun z => Polynomial.X - C z).prod *
        (M.map fun z => Polynomial.X - C ((q : ℂ) * z⁻¹)).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have ha : ‖a‖ ^ 2 = q := hM a (Multiset.mem_cons_self a M)
    have ha0 : a ≠ 0 := by
      intro h
      subst a
      simp at ha
      linarith
    have hqC : (q : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt hq
    have hconj : (starRingEnd ℂ) a = (q : ℂ) * a⁻¹ :=
      (scaled_inv_eq_conj a q hq ha).symm
    have hconj_partner :
        (starRingEnd ℂ) ((q : ℂ) * a⁻¹) = a := by
      simp only [map_mul, map_inv₀, Complex.conj_ofReal, hconj]
      field_simp [hqC, ha0]
    have ih' := ih (fun z hz => hM z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons, Multiset.prod_cons] at ih' ⊢
    have key :
        ((Polynomial.X - C a) * (Polynomial.X - C ((q : ℂ) * a⁻¹))).map (starRingEnd ℂ) =
          (Polynomial.X - C a) * (Polynomial.X - C ((q : ℂ) * a⁻¹)) := by
      simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C,
        hconj, hconj_partner]
      ring
    calc
      (((Polynomial.X - C a) * (M.map fun z => Polynomial.X - C z).prod *
          ((Polynomial.X - C ((q : ℂ) * a⁻¹)) *
            (M.map fun z => Polynomial.X - C ((q : ℂ) * z⁻¹)).prod)).map
              (starRingEnd ℂ)) =
        ((((Polynomial.X - C a) * (Polynomial.X - C ((q : ℂ) * a⁻¹))) *
          ((M.map fun z => Polynomial.X - C z).prod *
            (M.map fun z => Polynomial.X - C ((q : ℂ) * z⁻¹)).prod)).map
              (starRingEnd ℂ)) := by ring_nf
      _ = ((Polynomial.X - C a) * (Polynomial.X - C ((q : ℂ) * a⁻¹))) *
          ((M.map fun z => Polynomial.X - C z).prod *
            (M.map fun z => Polynomial.X - C ((q : ℂ) * z⁻¹)).prod) := by
        rw [Polynomial.map_mul, key, ih']
      _ = _ := by ring

end RamanujanPeterssonNebentypus
