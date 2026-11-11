module

public import RamanujanPetersson.Modular.ES.PZ.EllipticFix

/-!
# Centralisers of elliptic matrices and the orbit–stabiliser count

The centraliser of an elliptic matrix `M` in `SL₂(ℤ)` is finite of order `2 · centralizerCard M`,
every fibre of `γ ↦ γ⁻¹ M γ` is in bijection with it, and the `±`-conjugacy class of `M` is the
union of the orbit `{γ⁻¹ M γ}` and its negative. Hence a class sum is a sum over `SL₂(ℤ)` divided
by `centralizerCard M`.

## Main definitions

* `centralizerSub`: the centraliser of `M` in `SL₂(ℤ)`.
* `conjOf`: the conjugate `γ⁻¹ M γ`.

## Main results

* `card_centralizer_eq`: the centraliser has order `2 · centralizerCard M`.
* `card_fiber`: each fibre of `γ ↦ γ⁻¹ M γ` has `2 · centralizerCard M` elements.
* `classSumHat_eq_sum_sl2_aux`: the orbit–stabiliser formula for class sums.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open UpperHalfPlane
open scoped MatrixGroups

/-- If `γ` commutes with `M`, then `γ⁻¹ M γ = M`. -/
theorem conj_eq_self_of_commute {M : Mat2} {γ : SL(2, ℤ)} (h : γ.1 * M = M * γ.1) :
    (γ⁻¹ : SL(2, ℤ)).1 * M * γ.1 = M := by
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul]

/-- The centraliser in `SL₂(ℤ)` of an elliptic matrix is finite. -/
theorem centralizer_finite_aux {M : Mat2} (h : IsElliptic M) :
    {γ : SL(2, ℤ) | γ.1 * M = M * γ.1}.Finite := by
  refine (stab_finite (ellFixedPt M)).subset ?_
  intro γ hγ
  simp only [Set.mem_ofPred_eq] at hγ ⊢
  have h1 := ellFixedPt_conj' h γ
  rw [conj_eq_self_of_commute hγ] at h1
  have h2 : γ • ellFixedPt M = γ • γ⁻¹ • ellFixedPt M := congrArg _ h1
  rwa [smul_inv_smul] at h2

/-- The centraliser of `M` in `SL₂(ℤ)`, as a subgroup. -/
def centralizerSub (M : Mat2) : Subgroup SL(2, ℤ) where
  carrier := {γ | γ.1 * M = M * γ.1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Matrix.SpecialLinearGroup.coe_mul] at *
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have h1 : (a⁻¹ : SL(2, ℤ)).1 * (a.1 * M) * (a⁻¹ : SL(2, ℤ)).1 =
        (a⁻¹ : SL(2, ℤ)).1 * (M * a.1) * (a⁻¹ : SL(2, ℤ)).1 := by rw [ha]
    simp only [← Matrix.mul_assoc, sl_inv_mul, Matrix.one_mul] at h1
    simp only [Matrix.mul_assoc, sl_mul_inv, Matrix.mul_one] at h1
    simpa [Matrix.mul_assoc] using h1.symm

/-- `2` divides `Nat.card` of the centraliser of `M` in `SL₂(ℤ)`. -/
theorem two_dvd_card_centralizer (M : Mat2) :
    2 ∣ Nat.card {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} := by
  have hle : Subgroup.zpowers (-1 : SL(2, ℤ)) ≤ centralizerSub M := by
    rw [Subgroup.zpowers_le]
    change (-1 : SL(2, ℤ)).1 * M = M * (-1 : SL(2, ℤ)).1
    simp
  have h2 : Nat.card (Subgroup.zpowers (-1 : SL(2, ℤ))) = 2 := by
    rw [Nat.card_zpowers]
    apply orderOf_eq_prime
    · simp
    · intro h
      have := congrArg (fun g : SL(2, ℤ) => g.1 0 0) h
      simp at this
  have := Subgroup.card_dvd_of_le hle
  rw [h2] at this
  exact this

/-- The centraliser of `M` in `SL₂(ℤ)` has `Nat.card` equal to `2 · centralizerCard M`. -/
theorem card_centralizer_eq (M : Mat2) :
    Nat.card {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} = 2 * centralizerCard M := by
  unfold centralizerCard
  exact (Nat.mul_div_cancel' (two_dvd_card_centralizer M)).symm

/-- `centralizerCard M > 0` for an elliptic `M`. -/
theorem centralizerCard_pos_aux {M : Mat2} (h : IsElliptic M) : 0 < centralizerCard M := by
  have hfin : Finite {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} := (centralizer_finite_aux h).to_subtype
  have hnt : Nontrivial {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} := by
    refine ⟨⟨⟨1, by simp⟩, ⟨-1, by simp⟩, ?_⟩⟩
    intro h'
    have := congrArg (fun g : {γ : SL(2, ℤ) // γ.1 * M = M * γ.1} => g.1.1 0 0) h'
    simp at this
  have h1 := Finite.one_lt_card (α := {γ : SL(2, ℤ) // γ.1 * M = M * γ.1})
  have h2 := card_centralizer_eq M
  omega

/-- The conjugate `γ⁻¹ M γ`. -/
def conjOf (M : Mat2) (γ : SL(2, ℤ)) : Mat2 := (γ⁻¹ : SL(2, ℤ)).1 * M * γ.1

/-- If `κ⁻¹ M κ = M`, then `κ` commutes with `M`. -/
theorem commute_of_conj_eq {M : Mat2} {κ : SL(2, ℤ)} (h : (κ⁻¹ : SL(2, ℤ)).1 * M * κ.1 = M) :
    κ.1 * M = M * κ.1 := by
  calc κ.1 * M = κ.1 * ((κ⁻¹ : SL(2, ℤ)).1 * M * κ.1) := by rw [h]
    _ = (κ.1 * (κ⁻¹ : SL(2, ℤ)).1) * M * κ.1 := by simp only [Matrix.mul_assoc]
    _ = M * κ.1 := by rw [sl_mul_inv, Matrix.one_mul]

/-- `(γ δ⁻¹)⁻¹ M (γ δ⁻¹) = δ (γ⁻¹ M γ) δ⁻¹`. -/
theorem conj_div (M : Mat2) (γ δ : SL(2, ℤ)) :
    ((γ * δ⁻¹)⁻¹ : SL(2, ℤ)).1 * M * (γ * δ⁻¹).1 =
      δ.1 * ((γ⁻¹ : SL(2, ℤ)).1 * M * γ.1) * (δ⁻¹ : SL(2, ℤ)).1 := by
  simp only [mul_inv_rev, inv_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]

/-- `γ⁻¹ M γ = δ⁻¹ M δ` if and only if `γ δ⁻¹` commutes with `M`. -/
theorem conjOf_eq_iff (M : Mat2) (γ δ : SL(2, ℤ)) :
    conjOf M γ = conjOf M δ ↔ (γ * δ⁻¹).1 * M = M * (γ * δ⁻¹).1 := by
  unfold conjOf
  constructor
  · intro h
    apply commute_of_conj_eq
    rw [conj_div, h, sl_conj_inv]
  · intro h
    have h1 := conj_eq_self_of_commute h
    rw [conj_div] at h1
    calc (γ⁻¹ : SL(2, ℤ)).1 * M * γ.1
        = (δ⁻¹ : SL(2, ℤ)).1 * (δ.1 * ((γ⁻¹ : SL(2, ℤ)).1 * M * γ.1) *
            (δ⁻¹ : SL(2, ℤ)).1) * δ.1 := by
          calc _ = ((δ⁻¹ : SL(2, ℤ)).1 * δ.1) * ((γ⁻¹ : SL(2, ℤ)).1 * M * γ.1) *
                ((δ⁻¹ : SL(2, ℤ)).1 * δ.1) := by rw [sl_inv_mul]; simp
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]

/-- The bijection between the fibre of `γ ↦ γ⁻¹ M γ` through `γ₀` and the centraliser of `M`. -/
def fiberEquiv (M : Mat2) (γ₀ : SL(2, ℤ)) :
    {γ : SL(2, ℤ) // conjOf M γ = conjOf M γ₀} ≃ {κ : SL(2, ℤ) // κ.1 * M = M * κ.1} where
  toFun γ := ⟨γ.1 * γ₀⁻¹, (conjOf_eq_iff M γ.1 γ₀).1 γ.2⟩
  invFun κ := ⟨κ.1 * γ₀, by
    rw [conjOf_eq_iff]; simpa using κ.2⟩
  left_inv γ := by ext1; simp
  right_inv κ := by ext1; simp

/-- Each fibre of `γ ↦ γ⁻¹ M γ` has `2 · centralizerCard M` elements. -/
theorem card_fiber (M : Mat2) (γ₀ : SL(2, ℤ)) :
    Nat.card {γ : SL(2, ℤ) // conjOf M γ = conjOf M γ₀} = 2 * centralizerCard M := by
  rw [Nat.card_congr (fiberEquiv M γ₀), card_centralizer_eq]

/-- For an elliptic `M`, the lower-left entries of `M` and `γ⁻¹ M γ` have the same sign. -/
theorem conj_c_mul_pos {M : Mat2} (h : IsElliptic M) (γ : SL(2, ℤ)) :
    0 < M 1 0 * (conjOf M γ) 1 0 := by
  obtain ⟨_, _, e10, _⟩ := conj_entries M γ
  have hdet : γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hΔ : 0 < 4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2 := by
    have := h; unfold IsElliptic at this
    rw [Matrix.det_fin_two, Matrix.trace_fin_two] at this; linarith
  have hc := h.c_ne_zero
  change 0 < M 1 0 * ((γ⁻¹ : SL(2, ℤ)).1 * M * γ.1) 1 0
  rw [e10]
  set p := γ.1 0 0
  set r := γ.1 1 0
  have key : 4 * (M 1 0 * (-r * (M 0 0 * p + M 0 1 * r) + p * (M 1 0 * p + M 1 1 * r))) =
      (2 * M 1 0 * p + (M 1 1 - M 0 0) * r) ^ 2 +
        (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) * r ^ 2 := by ring
  rcases eq_or_ne r 0 with hr | hr
  · have hp : p ≠ 0 := by
      intro hp; rw [hp, hr] at hdet; simp at hdet
    have : 0 < (2 * M 1 0 * p) ^ 2 := by positivity
    simp only [hr, neg_zero, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at key ⊢
    nlinarith
  · have : 0 < (4 * (M 0 0 * M 1 1 - M 0 1 * M 1 0) - (M 0 0 + M 1 1) ^ 2) * r ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * M 1 0 * p + (M 1 1 - M 0 0) * r)]

/-- `det (γ⁻¹ M γ) = det M`. -/
theorem det_conjOf (M : Mat2) (γ : SL(2, ℤ)) : (conjOf M γ).det = M.det := det_conj γ M

/-- If `M` is elliptic, so is `γ⁻¹ M γ`. -/
theorem isElliptic_conjOf {M : Mat2} (h : IsElliptic M) (γ : SL(2, ℤ)) :
    IsElliptic (conjOf M γ) := h.conj γ

/-- `pzHat f (-N) = pzHat f N`. -/
theorem pzHat_neg_aux (f : Mat2 → ℚ) (N : Mat2) : pzHat f (-N) = pzHat f N := by
  unfold pzHat; rw [neg_neg, add_comm]

/-- Orbit–stabiliser: if `M₀` is elliptic and only finitely many elliptic `N` of determinant
`det M₀` have `pzHat f N ≠ 0`, then
`classSumHat f M₀ = (1 / centralizerCard M₀) ∑ᶠ_{γ ∈ SL₂(ℤ)} pzHat f (γ⁻¹ M₀ γ)`. -/
theorem classSumHat_eq_sum_sl2_aux (M₀ : Mat2) (hell : IsElliptic M₀) (f : Mat2 → ℚ)
    (hfin : {N : Mat2 | N.det = M₀.det ∧ IsElliptic N ∧ pzHat f N ≠ 0}.Finite) :
    classSumHat f M₀ = (1 / (centralizerCard M₀ : ℚ)) *
      ∑ᶠ γ : SL(2, ℤ), pzHat f ((γ⁻¹ : SL(2, ℤ)).1 * M₀ * γ.1) := by
  classical
  set g := pzHat f with hg
  set O : Set Mat2 := Set.range (conjOf M₀) with hO
  have hcc : (0 : ℚ) < (centralizerCard M₀ : ℚ) := by exact_mod_cast centralizerCard_pos_aux hell
  have hK : {N : Mat2 | PMConj M₀ N} = O ∪ Neg.neg '' O := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, hO, Set.mem_range, PMConj]
    constructor
    · rintro ⟨γ, h | h⟩
      · exact Or.inl ⟨γ, h.symm⟩
      · exact Or.inr ⟨conjOf M₀ γ, ⟨γ, rfl⟩, by rw [h]; rfl⟩
    · rintro (⟨γ, h⟩ | ⟨X, ⟨γ, rfl⟩, h⟩)
      · exact ⟨γ, Or.inl h.symm⟩
      · exact ⟨γ, Or.inr h.symm⟩
  have hsupp : ∀ N ∈ O, g N ≠ 0 → N ∈ {N : Mat2 | N.det = M₀.det ∧ IsElliptic N ∧ g N ≠ 0} := by
    rintro N ⟨γ, rfl⟩ hN
    exact ⟨det_conjOf M₀ γ, isElliptic_conjOf hell γ, hN⟩
  have hOfin : (O ∩ Function.support g).Finite :=
    hfin.subset fun N hN => hsupp N hN.1 hN.2
  have hOfin' : (Neg.neg '' O ∩ Function.support g).Finite := by
    refine (hfin.image Neg.neg).subset ?_
    rintro N ⟨⟨X, hX, rfl⟩, hN⟩
    refine ⟨X, hsupp X hX ?_, rfl⟩
    simpa [hg, pzHat_neg_aux] using hN
  have hdisj : Disjoint O (Neg.neg '' O) := by
    rw [Set.disjoint_left]
    rintro N ⟨γ, rfl⟩ ⟨X, ⟨δ, rfl⟩, h⟩
    have h1 := conj_c_mul_pos hell γ
    have h2 := conj_c_mul_pos hell δ
    have h3 : (conjOf M₀ γ) 1 0 = -(conjOf M₀ δ) 1 0 := by
      have := congrArg (fun X : Mat2 => X 1 0) h.symm
      simpa using this
    rw [h3] at h1
    nlinarith
  have hinj : Set.InjOn (Neg.neg : Mat2 → Mat2) O := neg_injective.injOn
  have hclass : classSumHat f M₀ = 2 * ∑ᶠ N ∈ O, g N := by
    unfold classSumHat
    rw [← hg, hK, finsum_mem_union' hdisj hOfin hOfin',
      finsum_mem_image hinj]
    simp only [hg, pzHat_neg_aux]
    ring
  have hfin' : Finite {κ : SL(2, ℤ) // κ.1 * M₀ = M₀ * κ.1} :=
    (centralizer_finite_aux hell).to_subtype
  have hsum : ∑ᶠ γ : SL(2, ℤ), g (conjOf M₀ γ) = (2 * centralizerCard M₀ : ℕ) * ∑ᶠ N ∈ O, g N := by
    refine finsum_fiber_aux (conjOf M₀) g (2 * centralizerCard M₀) (fun a => card_fiber M₀ a)
      (fun a => ?_) (hOfin.subset fun N hN => ⟨hN.1, hN.2⟩)
    exact Finite.of_equiv _ (fiberEquiv M₀ a).symm
  change classSumHat f M₀ = (1 / (centralizerCard M₀ : ℚ)) * ∑ᶠ γ : SL(2, ℤ), g (conjOf M₀ γ)
  rw [hclass, hsum]
  push_cast
  field_simp

end RamanujanPetersson
