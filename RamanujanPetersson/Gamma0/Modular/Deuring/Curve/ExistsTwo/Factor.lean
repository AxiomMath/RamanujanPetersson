module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo.Relation
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Verschiebung.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Point
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential

/-!
# Characteristic `2`: an inseparable isogeny killing `E[2]` factors through `[2]`

Over an algebraically closed field of characteristic `2`, an inseparable endomorphism `a` of an
elliptic curve `E` that kills `E[2]` and has degree divisible by `4` factors as `χ ∘ [2]`. Write
`[2] = V ∘ F`, with `F` the relative Frobenius and `V` the Verschiebung; since `a` is inseparable,
`a = a₁ ∘ F`. If `V` is separable, its kernel is `F(E[2])`, which `a₁` kills, so `a₁` factors
through `V`. If `V` is purely inseparable, `E[2]` is trivial, `a₁` is again inseparable, and an
inseparable isogeny out of `E^(2)` factors through `V`, which is purely inseparable of degree `2`.

## Main results

* `two_dvd_inseparableDegree_of_not_separable_ex2`: an inseparable isogeny has even inseparable
  degree.
* `fieldRange_le_relFrob_iff_ex2`: an isogeny factors through the relative Frobenius, on function
  fields, iff its inseparable degree is even.
* `exists_comp_mulBy_two_ex2`: the factorization `a = χ ∘ [2]`.
-/

@[expose] public section

namespace TauCeti.Isogeny

open WeierstrassCurve.Affine

variable {κ : Type*} [Field κ] [IsAlgClosed κ] [DecidableEq κ] [ExpChar κ 2]
  (E : WeierstrassCurve.Affine κ) [E.IsElliptic]

/-- In characteristic `2`, an isogeny `a` whose function field extension is not separable has even
inseparable degree. -/
theorem two_dvd_inseparableDegree_of_not_separable_ex2 {E₂ : WeierstrassCurve.Affine κ}
    (a : Isogeny E E₂) (h : ¬ Algebra.IsSeparable a.fieldPullback.fieldRange E.FunctionField) :
    2 ∣ a.inseparableDegree := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, a.inseparableDegree = 2 ^ r :=
    a.inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ 2
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · exact absurd ((inseparableDegree_eq_one_iff_isSeparable a).1 (by simpa using hr)) h
  · rw [hr]; exact dvd_pow_self 2 hr0.ne'

/-- The function field pulled back by an isogeny `a` out of `E` is contained in the one pulled back
by the relative Frobenius isogeny of `E` iff `2` divides the inseparable degree of `a`. -/
theorem fieldRange_le_relFrob_iff_ex2 {E₂ : WeierstrassCurve.Affine κ} (a : Isogeny E E₂) :
    a.fieldPullback.fieldRange ≤ (relativeFrobeniusIsogeny 2 E).fieldPullback.fieldRange ↔
      2 ∣ a.inseparableDegree := by
  have := fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff 2 a (n := 1)
  rwa [fieldRange_iterateRelativeFrobeniusIsogeny, pow_one, ← fieldRange_relativeFrobeniusIsogeny] at this


/-- In characteristic `2`, an inseparable endomorphism `a` of `E` that kills every point `P` with
`2 • P = 0` and has `4 ∣ a.degree` is `χ.comp [2]` for an endomorphism `χ` of `E`. -/
theorem exists_comp_mulBy_two_ex2 (a : Isogeny E E)
    (hins : ¬ Algebra.IsSeparable a.fieldPullback.fieldRange E.FunctionField)
    (hker : ∀ P : E.Point, 2 • P = 0 → (Hom.ofIsogeny a).pointMap P = 0)
    (hdeg : 4 ∣ a.degree) :
    ∃ χ : Isogeny E E, χ.comp (mulByIntIsogenyOfNeZero E (n := ((2 : ℕ) : ℤ))
      (mod_cast expChar_ne_zero κ 2)) = a := by
  obtain ⟨a₁, ha₁⟩ : ∃ a₁ : Isogeny (E.map (frobenius κ 2)) E,
      a₁.comp (relativeFrobeniusIsogeny 2 E) = a := by
    obtain ⟨a₁, h, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le (relativeFrobeniusIsogeny 2 E) a).2
      ((fieldRange_le_relFrob_iff_ex2 E a).2 (two_dvd_inseparableDegree_of_not_separable_ex2 E a hins))
    exact ⟨a₁, h⟩
  suffices ∃ χ : Isogeny E E, χ.comp (verschiebungIsogeny 2 E) = a₁ by
    obtain ⟨χ, hχ⟩ := this
    exact ⟨χ, by rw [← verschiebungIsogeny_comp_relativeFrobeniusIsogeny, ← comp_assoc, hχ, ha₁]⟩
  rcases isSeparable_or_isPurelyInseparable_verschiebungIsogeny 2 E with hVs | hVp
  · haveI := hVs
    have hcard := card_ker_eq_degree (verschiebungIsogeny 2 E)
    obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_eq_iff_ker_le hcard a₁).2 (by
      intro Q hQ
      obtain ⟨Q₀, rfl⟩ := (Point.equivBaseChangeSelf _).surjective Q
      rw [mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom] at hQ
      obtain ⟨P, rfl⟩ := Hom.pointMap_surjective
        (Hom.ofIsogeny_ne_zero (relativeFrobeniusIsogeny 2 E)) Q₀
      have h2 : 2 • P = 0 := by
        rw [← pointMap_verschiebungIsogeny_pointMap_relativeFrobeniusIsogeny]; exact hQ
      apply mem_ker_of_pointMap_eq_zero_ex2
      have := hker P h2
      rwa [← ha₁, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_pointMap] at this)
    exact ⟨χ, hχ⟩
  · set F := relativeFrobeniusIsogeny 2 E with hF
    set V := verschiebungIsogeny 2 E with hV
    have hVsep : V.separableDegree = 1 := (separableDegree_eq_one_iff_isPurelyInseparable V).2 hVp
    have hFsep : F.separableDegree = 1 := separableDegree_relativeFrobeniusIsogeny 2 E
    have hFinj : ∀ P : E.Point, (Hom.ofIsogeny F).pointMap P = 0 → P = 0 := fun P hP => by
      have := mem_ker_of_pointMap_eq_zero_ex2 F hP
      rw [ker_eq_bot_of_separableDegree_eq_one hFsep] at this
      simpa using this
    have hE2 : ∀ P : E.Point, 2 • P = 0 → P = 0 := fun P hP => by
      have hM : (mulByIntIsogenyOfNeZero E (n := ((2 : ℕ) : ℤ))
          (mod_cast expChar_ne_zero κ 2)).separableDegree = 1 := by
        rw [← verschiebungIsogeny_comp_relativeFrobeniusIsogeny, separableDegree_comp, hVsep,
          hFsep]
      have := (mem_ker_mulByIntIsogenyOfNeZero_iff E (n := ((2 : ℕ) : ℤ))
        (mod_cast expChar_ne_zero κ 2) (P := Point.equivBaseChangeSelf E P)).2
        (by rw [← map_zsmul, natCast_zsmul, hP, map_zero])
      rw [ker_eq_bot_of_separableDegree_eq_one hM] at this
      simpa using this
    have h2 : 2 ∣ a₁.inseparableDegree := by
      by_contra hn
      obtain ⟨r, hr⟩ : ∃ r : ℕ, a₁.inseparableDegree = 2 ^ r :=
        a₁.inseparableDegree_def ▸ finInsepDegree_eq_pow _ _ 2
      have hr0 : r = 0 := by
        by_contra h0; exact hn (hr ▸ dvd_pow_self 2 h0)
      have hsep : Algebra.IsSeparable a₁.fieldPullback.fieldRange
          (E.map (frobenius κ 2)).FunctionField :=
        (inseparableDegree_eq_one_iff_isSeparable a₁).1 (by rw [hr, hr0]; rfl)
      have hdeg2 : a.degree = a₁.degree * 2 := by
        rw [← ha₁, degree_comp, hF, degree_relativeFrobeniusIsogeny]
      have hev : 2 ∣ a₁.degree := by omega
      have hcard := card_ker_eq_degree a₁
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' (G := a₁.ker) 2 (hcard ▸ hev)
      obtain ⟨Q₀, hQ₀⟩ := (Point.equivBaseChangeSelf (E.map (frobenius κ 2))).surjective x.1
      have hx0 : x ≠ 0 := fun h => by simp [h] at hx
      have hQ0 : Q₀ ≠ 0 := fun h => hx0 (Subtype.ext (by rw [← hQ₀, h]; simp))
      have hQ2 : 2 • Q₀ = 0 := by
        apply (Point.equivBaseChangeSelf (E.map (frobenius κ 2))).injective
        rw [map_nsmul, hQ₀, map_zero]
        have := addOrderOf_nsmul_eq_zero x
        rw [hx] at this
        exact congrArg Subtype.val this
      obtain ⟨P, rfl⟩ := Hom.pointMap_surjective (Hom.ofIsogeny_ne_zero F) Q₀
      have hmap : (Hom.ofIsogeny F).pointMap (2 • P) = 2 • (Hom.ofIsogeny F).pointMap P :=
        by simpa only [Hom.pointMapHom_apply] using map_nsmul (Hom.pointMapHom (Hom.ofIsogeny F)) 2 P
      have h2P : 2 • P = 0 := hFinj _ (by rw [hmap, hQ2])
      have hP0 := hE2 P h2P
      exact hQ0 (by rw [hP0, Hom.pointMap_zero])
    set F' := relativeFrobeniusIsogeny 2 (E.map (frobenius κ 2)) with hF'
    have hVdeg : V.degree = 2 := by rw [hV, degree_verschiebungIsogeny]
    have hVle : V.fieldPullback.fieldRange ≤ F'.fieldPullback.fieldRange := by
      rw [fieldRange_le_relFrob_iff_ex2]
      rw [inseparableDegree_eq_degree_of_isPurelyInseparable V, hVdeg]
    have hVeq : V.fieldPullback.fieldRange = F'.fieldPullback.fieldRange := by
      refine IntermediateField.eq_of_le_of_finrank_eq' hVle ?_
      rw [← degree_def, ← degree_def, hVdeg, hF', degree_relativeFrobeniusIsogeny]
    have hle : a₁.fieldPullback.fieldRange ≤ V.fieldPullback.fieldRange := by
      rw [hVeq]; exact (fieldRange_le_relFrob_iff_ex2 _ a₁).2 h2
    obtain ⟨χ, hχ, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le V a₁).2 hle
    exact ⟨χ, hχ⟩
