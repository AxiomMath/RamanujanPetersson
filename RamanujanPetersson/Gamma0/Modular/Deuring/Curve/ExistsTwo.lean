module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsCM
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsCharP
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo.Factor

/-!
# Characteristic `2`: halving an endomorphism

Let `κ` be an algebraically closed field of characteristic `2` and `E/κ` an elliptic curve. An
endomorphism `α` of `E` that is inseparable (it kills the invariant differential), kills `E[2](κ)`
and has degree divisible by `4` is `2β` for an endomorphism `β`. Write `[2] = V ∘ F`, with `F` the
Frobenius isogeny and `V` the Verschiebung. If `E` is ordinary, then `α = α₁ ∘ F`, and `V` is
separable with kernel `F(E[2](κ))`, which `α₁` kills, so `α₁ = β ∘ V`. If `E` is supersingular, `α`
is purely inseparable of degree `2^k` with `k ≥ 2`, so it factors through `F²`, and `[2] = u ∘ F²`
for an isomorphism `u`.

The degree hypothesis is necessary: on a supersingular curve the Frobenius endomorphism (degree
`2`), or Frobenius followed by a separable isogeny of degree `3` (degree `6`), is inseparable and
kills the trivial group `E[2](κ)`, but is not `2β`.

## Main results

* `exists_eq_two_mul_of_insep`: an inseparable `α` killing `E[2](κ)`, with `4 ∣ deg α`, is `2β`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

/-- Over an algebraically closed field of characteristic `2`, an endomorphism `α` of an elliptic
curve `W` with `α.pullbackDifferential = 0`, killing every point `P` with `2 • P = 0`, and with
`4 ∣ α.degree`, is `2 • β` for some endomorphism `β` of `W`. -/
theorem exists_eq_two_mul_of_insep {κ : Type*} [Field κ] [IsAlgClosed κ] [CharP κ 2]
    [DecidableEq κ] (W : WeierstrassCurve κ) [W.IsElliptic]
    (α : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hins : α.pullbackDifferential = 0)
    (hker : ∀ P : W.toAffine.Point, 2 • P = 0 → α.pointMap P = 0)
    (hdeg : 4 ∣ α.degree) :
    ∃ β : TauCeti.Isogeny.Hom W.toAffine W.toAffine, α = 2 • β := by
  haveI : ExpChar κ 2 := ExpChar.prime Nat.prime_two
  rcases eq_or_ne α 0 with rfl | hα0
  · exact ⟨0, by simp⟩
  set a := TauCeti.Isogeny.Hom.toIsogeny hα0 with hadef
  have ha : TauCeti.Isogeny.Hom.ofIsogeny a = α := TauCeti.Isogeny.Hom.ofIsogeny_toIsogeny hα0
  have hasep : ¬ Algebra.IsSeparable a.fieldPullback.fieldRange W.toAffine.FunctionField := by
    intro h
    apply (TauCeti.Isogeny.isSeparable_iff_pullbackDifferential_ne_zero a).1 h
    rw [← TauCeti.Isogeny.Hom.pullbackDifferential_ofIsogeny, ha, hins]
    rfl
  have hdeg' : 4 ∣ a.degree := by
    rw [← TauCeti.Isogeny.Hom.degree_ofIsogeny, ha]; exact hdeg
  obtain ⟨χ, hχ⟩ := TauCeti.Isogeny.exists_comp_mulBy_two_ex2 W.toAffine a hasep
    (fun P hP => by rw [ha]; exact hker P hP) hdeg'
  refine ⟨TauCeti.Isogeny.Hom.ofIsogeny χ, ?_⟩
  rw [← ha, ← hχ, ← TauCeti.Isogeny.Hom.ofIsogeny_comp_ofIsogeny]
  have hM : TauCeti.Isogeny.Hom.ofIsogeny (TauCeti.Isogeny.mulByIntIsogenyOfNeZero W.toAffine
      (n := ((2 : ℕ) : ℤ)) (mod_cast expChar_ne_zero κ 2)) =
      (2 : ℕ) • TauCeti.Isogeny.Hom.id W.toAffine := by
    simp only [TauCeti.Isogeny.mulByIntIsogenyOfNeZero]
    rw [TauCeti.Isogeny.ofIsogeny_mulByIntIsogeny, natCast_zsmul]
  rw [hM, TauCeti.Isogeny.Hom.comp_nsmul, TauCeti.Isogeny.Hom.comp_id]

end RamanujanPeterssonGeneral
