module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DefsW
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex

/-!
# The embedding `End(W') ↪ Frac O` attached to an isogeny `φ : W → W'`

For an isogeny `φ : W → W'` of elliptic curves over a finite field with `W` ordinary and
`O = End(W)`, the map `β ↦ φ̂ β φ / deg φ` is an injective ring homomorphism from `End(W')` to the
fraction field of `O`, sending the Frobenius endomorphism of `W'` to that of `W`.

## Main definitions

* `sandwichW φ β`: the endomorphism `φ̂ β φ` of `W`.

## Main results

* `exists_endEmbeddingW`: the embedding `End(W') ↪ Frac O`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson TauCeti
open TauCeti.Isogeny (Hom)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

section Aux

variable {W W' : WeierstrassCurve.Affine F} [W.IsElliptic] [W'.IsElliptic]
  (φ : Isogeny W W')

/-- The endomorphism `φ̂ β φ` of `W`, for an endomorphism `β` of `W'`. -/
def sandwichW (β : Hom W' W') : Hom W W :=
  (Hom.ofIsogeny φ).dual.comp (β.comp (Hom.ofIsogeny φ))

/-- `φ̂ (β + β') φ = φ̂ β φ + φ̂ β' φ`. -/
theorem sandwich_addW (β β' : Hom W' W') : sandwichW φ (β + β') = sandwichW φ β + sandwichW φ β' := by
  unfold sandwichW
  rw [Hom.add_comp, Hom.comp_add]

/-- `φ̂ φ = deg φ`. -/
theorem sandwich_oneW : sandwichW φ 1 = (φ.degree : ℤ) • (1 : Hom W W) := by
  unfold sandwichW
  rw [Hom.one_def, Hom.id_comp, Hom.dual_comp_self, Hom.degree_ofIsogeny, Hom.one_def,
    natCast_zsmul]

/-- `(φ̂ β φ) (φ̂ β' φ) = deg φ · φ̂ (β β') φ`. -/
theorem sandwich_mulW (β β' : Hom W' W') :
    sandwichW φ β * sandwichW φ β' = (φ.degree : ℤ) • sandwichW φ (β * β') := by
  unfold sandwichW
  have hc : (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual = (φ.degree : ℤ) • Hom.id W' := by
    rw [Hom.comp_dual_self, Hom.degree_ofIsogeny, natCast_zsmul]
  rw [Hom.mul_def, Hom.mul_def, Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc (Hom.ofIsogeny φ),
    hc, Hom.zsmul_comp, Hom.id_comp, Hom.comp_zsmul, Hom.comp_zsmul, ← Hom.comp_assoc β]

/-- `φ̂ β φ = 0` iff `β = 0`. -/
theorem sandwich_eq_zeroW (β : Hom W' W') : sandwichW φ β = 0 ↔ β = 0 := by
  unfold sandwichW
  rw [Hom.comp_eq_zero_iff, Hom.comp_eq_zero_iff]
  have h1 : (Hom.ofIsogeny φ).dual ≠ 0 := by
    rw [Ne, Hom.dual_eq_zero_iff]; exact Hom.ofIsogeny_ne_zero φ
  simp [h1, Hom.ofIsogeny_ne_zero φ]

end Aux

/-- For an isogeny `φ : W → W'` with `W` ordinary and `O = OrdinaryEnd hW`, there is an injective
ring homomorphism `ι` from the endomorphism ring of `W'` to the fraction field of `O` with
`deg φ · ι β = φ̂ β φ` for every `β`, sending the Frobenius endomorphism of `W'` to
`frobEndW W`. -/
theorem exists_endEmbeddingW (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic] (hW : (W).IsOrdinary p)
    (φ : Isogeny (W).toAffine (W').toAffine) :
    ∃ ι : Isogeny.Hom (W').toAffine (W').toAffine →+*
        FractionRing (OrdinaryEnd hW),
      Function.Injective ι ∧
      (∀ β, algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm
            ((Isogeny.Hom.ofIsogeny φ.dual).comp (β.comp (Isogeny.Hom.ofIsogeny φ)))) =
          (φ.degree : FractionRing (OrdinaryEnd hW)) * ι β) ∧
      ι (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny (W').toAffine)) =
        algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm (frobEndW W)) := by
  classical
  set e := OrdinaryEnd.ringEquiv hW with he
  set K := FractionRing (OrdinaryEnd hW) with hK
  let T : Hom (W').toAffine (W').toAffine →+ K :=
    { toFun := fun β => algebraMap (OrdinaryEnd hW) K (e.symm (sandwichW φ β))
      map_zero' := by
        have : sandwichW φ 0 = 0 := (sandwich_eq_zeroW φ 0).2 rfl
        simp [this]
      map_add' := fun β β' => by simp [sandwich_addW] }
  have hN : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hTmul : ∀ β β', T β * T β' = (φ.degree : K) * T (β * β') := by
    intro β β'
    show algebraMap _ K (e.symm (sandwichW φ β)) * algebraMap _ K (e.symm (sandwichW φ β')) =
      (φ.degree : K) * algebraMap _ K (e.symm (sandwichW φ (β * β')))
    rw [← map_mul, ← map_mul, sandwich_mulW, map_zsmul, map_zsmul]
    simp
  have hT1 : T 1 = (φ.degree : K) := by
    show algebraMap _ K (e.symm (sandwichW φ 1)) = _
    rw [sandwich_oneW, map_zsmul, map_one, map_zsmul, map_one]
    simp
  let ι : Hom (W').toAffine (W').toAffine →+* K :=
    { toFun := fun β => T β / (φ.degree : K)
      map_one' := by rw [hT1, div_self hN]
      map_mul' := fun β β' => by
        show T (β * β') / (φ.degree : K) = T β / (φ.degree : K) * (T β' / (φ.degree : K))
        rw [div_mul_div_comm, hTmul]
        exact (mul_div_mul_left _ _ hN).symm
      map_zero' := by simp
      map_add' := fun β β' => by simp [add_div] }
  refine ⟨ι, ?_, ?_, ?_⟩
  · intro β β' h
    have h1 : T β = T β' := by
      have := congrArg (fun z => z * (φ.degree : K)) h
      simpa [ι, hN] using this
    have h2 : T (β - β') = 0 := by rw [map_sub, h1, sub_self]
    have h3 : sandwichW φ (β - β') = 0 := by
      have : algebraMap (OrdinaryEnd hW) K (e.symm (sandwichW φ (β - β'))) = 0 := h2
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ K), EmbeddingLike.map_eq_zero_iff] at this
      exact this
    exact sub_eq_zero.mp ((sandwich_eq_zeroW φ _).1 h3)
  · intro β
    show algebraMap _ K (e.symm _) = _
    have : (Hom.ofIsogeny φ.dual) = (Hom.ofIsogeny φ).dual := (Hom.dual_ofIsogeny φ).symm
    rw [this]
    show T β = (φ.degree : K) * (T β / (φ.degree : K))
    rw [mul_comm]; exact (div_mul_cancel₀ _ hN).symm
  · have hfr : sandwichW φ (Hom.ofIsogeny (Isogeny.frobeniusIsogeny (W').toAffine)) =
        (φ.degree : ℤ) • frobEndW W := by
      unfold sandwichW frobEndW
      rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, Hom.dual_comp_self,
        Hom.degree_ofIsogeny, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp]
    show T _ / (φ.degree : K) = _
    show algebraMap _ K (e.symm (sandwichW φ _)) / (φ.degree : K) = _
    rw [hfr, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [Int.cast_natCast, mul_div_cancel_left₀ _ hN]

end RamanujanPeterssonGeneral
