module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex

/-!
# The embedding `End_F(E_y) ↪ Frac O` attached to an isogeny `φ : E_x → E_y`, for `a_E² < 4q`

For an isogeny `φ : W → W'`, the map `β ↦ φ̂ β φ` from `End(W')` to `End(W)` is additive and
injective, sends `1` to `deg φ`, and satisfies `(φ̂ β φ)(φ̂ β' φ) = deg φ · φ̂ β β' φ`. For an
elliptic curve `E_x = shortW x.1 x.2` with `a_{E_x}² < 4q`, `q = #F`, `O = End_F(E_x)` and an
isogeny `φ : E_x → E_y`, the map `β ↦ φ̂ β φ / deg φ` is therefore an injective ring homomorphism
`End_F(E_y) → Frac O`; it sends the Frobenius endomorphism of `E_y` to that of `E_x`.

## Main definitions

* `FSS.sandwich`: the map `β ↦ φ̂ β φ`.

## Main results

* `FSS.exists_endEmbedding`: the injective ring homomorphism `β ↦ φ̂ β φ / deg φ` from `End_F(E_y)`
  to `Frac O`, sending the Frobenius of `E_y` to that of `E_x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace FSS

open TauCeti
open TauCeti.Isogeny (Hom)

variable {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [ExpChar F p]

section Aux

variable {W W' : WeierstrassCurve.Affine F} [W.IsElliptic] [W'.IsElliptic]
  (φ : Isogeny W W')

/-- For an isogeny `φ : W → W'`, the map `β ↦ φ̂ ∘ β ∘ φ` from `Hom(W', W')` to `Hom(W, W)`. -/
def sandwich (β : Hom W' W') : Hom W W :=
  (Hom.ofIsogeny φ).dual.comp (β.comp (Hom.ofIsogeny φ))

/-- `sandwich φ` is additive: `φ̂ (β + β') φ = φ̂ β φ + φ̂ β' φ`. -/
theorem sandwich_add (β β' : Hom W' W') : sandwich φ (β + β') = sandwich φ β + sandwich φ β' := by
  unfold sandwich
  rw [Hom.add_comp, Hom.comp_add]

/-- `sandwich φ 1 = φ̂ φ = deg φ • 1`. -/
theorem sandwich_one : sandwich φ 1 = (φ.degree : ℤ) • (1 : Hom W W) := by
  unfold sandwich
  rw [Hom.one_def, Hom.id_comp, Hom.dual_comp_self, Hom.degree_ofIsogeny, Hom.one_def,
    natCast_zsmul]

/-- `sandwich φ β * sandwich φ β' = deg φ • sandwich φ (β * β')`. -/
theorem sandwich_mul (β β' : Hom W' W') :
    sandwich φ β * sandwich φ β' = (φ.degree : ℤ) • sandwich φ (β * β') := by
  unfold sandwich
  have hc : (Hom.ofIsogeny φ).comp (Hom.ofIsogeny φ).dual = (φ.degree : ℤ) • Hom.id W' := by
    rw [Hom.comp_dual_self, Hom.degree_ofIsogeny, natCast_zsmul]
  rw [Hom.mul_def, Hom.mul_def, Hom.comp_assoc, Hom.comp_assoc, ← Hom.comp_assoc (Hom.ofIsogeny φ),
    hc, Hom.zsmul_comp, Hom.id_comp, Hom.comp_zsmul, Hom.comp_zsmul, ← Hom.comp_assoc β]

/-- `sandwich φ β = 0` if and only if `β = 0`. -/
theorem sandwich_eq_zero (β : Hom W' W') : sandwich φ β = 0 ↔ β = 0 := by
  unfold sandwich
  rw [Hom.comp_eq_zero_iff, Hom.comp_eq_zero_iff]
  have h1 : (Hom.ofIsogeny φ).dual ≠ 0 := by
    rw [Ne, Hom.dual_eq_zero_iff]; exact Hom.ofIsogeny_ne_zero φ
  simp [Hom.ofIsogeny_ne_zero φ]

end Aux

variable [Fintype F]

/-- For an isogeny `φ : E_x → E_y` with `a_{E_x}² < 4q` and `O = SSEnd x hW`, there is an injective
ring homomorphism `ι : End_F(E_y) → Frac O` with `φ̂ β φ = deg φ · ι β` in `Frac O` for every `β`,
and `ι π_y = π_x`, where `π_x`, `π_y` are the Frobenius endomorphisms. -/
theorem exists_endEmbedding (x y : F × F) [(shortW x.1 x.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic] (hW : SSHyp x)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    ∃ ι : Isogeny.Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+*
        FractionRing (SSEnd x hW),
      Function.Injective ι ∧
      (∀ β, algebraMap (SSEnd x hW) (FractionRing (SSEnd x hW))
          ((SSEnd.ringEquiv x hW).symm
            ((Isogeny.Hom.ofIsogeny φ.dual).comp (β.comp (Isogeny.Hom.ofIsogeny φ)))) =
          (φ.degree : FractionRing (SSEnd x hW)) * ι β) ∧
      ι (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW y.1 y.2).toAffine)) =
        algebraMap (SSEnd x hW) (FractionRing (SSEnd x hW))
          ((SSEnd.ringEquiv x hW).symm (frobEnd x)) := by
  classical
  set e := SSEnd.ringEquiv x hW with he
  set K := FractionRing (SSEnd x hW) with hK
  let T : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+ K :=
    { toFun := fun β => algebraMap (SSEnd x hW) K (e.symm (sandwich φ β))
      map_zero' := by
        have : sandwich φ 0 = 0 := (sandwich_eq_zero φ 0).2 rfl
        simp [this]
      map_add' := fun β β' => by simp [sandwich_add] }
  have hN : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hTmul : ∀ β β', T β * T β' = (φ.degree : K) * T (β * β') := by
    intro β β'
    change algebraMap _ K (e.symm (sandwich φ β)) * algebraMap _ K (e.symm (sandwich φ β')) =
      (φ.degree : K) * algebraMap _ K (e.symm (sandwich φ (β * β')))
    rw [← map_mul, ← map_mul, sandwich_mul, map_zsmul, map_zsmul]
    simp
  have hT1 : T 1 = (φ.degree : K) := by
    change algebraMap _ K (e.symm (sandwich φ 1)) = _
    rw [sandwich_one, map_zsmul, map_one, map_zsmul, map_one]
    simp
  let ι : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine →+* K :=
    { toFun := fun β => T β / (φ.degree : K)
      map_one' := by rw [hT1, div_self hN]
      map_mul' := fun β β' => by
        change T (β * β') / (φ.degree : K) = T β / (φ.degree : K) * (T β' / (φ.degree : K))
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
    have h3 : sandwich φ (β - β') = 0 := by
      have : algebraMap (SSEnd x hW) K (e.symm (sandwich φ (β - β'))) = 0 := h2
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ K), EmbeddingLike.map_eq_zero_iff] at this
      exact this
    exact sub_eq_zero.mp ((sandwich_eq_zero φ _).1 h3)
  · intro β
    change algebraMap _ K (e.symm _) = _
    have : (Hom.ofIsogeny φ.dual) = (Hom.ofIsogeny φ).dual := (Hom.dual_ofIsogeny φ).symm
    rw [this]
    change T β = (φ.degree : K) * (T β / (φ.degree : K))
    rw [mul_comm]; exact (div_mul_cancel₀ _ hN).symm
  · have hfr : sandwich φ (Hom.ofIsogeny (Isogeny.frobeniusIsogeny (shortW y.1 y.2).toAffine)) =
        (φ.degree : ℤ) • frobEnd x := by
      unfold sandwich frobEnd
      rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, Hom.dual_comp_self,
        Hom.degree_ofIsogeny, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp]
    change T _ / (φ.degree : K) = _
    change algebraMap _ K (e.symm (sandwich φ _)) / (φ.degree : K) = _
    rw [hfr, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [Int.cast_natCast, mul_div_cancel_left₀ _ hN]

end FSS

end RamanujanPetersson
