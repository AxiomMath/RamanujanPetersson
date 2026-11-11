module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Basic

/-!
# Embedding the endomorphism ring of an isogenous curve

For an isogeny `φ : W → W'` of elliptic curves over a finite field with `W` ordinary, the map
`β ↦ φ̂ ∘ β ∘ φ / deg φ` embeds `End(W')` into the fraction field of `End(W)`, sending the
Frobenius endomorphism of `W'` to that of `W`.

## Main results

* `exists_endEmbedding_volc`: the embedding exists, with these properties.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

open TauCeti
open TauCeti.Isogeny (Hom)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]


/-- For an isogeny `φ : W → W'` of elliptic curves over a finite field `F`, with `W` ordinary,
there is an injective ring homomorphism `ι` from `End(W')` to the fraction field of
`TauCeti.OrdinaryEnd hW` with `deg φ · ι β = φ̂ ∘ β ∘ φ` for every `β`, sending the Frobenius
endomorphism of `W'` to that of `W`. -/
theorem exists_endEmbedding_volc (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic] (hW : W.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) :
    ∃ ι : Isogeny.Hom W'.toAffine W'.toAffine →+*
        FractionRing (OrdinaryEnd hW),
      Function.Injective ι ∧
      (∀ β, algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm
            ((Isogeny.Hom.ofIsogeny φ.dual).comp (β.comp (Isogeny.Hom.ofIsogeny φ)))) =
          (φ.degree : FractionRing (OrdinaryEnd hW)) * ι β) ∧
      ι (Isogeny.Hom.ofIsogeny (Isogeny.frobeniusIsogeny W'.toAffine)) =
        algebraMap (OrdinaryEnd hW) (FractionRing (OrdinaryEnd hW))
          ((OrdinaryEnd.ringEquiv hW).symm (frobEnd_volc W)) := by
  classical
  set e := OrdinaryEnd.ringEquiv hW with he
  set K := FractionRing (OrdinaryEnd hW) with hK
  let T : Hom W'.toAffine W'.toAffine →+ K :=
    { toFun := fun β => algebraMap (OrdinaryEnd hW) K (e.symm (sandwich φ β))
      map_zero' := by
        have : sandwich φ 0 = 0 := (sandwich_eq_zero φ 0).2 rfl
        simp [this]
      map_add' := fun β β' => by simp [sandwich_add] }
  have hN : (φ.degree : K) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  have hTmul : ∀ β β', T β * T β' = (φ.degree : K) * T (β * β') := by
    intro β β'
    show algebraMap _ K (e.symm (sandwich φ β)) * algebraMap _ K (e.symm (sandwich φ β')) =
      (φ.degree : K) * algebraMap _ K (e.symm (sandwich φ (β * β')))
    rw [← map_mul, ← map_mul, sandwich_mul, map_zsmul, map_zsmul]
    simp
  have hT1 : T 1 = (φ.degree : K) := by
    show algebraMap _ K (e.symm (sandwich φ 1)) = _
    rw [sandwich_one, map_zsmul, map_one, map_zsmul, map_one]
    simp
  let ι : Hom W'.toAffine W'.toAffine →+* K :=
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
    have h3 : sandwich φ (β - β') = 0 := by
      have : algebraMap (OrdinaryEnd hW) K (e.symm (sandwich φ (β - β'))) = 0 := h2
      rw [map_eq_zero_iff _ (IsFractionRing.injective _ K), EmbeddingLike.map_eq_zero_iff] at this
      exact this
    exact sub_eq_zero.mp ((sandwich_eq_zero φ _).1 h3)
  · intro β
    show algebraMap _ K (e.symm _) = _
    have : (Hom.ofIsogeny φ.dual) = (Hom.ofIsogeny φ).dual := (Hom.dual_ofIsogeny φ).symm
    rw [this]
    show T β = (φ.degree : K) * (T β / (φ.degree : K))
    rw [mul_comm]; exact (div_mul_cancel₀ _ hN).symm
  · have hfr : sandwich φ (Hom.ofIsogeny (Isogeny.frobeniusIsogeny W'.toAffine)) =
        (φ.degree : ℤ) • frobEnd_volc W := by
      unfold sandwich frobEnd_volc
      rw [Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.comp_assoc, Hom.dual_comp_self,
        Hom.degree_ofIsogeny, ← natCast_zsmul, Hom.zsmul_comp, Hom.id_comp]
    show T _ / (φ.degree : K) = _
    show algebraMap _ K (e.symm (sandwich φ _)) / (φ.degree : K) = _
    rw [hfr, map_zsmul, map_zsmul]
    simp only [zsmul_eq_mul]
    rw [Int.cast_natCast, mul_div_cancel_left₀ _ hN]

end RamanujanPeterssonGeneral
