module

public import RamanujanPetersson.EllipticSums
public import RamanujanPetersson.Modular.Basic

/-!
# `traceFrob` is invariant under ring isomorphisms of the base field

## Main definitions

* `pointEquivMapRingEquiv`: the bijection between the points of `W` and of its transport along a
  ring isomorphism `e : F ≃+* F'`.

## Main results

* `traceFrob_map_ringEquiv`: `traceFrob (W.map e) = traceFrob W`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open WeierstrassCurve WeierstrassCurve.Affine

variable {F F' : Type*} [Field F] [Field F']

/-- Points of `W` and of its transport along a ring isomorphism `e` correspond:
`(x, y) ↦ (e x, e y)`, `O ↦ O`. -/
noncomputable def pointEquivMapRingEquiv (W : WeierstrassCurve F) (e : F ≃+* F') :
    W.toAffine.Point ≃ (W.map (e : F →+* F')).toAffine.Point :=
  Equiv.ofBijective
    (fun P => match P with
      | .zero => .zero
      | .some x y h => .some (e x) (e y)
          ((W.toAffine.map_nonsingular (f := (e : F →+* F')) e.injective x y).mpr h))
    (by
      constructor
      · rintro (_ | ⟨x, y, h⟩) (_ | ⟨x', y', h'⟩) hPP
        · rfl
        · cases hPP
        · cases hPP
        · have h1 := Point.some.inj hPP
          simp only [Point.some.injEq]
          exact ⟨e.injective h1.1, e.injective h1.2⟩
      · rintro (_ | ⟨x, y, h⟩)
        · exact ⟨.zero, rfl⟩
        · refine ⟨.some (e.symm x) (e.symm y) ?_, ?_⟩
          · rw [← W.toAffine.map_nonsingular (f := (e : F →+* F')) e.injective]
            simpa using h
          · simp)

/-- For finite fields `F ≃+* F'`, the transported curve has the same trace of Frobenius:
`traceFrob (W.map e) = traceFrob W`. -/
theorem traceFrob_map_ringEquiv [Fintype F] [Fintype F'] (W : WeierstrassCurve F) (e : F ≃+* F') :
    traceFrob (W.map (e : F →+* F')) = traceFrob W := by
  unfold traceFrob
  rw [Nat.card_congr (pointEquivMapRingEquiv W e), Fintype.card_congr e.toEquiv]

end RamanujanPetersson
