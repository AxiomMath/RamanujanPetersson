module

public import RamanujanPetersson.EllipticCurve.RationalHom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge.Reduce

/-!
# A rational endomorphism is a TauCeti endomorphism

Let `k` be algebraically closed, `W / k` elliptic, and `ν` an additive map on points given off a
finite set of `x`-coordinates by rational functions `(nX/dX, nY/dY)`
(`WeierstrassCurve.Affine.IsRationalHom`). Then `ν` is the point map of an endomorphism
`f : TauCeti.Isogeny.Hom W W`; `ν = 0` gives `f = 0`.

## Main results

* `CM.exists_hom_pointMap_eq_of_isRationalHom`: `f.pointMap = ν` for some `f : Hom W W`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.CM

open WeierstrassCurve.Affine

/-- Over an algebraically closed field `k`, a rational additive map `ν` on the points of an
elliptic curve `W` (`WeierstrassCurve.Affine.IsRationalHom`) is the point map of an endomorphism
`f : TauCeti.Isogeny.Hom W W`. -/
theorem exists_hom_pointMap_eq_of_isRationalHom {k : Type*} [Field k] [IsAlgClosed k]
    [DecidableEq k] (W : WeierstrassCurve k) [W.IsElliptic]
    {ν : W.toAffine.Point →+ W.toAffine.Point} (hν : WeierstrassCurve.Affine.IsRationalHom ν) :
    ∃ f : TauCeti.Isogeny.Hom W.toAffine W.toAffine, ∀ P, f.pointMap P = ν P := by
  rcases hν with h0 | ⟨nX, dX, nY, dY, B, hB, hrep⟩
  · exact ⟨0, fun P => by rw [h0]; simp⟩
  classical
  let E := W.toAffine
  have H : Rep E ν B nX dX nY dY := hrep
  set T := genPoint E hB H with hT
  have hwinf : (TauCeti.Place.infinity E).degree = 1 := TauCeti.Place.degree_infinity
  set c := reductionOfDegreeEqOne E hwinf T with hc
  have hmem : T - Point.baseChange (W' := E) k E.FunctionField c ∈
      polePoints E (TauCeti.Place.infinity E) := sub_reductionOfDegreeEqOne_mem_polePoints E hwinf T
  set f := TauCeti.Isogeny.Hom.ofPolePoint (W₁ := E) (W₂ := E)
    ⟨T - Point.baseChange (W' := E) k E.FunctionField c, hmem⟩ with hf
  have hftaut : f.tautologicalPoint = T - Point.baseChange (W' := E) k E.FunctionField c :=
    TauCeti.Isogeny.Hom.tautologicalPoint_ofPolePoint _
  refine ⟨f, ?_⟩
  have hgood : ∀ P ∈ Good E B, f.pointMap P = ν P - (Point.equivBaseChangeSelf E).symm c := by
    rintro _ ⟨x, y, h, rfl, hx⟩
    rw [TauCeti.Isogeny.Hom.pointMap_eq_iff,
      ← reductionOfDegreeEqOne_eq_iff E (E.pointEquivDegreeOnePlace (.some x y h)).2, hftaut,
      map_sub, reductionOfDegreeEqOne_baseChange, reduction_genPoint E hB H x y h hx, map_sub,
      AddEquiv.apply_symm_apply]
  have hg : ∀ P ∈ Good E B, (ν - f.pointMapHom) P = (Point.equivBaseChangeSelf E).symm c := by
    intro P hP
    rw [AddMonoidHom.sub_apply, TauCeti.Isogeny.Hom.pointMapHom_apply, hgood P hP]
    abel
  have hc' : (Point.equivBaseChangeSelf E).symm c = 0 := const_eq_zero_of_good E hB _ _ hg
  have hzero : ν - f.pointMapHom = 0 :=
    addMonoidHom_ext_of_good E hB _ _ (fun P hP => by rw [hg P hP, hc']; rfl)
  intro P
  have := congrArg (fun g => g P) hzero
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.zero_apply, TauCeti.Isogeny.Hom.pointMapHom_apply,
    sub_eq_zero] at this
  exact this.symm

end RamanujanPetersson.CM
