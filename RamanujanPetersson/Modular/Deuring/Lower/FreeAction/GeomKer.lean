module

public import RamanujanPetersson.Modular.Deuring.Waterhouse.Geom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring

/-!
# Geometric kernels of isogenies

For isogenies over a finite field `F`, `geomKer φ` is the subgroup of `Ω`-points killed by `φ`,
`Ω = F̄`. It is the kernel of the base change `φ_Ω` when `φ_Ω` is separable, and composing `φ` with
an isomorphism does not change it.

## Main results

* `Waterhouse.mem_geomKer_iff`: for separable `φ_Ω`, `geomKer φ` is the kernel of `φ_Ω`.
* `Waterhouse.act_ofIsogeny_comp`: the action on `Ω`-points of `u ∘ v` is that of `u` after that of
  `v`.
* `Waterhouse.geomKer_comp_of_degree_one`: `geomKer (θ ∘ ψ) = geomKer ψ` if `deg θ = 1`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Waterhouse

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F] [DecidableEq (AlgebraicClosure F)]

/-- For an isogeny `φ` whose base change `φ_Ω` to `Ω = F̄` is separable, `geomKer φ` is the kernel
`TauCeti.Isogeny.ker` of `φ_Ω`: `P ∈ geomKer φ` iff `equivBaseChangeSelf P ∈ (φ_Ω).ker`. -/
theorem mem_geomKer_iff {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine)
    [Algebra.IsSeparable (φ.map (algebraMap F (AlgebraicClosure F))).fieldPullback.fieldRange
      (W.toAffine.map (algebraMap F (AlgebraicClosure F))).FunctionField]
    (P : GeomPt W) :
    P ∈ geomKer φ ↔
      WeierstrassCurve.Affine.Point.equivBaseChangeSelf
        (W.toAffine.map (algebraMap F (AlgebraicClosure F))) P ∈
        (φ.map (algebraMap F (AlgebraicClosure F))).ker := by
  rw [mem_ker_iff_toPointHom_eq_zero]
  change (act (Hom.ofIsogeny φ)) P = 0 ↔ _
  simp only [act, Hom.ofIsogeny_map, Hom.pointMapHom_apply]
  rw [Hom.pointMap_ofIsogeny_eq_toPointHom]

/-- The action on `Ω`-points of a composite of isogenies is the composite of the actions. -/
theorem act_ofIsogeny_comp {A B C : WeierstrassCurve F} [A.IsElliptic] [B.IsElliptic]
    [C.IsElliptic] (u : Isogeny B.toAffine C.toAffine) (v : Isogeny A.toAffine B.toAffine)
    (P : GeomPt A) :
    act (Hom.ofIsogeny (u.comp v)) P = act (Hom.ofIsogeny u) (act (Hom.ofIsogeny v) P) := by
  have e : Hom.ofIsogeny (u.comp v) = (Hom.ofIsogeny u).comp (Hom.ofIsogeny v) :=
    (Hom.ofIsogeny_comp_ofIsogeny u v).symm
  change (Hom.pointMapHom ((Hom.ofIsogeny (u.comp v)).map _)) P = _
  rw [e, Hom.comp_map, Hom.pointMapHom_apply, Hom.comp_pointMap]
  change _ = (Hom.pointMapHom _) ((Hom.pointMapHom _) P)
  rw [Hom.pointMapHom_apply, Hom.pointMapHom_apply]

/-- The identity isogeny acts on `Ω`-points as the identity. -/
theorem act_ofIsogeny_id (A : WeierstrassCurve F) [A.IsElliptic] (P : GeomPt A) :
    act (Hom.ofIsogeny (Isogeny.id A.toAffine)) P = P := by
  change (Hom.pointMapHom ((Hom.ofIsogeny (Isogeny.id A.toAffine)).map _)) P = _
  rw [← Hom.id_def, Hom.id_map, Hom.pointMapHom_apply, Hom.id_pointMap]

/-- Composing with an isomorphism does not change the geometric kernel:
`geomKer (θ ∘ ψ) = geomKer ψ` if `deg θ = 1`. -/
theorem geomKer_comp_of_degree_one {W W' W'' : WeierstrassCurve F} [W.IsElliptic]
    [W'.IsElliptic] [W''.IsElliptic] (ψ : Isogeny W.toAffine W'.toAffine)
    (θ : Isogeny W'.toAffine W''.toAffine) (hθ : θ.degree = 1) :
    geomKer (θ.comp ψ) = geomKer ψ := by
  obtain ⟨χ, hχ, -⟩ := exists_comp_eq_id_and_comp_eq_id_of_degree_eq_one θ hθ
  have hid : ∀ Q : GeomPt W', act (Hom.ofIsogeny χ) (act (Hom.ofIsogeny θ) Q) = Q := fun Q => by
    rw [← act_ofIsogeny_comp, hχ, act_ofIsogeny_id]
  ext P
  simp only [geomKer, AddMonoidHom.mem_ker]
  rw [act_ofIsogeny_comp]
  constructor
  · intro h
    have := congrArg (act (Hom.ofIsogeny χ)) h
    rw [map_zero, hid] at this
    exact this
  · intro h; rw [h, map_zero]

end RamanujanPetersson.Waterhouse
