module

public import RamanujanPetersson.Geometric.Setup

/-!
# `U ×_{F_p} F̄_p` is connected

For every field `K` over `F_p`, the ring `K ⊗_{F_p} F_p[T][1/(T (T - 1728))]` is a domain, so the
base change of `U` to `F̄_p` is connected.

## Main results

* `isDomain_tensor_jLineRing`: `K ⊗_{F_p} F_p[T][1/(T (T - 1728))]` is a domain.
* `connectedSpace_jLine_pullback`: `U ×_{F_p} F̄_p` is connected.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology TensorProduct Polynomial

namespace RamanujanPetersson

variable (p : ℕ) [Fact p.Prime]

section

variable (K : Type) [Field K] [Algebra (ZMod p) K]

/-- `K ⊗_{F_p} F_p[T]` is a domain. -/
instance : IsDomain (K ⊗[ZMod p] (ZMod p)[X]) :=
  (polyEquivTensor (ZMod p) K).toRingEquiv.symm.toMulEquiv.isDomain

/-- `K ⊗_{F_p} F_p[T][1/(T (T - 1728))]` is a domain for every field `K` over `F_p`. -/
theorem isDomain_tensor_jLineRing : IsDomain (K ⊗[ZMod p] jLineRing p) := by
  set M : Submonoid (ZMod p)[X] := Submonoid.powers (jLineDisc p) with hM
  let M' : Submonoid (K ⊗[ZMod p] (ZMod p)[X]) :=
    M.map (Algebra.TensorProduct.includeRight (R := ZMod p) (A := K))
  letI : Algebra (K ⊗[ZMod p] (ZMod p)[X]) (K ⊗[ZMod p] jLineRing p) :=
    (Algebra.TensorProduct.map (AlgHom.id (ZMod p) K)
      (IsScalarTower.toAlgHom (ZMod p) (ZMod p)[X] (jLineRing p))).toAlgebra
  haveI : IsScalarTower K (K ⊗[ZMod p] (ZMod p)[X]) (K ⊗[ZMod p] jLineRing p) :=
    .of_algebraMap_eq <| by intro; simp [RingHom.algebraMap_toAlgebra]
  haveI : IsLocalization M' (K ⊗[ZMod p] jLineRing p) :=
    IsLocalization.tensorProduct_tensorProduct_right (ZMod p) K M (jLineRing p)
      (by
        apply RingHom.ext; intro x
        simp [RingHom.algebraMap_toAlgebra, Algebra.TensorProduct.map_tmul])
  refine IsLocalization.isDomain_of_le_nonZeroDivisors (M := M') _ ?_
  have hd : (Algebra.TensorProduct.includeRight (R := ZMod p) (A := K) (jLineDisc p)) ≠ 0 := by
    intro h
    have := Algebra.TensorProduct.includeRight_injective (R := ZMod p) (A := K)
      (B := (ZMod p)[X]) (algebraMap (ZMod p) K).injective
    have h0 := this (h.trans (map_zero _).symm)
    have h1 : (1728 : (ZMod p)[X]) = C 1728 := (map_ofNat C 1728).symm
    refine mul_ne_zero X_ne_zero ?_ h0
    rw [h1]
    exact X_sub_C_ne_zero _
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine mem_nonZeroDivisors_of_ne_zero ?_
  simpa using pow_ne_zero n hd

end

/-- The base change `U ×_{F_p} F̄_p` of `U` is connected. -/
theorem connectedSpace_jLine_pullback :
    ConnectedSpace ↥(Limits.pullback (jLineHom p)
      (Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))))) := by
  haveI : IsDomain (jLineRing p ⊗[ZMod p] AlgebraicClosure (ZMod p)) :=
    haveI := isDomain_tensor_jLineRing p (AlgebraicClosure (ZMod p))
    (Algebra.TensorProduct.comm (ZMod p) (jLineRing p) (AlgebraicClosure (ZMod p))).toRingEquiv.toMulEquiv.isDomain _
  haveI : IsDomain ↑(CommRingCat.of (jLineRing p ⊗[ZMod p] AlgebraicClosure (ZMod p))) := this
  haveI : ConnectedSpace (Spec (CommRingCat.of (jLineRing p ⊗[ZMod p] AlgebraicClosure (ZMod p)))) := by
    set_option synthInstance.maxHeartbeats 200000 in infer_instance
  let e := Scheme.homeoOfIso (pullbackSpecIso (ZMod p) (jLineRing p) (AlgebraicClosure (ZMod p)))
  exact e.symm.surjective.connectedSpace e.symm.continuous

end RamanujanPetersson
