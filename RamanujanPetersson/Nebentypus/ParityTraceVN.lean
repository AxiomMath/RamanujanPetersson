module

public import RamanujanPetersson.Nebentypus.ParityAction
public import RamanujanPetersson.Gamma0.Modular.Level.TraceVNAux

/-!
# The trace of a matrix on `VNParity`

`VNParity N w` is a retract of the space of all families `PVec N → ℂ[X]_{≤ w}`: the inclusion
`iVParity N w` and the signed symmetrization `rVParity N w`, which sends `Ψ` to
`v ↦ (Ψ v + (-1)^w Ψ (-v)) / 2` on primitive `v`, satisfy `rVParity ∘ iVParity = id`. Hence the
trace of the action of a matrix `M` on `VNParity N w` is
`(∑_y KfullParity N w M y y) · symTrace w (tr M) (det M)`, where `KfullParity N w M y x` is
`([x · M = y] + (-1)^w [x · M = -y]) / 2` for primitive `y`.

## Main definitions

* `iVParity N w`, `rVParity N w`: the inclusion and the signed symmetrization.
* `KfullParity N w M`: the kernel above.

## Main results

* `trace_restrict_actNParity`: the trace of `actN N w M` on `VNParity N w`.
* `trace_restrict_VNParity`: for `ξ` supported on a determinant `m` coprime to `N`, the trace of
  `ξ` on `VNParity N w` is `∑_M ξ(M) (∑_y KfullParity N w M y y) symTrace w (tr M) (det M)`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus.ParityTrVN

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
open RamanujanPeterssonGeneral.TrVN
open RamanujanPeterssonNebentypus

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- The inclusion `VNParity N w → (PVec N → ℂ[X]_{≤ w})`. -/
def iVParity : VNParity N w →ₗ[ℂ] (PVec N → Vw w) where
  toFun Φ v := ⟨Φ.1 v, (Φ.2 v).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The signed symmetrization `(PVec N → ℂ[X]_{≤ w}) → VNParity N w`:
`Ψ ↦ (v ↦ (Ψ v + centralScalar w • Ψ (-v)) / 2)` on primitive `v`, and `0` elsewhere. -/
def rVParity : (PVec N → Vw w) →ₗ[ℂ] VNParity N w where
  toFun Ψ := ⟨fun v => if addOrderOf v = N then
      (((1 / 2 : ℂ) • (Ψ v + centralScalar w • Ψ (-v)) : Vw w) : ℂ[X])
    else 0, by
    intro v
    refine ⟨?_, fun h => by simp [h], ?_⟩
    · show (if addOrderOf v = N then _ else 0) ∈ degreeLT ℂ (w + 1)
      split_ifs
      · exact Subtype.property _
      · exact zero_mem _
    · by_cases h : addOrderOf v = N
      · simp only [addOrderOf_neg, h, ite_eq_left, neg_neg,
          Submodule.coe_smul, Submodule.coe_add]
        calc
          (1 / 2 : ℂ) •
                ((Ψ (-v) : ℂ[X]) + centralScalar w • (Ψ v : ℂ[X])) =
              (1 / 2 : ℂ) •
                (centralScalar w •
                  ((Ψ v : ℂ[X]) + centralScalar w • (Ψ (-v) : ℂ[X]))) := by
            congr 1
            rw [smul_add, smul_smul, centralScalar_mul_self, one_smul]
            exact add_comm _ _
          _ = centralScalar w •
                ((1 / 2 : ℂ) •
                  ((Ψ v : ℂ[X]) + centralScalar w • (Ψ (-v) : ℂ[X]))) := by
            rw [smul_comm]
      · simp [h, addOrderOf_neg]
    ⟩
  map_add' Ψ Φ := by
    ext1
    funext v
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs
    · simp only [Pi.add_apply, Submodule.coe_smul, Submodule.coe_add, smul_add]
      abel
    · simp
  map_smul' c Ψ := by
    ext1
    funext v
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp only [Pi.smul_apply, Submodule.coe_smul, Submodule.coe_add, smul_add,
        smul_comm c]
    · simp

/-- `rVParity ∘ iVParity = id`. -/
lemma rVParity_iVParity :
    rVParity N w ∘ₗ iVParity N w = LinearMap.id := by
  ext1 Φ
  apply Subtype.ext
  funext v
  by_cases h : addOrderOf v = N
  · simp only [rVParity, iVParity, LinearMap.coe_comp, LinearMap.coe_mk,
      AddHom.coe_mk, Function.comp_apply, LinearMap.id_apply, ite_eq_left h,
      Submodule.coe_smul, Submodule.coe_add]
    rw [(Φ.2 v).2.2, smul_smul, centralScalar_mul_self, one_smul]
    rw [← two_smul ℂ (Φ.1 v), smul_smul]
    norm_num
  · simp [rVParity, iVParity, h, (Φ.2 v).2.1 h]

/-- `iVParity` is injective. -/
lemma iVParity_injective : Function.Injective (iVParity N w) := by
  intro Φ Ψ h
  apply Subtype.ext
  funext v
  have hv := congrFun h v
  exact congrArg Subtype.val hv

/-- `VNParity N w` is a finite `ℂ`-module. -/
instance : Module.Finite ℂ (VNParity N w) :=
  Module.Finite.of_injective (iVParity N w) (iVParity_injective N w)

/-- The kernel `KfullParity N w M y x = ([x · M = y] + centralScalar w · [x · M = -y]) / 2` for
primitive `y`, and `0` for non-primitive `y`. -/
def KfullParity (M : Mat2) (y x : PVec N) : ℂ :=
  if addOrderOf y = N then
    ((if rowAct N x M = y then 1 else 0) +
      centralScalar w * (if rowAct N x M = -y then 1 else 0)) / 2
  else 0

/-- For `Ψ : PVec N → ℂ[X]_{≤ w}`: if `y` is primitive, then
`∑ₓ KfullParity N w M y x • RM w M (Ψ x)` is
`(1/2) (∑ₓ K1 N M y x • RM w M (Ψ x) + centralScalar w • ∑ₓ K1 N M (-y) x • RM w M (Ψ x))`, and
otherwise it is `0`. -/
lemma keyParity (M : Mat2) (y : PVec N) (Ψ : PVec N → Vw w) :
    (if addOrderOf y = N then
      (1 / 2 : ℂ) •
        (∑ x, K1 N M y x • RM w M (Ψ x) +
          centralScalar w • ∑ x, K1 N M (-y) x • RM w M (Ψ x))
    else 0 : Vw w) =
      ∑ x, KfullParity N w M y x • RM w M (Ψ x) := by
  split_ifs with h
  · rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul, ← add_smul, smul_smul]
    congr 1
    simp only [K1, KfullParity, ite_eq_left h]
    ring
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    simp [KfullParity, h]

/-- `iVParity ∘ rVParity ∘ blockOp (RM w M) (K1 N M) = blockOp (RM w M) (KfullParity N w M)`. -/
lemma iVParity_rVParity_blockOp (M : Mat2) :
    iVParity N w ∘ₗ rVParity N w ∘ₗ blockOp w (RM w M) (K1 N M) =
      blockOp w (RM w M) (KfullParity N w M) := by
  refine LinearMap.ext fun Ψ => ?_
  funext y
  apply Subtype.ext
  show _ = ((∑ x, KfullParity N w M y x • RM w M (Ψ x) : Vw w) : ℂ[X])
  rw [← keyParity N w M y Ψ]
  simp only [LinearMap.coe_comp, Function.comp_apply, iVParity, rVParity,
    LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp [blockOp]

/-- If `actN N w M` preserves `VNParity N w`, then `iVParity` intertwines its restriction to
`VNParity N w` with `blockOp (RM w M) (K1 N M)`. -/
lemma iVParity_restrict (M : Mat2)
    (h : ∀ x ∈ VNParity N w, actN N w M x ∈ VNParity N w)
    (Φ : VNParity N w) :
    iVParity N w ((actN N w M).restrict h Φ) =
      blockOp w (RM w M) (K1 N M) (iVParity N w Φ) := by
  funext y
  apply Subtype.ext
  show (actN N w M Φ.1) y =
    ((∑ x, K1 N M y x • RM w M (iVParity N w Φ x) : Vw w) : ℂ[X])
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter,
    Submodule.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : rowAct N x M = y <;>
    simp [K1, hx, RM_coe, iVParity]

/-- If `actN N w M` preserves `VNParity N w`, its restriction to `VNParity N w` is
`rVParity ∘ blockOp (RM w M) (K1 N M) ∘ iVParity`. -/
lemma restrict_eq_parity (M : Mat2)
    (h : ∀ x ∈ VNParity N w, actN N w M x ∈ VNParity N w) :
    (actN N w M).restrict h =
      rVParity N w ∘ₗ blockOp w (RM w M) (K1 N M) ∘ₗ iVParity N w := by
  refine LinearMap.ext fun Φ => ?_
  have hi := congrArg (rVParity N w) (iVParity_restrict N w M h Φ)
  rw [← LinearMap.comp_apply (rVParity N w) (iVParity N w),
    rVParity_iVParity] at hi
  simpa using hi

/-- If `actN N w M` preserves `VNParity N w`, the trace of its restriction to `VNParity N w` is
`(∑_y KfullParity N w M y y) * symTrace w (tr M) (det M)`. -/
theorem trace_restrict_actNParity (M : Mat2)
    (h : ∀ x ∈ VNParity N w, actN N w M x ∈ VNParity N w) :
    LinearMap.trace ℂ (VNParity N w) ((actN N w M).restrict h) =
      (∑ y, KfullParity N w M y y) *
        (symTrace w M.trace M.det : ℂ) := by
  rw [restrict_eq_parity N w M h, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' (iVParity N w)
      (rVParity N w ∘ₗ blockOp w (RM w M) (K1 N M)),
    iVParity_rVParity_blockOp, trace_blockOp]
  congr 1
  exact trace_polyActW w M

/-- For `ξ` supported on matrices of determinant `m` coprime to `N`, the trace of `algActN N w ξ`
on `VNParity N w` is `∑_M ξ(M) (∑_y KfullParity N w M y y) symTrace w (tr M) (det M)`. -/
theorem trace_restrict_VNParity (m : ℕ) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) :
    LinearMap.trace ℂ (VNParity N w)
      (restrictOp (VNParity N w) (algActN N w ξ)) =
      ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) *
          ((∑ y, KfullParity N w M y y) *
            (symTrace w M.trace M.det : ℂ)) := by
  have hunit : ∀ M ∈ ξ.coeff.support,
      IsUnit ((M.det : ℤ) : ZMod N) := by
    intro M hM
    rw [hS M hM, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime m N).2 hm
  have hM : ∀ M ∈ ξ.coeff.support, ∀ x ∈ VNParity N w,
      actN N w M x ∈ VNParity N w :=
    fun M hMs x hx => actN_mem_VNParity N w M (hunit M hMs) x hx
  have hξ : ∀ x ∈ VNParity N w,
      algActN N w ξ x ∈ VNParity N w := by
    intro x hx
    simp only [algActN, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun M hMs =>
      Submodule.smul_mem _ _ (hM M hMs x hx)
  have happ : ∀ (f : FunN N →ₗ[ℂ] FunN N)
      (h : ∀ x ∈ VNParity N w, f x ∈ VNParity N w)
      (x : VNParity N w),
      ((restrictOp (VNParity N w) f x : VNParity N w) : FunN N) = f x := by
    intro f h x
    simp [restrictOp, dite_eq_left h]
  have hres : restrictOp (VNParity N w) (algActN N w ξ) =
      ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) • restrictOp (VNParity N w) (actN N w M) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [happ _ hξ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum,
      Submodule.coe_smul, algActN]
    refine Finset.sum_congr rfl fun M hMs => ?_
    rw [happ _ (hM M hMs)]
  rw [hres, map_sum]
  refine Finset.sum_congr rfl fun M hMs => ?_
  rw [map_smul, restrictOp, dite_eq_left (hM M hMs),
    trace_restrict_actNParity N w M _, smul_eq_mul]

end RamanujanPeterssonNebentypus.ParityTrVN
