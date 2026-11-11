module

public import RamanujanPetersson.Gamma0.Modular.Level.Action
public import RamanujanPetersson.Gamma0.Modular.Level.BlockTrace

/-!
# `VN` as a retract of `PVec N → ℂ[X]_{≤ w}`

The inclusion `iV : VN → (PVec N → ℂ[X]_{≤ w})` has the symmetrization `rV` as a retraction.
Through them, `actN N w M` on `VN` becomes a block operator with kernel `Kfull N M` and blocks
`polyActW w M`, so its trace is `(∑_y Kfull N M y y) · symTrace w (tr M) (det M)`; for `N ≥ 3`,
`∑_y Kfull N M y y = fixN N M`.

## Main definitions

* `iV`, `rV`: the inclusion and the symmetrization retraction.
* `RM w M`: `polyActW w M` as an endomorphism of `ℂ[X]_{≤ w}`.
* `K1 N M`, `Kfull N M`: the kernels of the block operators.
* `fixSet N M`: the primitive vectors `x` with `x · M = ±x`.

## Main results

* `trace_restrict_actN`: `tr(actN N w M | VN) = (∑_y Kfull N M y y) · symTrace w (tr M) (det M)`.
* `sum_Kfull`: `∑_y Kfull N M y y = fixN N M`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral.TrVN

open RamanujanPetersson Polynomial Finset

variable (N : ℕ) [NeZero N] (w : ℕ)

/-- The inclusion `VN → (PVec N → ℂ[X]_{≤ w})`. -/
def iV : VN N w →ₗ[ℂ] (PVec N → Vw w) where
  toFun Φ v := ⟨Φ.1 v, (Φ.2 v).1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The symmetrization retraction `(PVec N → ℂ[X]_{≤ w}) → VN`: `Ψ ↦ (v ↦ (Ψ v + Ψ (-v)) / 2)` on
primitive `v`, and `0` elsewhere. -/
def rV : (PVec N → Vw w) →ₗ[ℂ] VN N w where
  toFun Ψ := ⟨fun v => if addOrderOf v = N then
      (((1 / 2 : ℂ) • (Ψ v + Ψ (-v)) : Vw w) : ℂ[X]) else 0, by
    intro v
    refine ⟨?_, fun h => by simp [h], ?_⟩
    · show (if addOrderOf v = N then _ else 0) ∈ _
      split_ifs
      · exact Subtype.property _
      · exact zero_mem _
    · simp only [addOrderOf_neg, neg_neg, add_comm (Ψ (-v))]⟩
  map_add' Ψ Φ := by
    ext1; funext v
    simp only [Submodule.coe_add, Pi.add_apply]
    split_ifs
    · simp only [Pi.add_apply, Submodule.coe_smul, Submodule.coe_add, smul_add]; abel
    · simp
  map_smul' c Ψ := by
    ext1; funext v
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · simp only [Pi.smul_apply, Submodule.coe_smul, Submodule.coe_add, smul_add, smul_comm c]
    · simp

/-- `rV ∘ iV = id`. -/
lemma rV_iV : rV N w ∘ₗ iV N w = LinearMap.id := by
  ext1 Φ
  apply Subtype.ext; funext v
  by_cases h : addOrderOf v = N
  · simp only [rV, iV, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
      LinearMap.id_apply, ite_eq_left h, Submodule.coe_smul, Submodule.coe_add]
    rw [(Φ.2 v).2.2]
    rw [← two_smul ℂ (Φ.1 v), smul_smul]; norm_num
  · simp [rV, iV, h, (Φ.2 v).2.1 h]

/-- `iV` is injective. -/
lemma iV_injective : Function.Injective (iV N w) := by
  intro Φ Ψ h
  apply Subtype.ext; funext v
  have := congrFun h v
  exact congrArg Subtype.val this

/-- `ℂ[X]_{≤ w}` is a finite `ℂ`-module. -/
instance : Module.Finite ℂ (Vw w) := Module.Finite.of_basis (degLTbasis w)

/-- `VN N w` is a finite `ℂ`-module. -/
instance : Module.Finite ℂ (VN N w) := Module.Finite.of_injective (iV N w) (iV_injective N w)

/-- `polyActW w M` as an endomorphism of `ℂ[X]_{≤ w}`. -/
def RM (w : ℕ) (M : Mat2) : Module.End ℂ (Vw w) :=
  rhoE w (M 0 0 : ℂ) (M 0 1 : ℂ) (M 1 0 : ℂ) (M 1 1 : ℂ)

/-- `RM w M P = polyActW w M P`, as polynomials. -/
lemma RM_coe (M : Mat2) (P : Vw w) : ((RM w M P : Vw w) : ℂ[X]) = polyActW w M P := rfl

/-- The indicator `K1 N M y x` of `x · M = y`. -/
def K1 (M : Mat2) (y x : PVec N) : ℂ := if rowAct N x M = y then 1 else 0

/-- The kernel `Kfull N M y x = ([x · M = y] + [x · M = -y]) / 2` for primitive `y`, and `0` for
non-primitive `y`. -/
def Kfull (M : Mat2) (y x : PVec N) : ℂ :=
  if addOrderOf y = N then
    ((if rowAct N x M = y then 1 else 0) + (if rowAct N x M = -y then 1 else 0)) / 2 else 0

/-- For `Ψ : PVec N → ℂ[X]_{≤ w}`: if `y` is primitive, the average of
`∑ₓ K1 N M y x • RM w M (Ψ x)` and `∑ₓ K1 N M (-y) x • RM w M (Ψ x)` is
`∑ₓ Kfull N M y x • RM w M (Ψ x)`, and otherwise the latter sum is `0`. -/
lemma key (M : Mat2) (y : PVec N) (Ψ : PVec N → Vw w) :
    (if addOrderOf y = N then (1 / 2 : ℂ) • (∑ x, K1 N M y x • RM w M (Ψ x) +
        ∑ x, K1 N M (-y) x • RM w M (Ψ x)) else 0 : Vw w) =
      ∑ x, Kfull N M y x • RM w M (Ψ x) := by
  split_ifs with h
  · rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_smul, smul_smul]
    congr 1
    simp only [K1, Kfull, ite_eq_left h]
    ring
  · refine (Finset.sum_eq_zero fun x _ => ?_).symm
    simp [Kfull, h]

/-- `iV ∘ rV ∘ blockOp (RM w M) (K1 N M) = blockOp (RM w M) (Kfull N M)`. -/
lemma iV_rV_blockOp (M : Mat2) :
    iV N w ∘ₗ rV N w ∘ₗ blockOp w (RM w M) (K1 N M) = blockOp w (RM w M) (Kfull N M) := by
  refine LinearMap.ext fun Ψ => ?_
  funext y
  apply Subtype.ext
  show _ = ((∑ x, Kfull N M y x • RM w M (Ψ x) : Vw w) : ℂ[X])
  rw [← key N w M y Ψ]
  simp only [LinearMap.coe_comp, Function.comp_apply, iV, rV, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs <;> simp [blockOp]

/-- For `w` even and `det M` a unit mod `N`, `iV` intertwines the restriction of `actN N w M` to
`VN` with `blockOp (RM w M) (K1 N M)`. -/
lemma iV_restrict (hw : Even w) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w) (Φ : VN N w) :
    iV N w ((actN N w M).restrict h Φ) = blockOp w (RM w M) (K1 N M) (iV N w Φ) := by
  funext y
  apply Subtype.ext
  show (actN N w M Φ.1) y = ((∑ x, K1 N M y x • RM w M (iV N w Φ x) : Vw w) : ℂ[X])
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_filter, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : rowAct N x M = y <;> simp [K1, hx, RM_coe, iV]

/-- For `w` even and `det M` a unit mod `N`, the restriction of `actN N w M` to `VN` is
`rV ∘ blockOp (RM w M) (K1 N M) ∘ iV`. -/
lemma restrict_eq (hw : Even w) (M : Mat2) (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    (actN N w M).restrict h = rV N w ∘ₗ blockOp w (RM w M) (K1 N M) ∘ₗ iV N w := by
  refine LinearMap.ext fun Φ => ?_
  have := congrArg (rV N w) (iV_restrict N w hw M hM h Φ)
  rw [← LinearMap.comp_apply (rV N w) (iV N w), rV_iV] at this
  simpa using this

/-- For `w` even and `det M` a unit mod `N`:
`tr(actN N w M | VN) = (∑_y Kfull N M y y) · symTrace w (tr M) (det M)`. -/
lemma trace_restrict_actN (hw : Even w) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N))
    (h : ∀ x ∈ VN N w, actN N w M x ∈ VN N w) :
    LinearMap.trace ℂ (VN N w) ((actN N w M).restrict h) =
      (∑ y, Kfull N M y y) * (symTrace w M.trace M.det : ℂ) := by
  rw [restrict_eq N w hw M h hM, ← LinearMap.comp_assoc,
    LinearMap.trace_comp_comm' (iV N w) (rV N w ∘ₗ blockOp w (RM w M) (K1 N M)),
    iV_rV_blockOp, trace_blockOp]
  congr 1
  exact trace_polyActW w M

/-- `(-v) · M = -(v · M)`. -/
lemma rowAct_neg (M : Mat2) (v : PVec N) : rowAct N (-v) M = -rowAct N v M := by
  simp [rowAct, Matrix.neg_vecMul]

/-- For `N ≥ 3`, a primitive vector `v ∈ (ZMod N)²` satisfies `v ≠ -v`. -/
lemma ne_neg_of_prim (hN : 3 ≤ N) {v : PVec N} (hv : addOrderOf v = N) : v ≠ -v := by
  intro h
  have h2 : (2 : ℕ) • v = 0 := by
    rw [two_nsmul]; nth_rewrite 1 [h]; exact neg_add_cancel v
  have := (addOrderOf_dvd_iff_nsmul_eq_zero).2 h2
  rw [hv] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- The primitive vectors `x ∈ (ZMod N)²` with `x · M = ±x`. -/
def fixSet (M : Mat2) : Finset (PVec N) :=
  {v : PVec N | addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)}

/-- For `N ≥ 3`, `fixSet N M` has even cardinality. -/
lemma even_card_fixSet (hN : 3 ≤ N) (M : Mat2) : Even (fixSet N M).card := by
  have h : ∑ v ∈ fixSet N M, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun v _ => -v) (fun v _ => by
      rw [← two_mul]; exact (by decide : (2 : ZMod 2) = 0) ▸ zero_mul _) (fun v hv _ => ?_)
      (fun v hv => ?_) (fun v _ => neg_neg v)
    · intro h
      simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ne_neg_of_prim N hN hv.1 h.symm
    · simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨by rw [addOrderOf_neg]; exact hv.1, ?_⟩
      rw [rowAct_neg]
      rcases hv.2 with h | h
      · left; simp [h]
      · right; simp [h]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

/-- For `N ≥ 3`, `∑_y Kfull N M y y = fixN N M`. -/
lemma sum_Kfull (hN : 3 ≤ N) (M : Mat2) : ∑ y, Kfull N M y y = (fixN N M : ℂ) := by
  have hfix : fixN N M = (fixSet N M).card / 2 := rfl
  obtain ⟨k, hk⟩ := even_card_fixSet N hN M
  have hk2 : (fixSet N M).card / 2 = k := by omega
  have e1 : ∀ y, Kfull N M y y = if y ∈ fixSet N M then (1 / 2 : ℂ) else 0 := by
    intro y
    by_cases hy : addOrderOf y = N
    · have h3 := ne_neg_of_prim N hN hy
      by_cases h1 : rowAct N y M = y
      · have h2 : rowAct N y M ≠ -y := fun h => ne_neg_of_prim N hN hy (h1.symm.trans h)
        simp [Kfull, fixSet, hy, h1, h2, h3, h3.symm]
      · by_cases h2 : rowAct N y M = -y
        · simp [Kfull, fixSet, hy, h1, h2, h3, h3.symm]
        · simp [Kfull, fixSet, hy, h1, h2, h3, h3.symm]
    · simp [Kfull, fixSet, hy]
  simp only [e1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rw [hfix, hk2, hk]
  push_cast; ring

end RamanujanPeterssonGeneral.TrVN
