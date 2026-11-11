module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.ActionAux

/-!
# The action of `ℚ[M₂(ℤ)]` on level-`N` families

The action of matrices on the families `PVec N → ℂ[X]` reverses products:
`actN (M * M') = actN M' ∘ actN M`. Its linear extension `algActN` is additive and `ℚ`-linear in
`ξ`, and on `VN` it is a right action of `ℚ[M₂(ℤ)]`: `[1]` acts as the identity and
`algActN (ξ * η) = algActN η ∘ algActN ξ`. For even `w`, matrices whose determinant is a unit mod
`N` preserve `VN`, and the action of `ξ` on `VN` only depends on `ξ` modulo `±1`. The quotient
`VMod N w` is finite-dimensional.

## Main results

* `actN_mul`: `actN (M * M') = actN M' ∘ actN M`.
* `algActN_add`, `algActN_smul`, `algActN_hk`: `algActN` is additive and `ℚ`-linear in `ξ`, and
  `algActN [M] = actN M`.
* `algActN_one`, `algActN_mul`: on `VN`, `[1]` acts as the identity and
  `algActN (ξ * η) = algActN η ∘ algActN ξ`.
* `actN_mem_VN`: for even `w`, a matrix whose determinant is a unit mod `N` maps `VN` into itself.
* `algActN_pmEq`: for even `w`, the action of `ξ` on `VN` only depends on `ξ` modulo `±1`.
* `finiteDimensional_VMod`: `VMod N w` is finite-dimensional over `ℂ`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- `actN N w M Φ y` is the sum of `polyActW w M (Φ x)` over the `x` with `x · M = y` (mod `N`). -/
theorem actN_apply (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (Φ : FunN N) (y : PVec N) :
    actN N w M Φ y = ∑ x with rowAct N x M = y, polyActW w M (Φ x) := rfl

/-- `actN` reverses products: `actN N w (M * M') Φ = actN N w M' (actN N w M Φ)`. -/
theorem actN_mul (N : ℕ) [NeZero N] (w : ℕ) (M M' : Mat2) (Φ : FunN N) :
    actN N w (M * M') Φ = actN N w M' (actN N w M Φ) := by
  classical
  ext1 y
  rw [actN_apply, actN_apply]
  simp only [actN_apply, map_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := {x | rowAct N x (M * M') = y})
    (t := {z | rowAct N z M' = y}) (g := fun x => rowAct N x M)]
  · refine Finset.sum_congr rfl fun z hz => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : rowAct N x M = z
    · simp [h, rowAct_mul, hz, polyActW_mul]
    · simp [h]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [← hx, rowAct_mul]

/-- `algActN N w ξ = ∑_{M ∈ s} ξ(M) • actN N w M` for every finite set `s` of matrices containing
the support of `ξ`. -/
theorem algActN_eq_sum (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) (s : Finset Mat2)
    (h : ξ.coeff.support ⊆ s) :
    algActN N w ξ = ∑ M ∈ s, (ξ.coeff M : ℂ) • actN N w M := by
  unfold algActN
  refine Finset.sum_subset h fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]; simp

/-- If `det M` is a unit mod `N`, then `x ↦ x · M` is injective on `(ZMod N)²`. -/
theorem rowAct_inj (N : ℕ) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N)) :
    Function.Injective fun x : PVec N => rowAct N x M := by
  have hd : IsUnit (matN N M).det := by
    have : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
      unfold matN
      exact (RingHom.map_det (Int.castRingHom (ZMod N)) M).symm
    rw [this]; exact hM
  intro x y h
  have h1 : (matN N M) * (matN N M)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hd
  have := congrArg (fun z => Matrix.vecMul z (matN N M)⁻¹) h
  simpa [rowAct, Matrix.vecMul_vecMul, h1] using this

/-- If `det M` is a unit mod `N`, then `x · M` has the same additive order as `x`. -/
theorem rowAct_addOrderOf (N : ℕ) (M : Mat2) (hM : IsUnit ((M.det : ℤ) : ZMod N)) (x : PVec N) :
    addOrderOf (rowAct N x M) = addOrderOf x := by
  let f : PVec N →+ PVec N :=
    AddMonoidHom.mk' (fun x : PVec N => rowAct N x M) (fun a b => by simp [rowAct, Matrix.add_vecMul])
  exact addOrderOf_injective f (rowAct_inj N M hM) x

/-- For even `w` and an even family `Φ` (`Φ (-v) = Φ v`), `-M` acts on `Φ` as `M` does. -/
theorem actN_neg_mat (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (M : Mat2) (Φ : FunN N)
    (hΦ : ∀ v, Φ (-v) = Φ v) : actN N w (-M) Φ = actN N w M Φ := by
  ext1 y
  rw [actN_apply, actN_apply, polyActW_neg w hw]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec]; rw [rowAct_neg_mat] at hx; exact hx
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [rowAct_neg_vec, rowAct_neg_mat, hx, neg_neg]
  · intro x _; simp
  · intro x _; simp
  · intro x _; rw [hΦ]

/-- `algActN` is additive: `algActN N w (ξ + η) = algActN N w ξ + algActN N w η`. -/
theorem algActN_add (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) :
    algActN N w (ξ + η) = algActN N w ξ + algActN N w η := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [algActN_eq_sum N w (ξ + η) _ hs, algActN_eq_sum N w ξ (ξ.coeff.support ∪ η.coeff.support)
    Finset.subset_union_left, algActN_eq_sum N w η (ξ.coeff.support ∪ η.coeff.support)
    Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]; push_cast; rw [add_smul]

/-- The zero element acts as `0`: `algActN N w 0 = 0`. -/
theorem algActN_zero (N : ℕ) [NeZero N] (w : ℕ) : algActN N w 0 = 0 := by
  have := algActN_add N w 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

/-- `algActN N w (ξ - η) = algActN N w ξ - algActN N w η`. -/
theorem algActN_sub (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) :
    algActN N w (ξ - η) = algActN N w ξ - algActN N w η := by
  have := algActN_add N w (ξ - η) η
  rw [sub_add_cancel] at this
  rw [this]; abel

/-- `algActN N w (c • ξ) = c • algActN N w ξ` for `c ∈ ℚ`. -/
theorem algActN_smul (N : ℕ) [NeZero N] (w : ℕ) (c : ℚ) (ξ : HeckeAlg) :
    algActN N w (c • ξ) = (c : ℂ) • algActN N w ξ := by
  classical
  rw [algActN_eq_sum N w (c • ξ) ξ.coeff.support (by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul)]
  unfold algActN
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul]; push_cast; rfl

/-- The basis element `[M]` acts as `actN N w M`. -/
theorem algActN_hk (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : algActN N w (hk M) = actN N w M := by
  classical
  have hs : (hk M).coeff.support ⊆ {M} := by
    simp only [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset
  rw [algActN_eq_sum N w _ _ hs, Finset.sum_singleton]
  simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]

/-- On `VN`, `[1]` acts as the identity. -/
theorem algActN_one (N : ℕ) [NeZero N] (w : ℕ) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w 1 Φ = Φ := by
  have h1 : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
  rw [h1, algActN_hk]
  ext1 y
  rw [actN_apply]
  simp [rowAct_one, Finset.filter_eq', polyActW_one w _ (hΦ y).1]

/-- On `VN`, `algActN` is a right action: `algActN N w (ξ * η) Φ = algActN N w η (algActN N w ξ Φ)`
for `Φ ∈ VN N w`. -/
theorem algActN_mul (N : ℕ) [NeZero N] (w : ℕ) (ξ η : HeckeAlg) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    algActN N w (ξ * η) Φ = algActN N w η (algActN N w ξ Φ) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    induction η using MonoidAlgebra.induction_on with
    | of N' =>
      have : hk M * hk N' = hk (M * N') := (map_mul (MonoidAlgebra.of ℚ Mat2) M N').symm
      rw [this, algActN_hk, algActN_hk, algActN_hk, actN_mul]
    | add x y hx hy =>
      rw [mul_add, algActN_add, algActN_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    | smul r x hx =>
      rw [mul_smul_comm, algActN_smul, algActN_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]
  | add x y hx hy =>
    rw [add_mul, algActN_add, algActN_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, algActN_smul, algActN_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hx]

/-- For even `w`, a matrix whose determinant is a unit mod `N` maps `VN N w` into itself. -/
theorem actN_mem_VN (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (M : Mat2)
    (hM : IsUnit ((M.det : ℤ) : ZMod N)) (Φ : FunN N) (hΦ : Φ ∈ VN N w) : actN N w M Φ ∈ VN N w := by
  refine fun v => ⟨?_, fun h => ?_, ?_⟩
  · rw [actN_apply]
    exact Submodule.sum_mem _ fun x _ => polyActW_mem w M _
  · rw [actN_apply]
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx' : addOrderOf x ≠ N := by
      rw [← rowAct_addOrderOf N M hM x, hx]; exact h
    rw [(hΦ x).2.1 hx']; simp
  · rw [actN_apply, actN_apply]
    refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [rowAct_neg_vec, hx]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [rowAct_neg_vec, hx]
    · intro x _; simp
    · intro x _; simp
    · intro x _; rw [(hΦ x).2.2]

/-- For even `w`, the action of `ξ` on `VN` only depends on `ξ` modulo `±1`: if `PMEq ξ η`, then
`algActN N w ξ Φ = algActN N w η Φ` for `Φ ∈ VN N w`. -/
theorem algActN_pmEq (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) {ξ η : HeckeAlg} (h : PMEq ξ η)
    (Φ : FunN N) (hΦ : Φ ∈ VN N w) : algActN N w ξ Φ = algActN N w η Φ := by
  have key : ∀ x ∈ pmSpan, algActN N w x Φ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨M, rfl⟩ := hx
      rw [algActN_sub, algActN_hk, algActN_hk, LinearMap.sub_apply,
        actN_neg_mat N w hw M Φ (fun v => (hΦ v).2.2), sub_self]
    | zero => rw [algActN_zero]; rfl
    | add x y _ _ hx hy => rw [algActN_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul r x _ hx => rw [algActN_smul, LinearMap.smul_apply, hx, smul_zero]
  have := key _ h
  rwa [algActN_sub, LinearMap.sub_apply, sub_eq_zero] at this

/-- `VMod N w` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_VMod (N : ℕ) [NeZero N] (w : ℕ) : FiniteDimensional ℂ (VMod N w) := by
  haveI : FiniteDimensional ℂ (VN N w) := by
    let f : VN N w →ₗ[ℂ] (PVec N → degreeLT ℂ (w + 1)) :=
      { toFun := fun Φ v => ⟨Φ.1 v, (Φ.2 v).1⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    haveI : FiniteDimensional ℂ (degreeLT ℂ (w + 1)) :=
      LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℂ (w + 1)).symm
    refine Module.Finite.of_injective f fun Φ Ψ h => Subtype.ext (funext fun v => ?_)
    exact congrArg Subtype.val (congrFun h v)
  haveI : FiniteDimensional ℂ (WN N w) :=
    Module.Finite.of_injective (Submodule.inclusion (show WN N w ≤ VN N w from fun Φ h => h.1.1)) 
      (Submodule.inclusion_injective _)
  unfold VMod
  infer_instance

end RamanujanPeterssonGeneral
