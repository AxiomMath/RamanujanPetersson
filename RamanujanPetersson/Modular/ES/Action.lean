module

public import RamanujanPetersson.Modular.ES.Basic
public import RamanujanPetersson.Modular.ES.ActionHom

/-!
# Basic properties of the action of `ℚ[M₂(ℤ)]` on `V10`

`polyAct` preserves `V10`, is a right action on `V10`, and `-M` acts as `M` (degree 10 is even), so
`PMEq`-equal elements act equally on `V10`.

## Main results

* `polyAct_mem_V10`: `polyAct M P ∈ V10`.
* `algAct_mul`: `algAct` is a right action of `ℚ[M₂(ℤ)]` on `V10`.
* `algAct_one`: `algAct 1` is the identity on `V10`.
* `polyAct_neg`: `polyAct (-M) = polyAct M`.
* `algAct_eq_of_pmEq`: elements equal modulo `±1` act equally on `V10`.
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- `algAct ξ = ∑_{M ∈ s} ξ(M) • polyAct M` for every finite set `s` containing the support of
`ξ`. -/
theorem algAct_eq_sum (ξ : HeckeAlg) (s : Finset Mat2) (h : ξ.coeff.support ⊆ s) :
    algAct ξ = ∑ M ∈ s, (ξ.coeff M : ℂ) • polyAct M := by
  unfold algAct
  refine Finset.sum_subset h fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]; simp

/-- `algAct (r • ξ) = r • algAct ξ` for `r ∈ ℚ`. -/
theorem algAct_smul (r : ℚ) (ξ : HeckeAlg) : algAct (r • ξ) = (r : ℂ) • algAct ξ := by
  classical
  rw [algAct_eq_sum (r • ξ) ξ.coeff.support (by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul)]
  unfold algAct
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, smul_smul]; push_cast; rfl

/-- `algAct (ξ + η) = algAct ξ + algAct η`. -/
theorem algAct_add (ξ η : HeckeAlg) : algAct (ξ + η) = algAct ξ + algAct η := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [algAct_eq_sum (ξ + η) _ hs, algAct_eq_sum ξ (ξ.coeff.support ∪ η.coeff.support)
    Finset.subset_union_left, algAct_eq_sum η (ξ.coeff.support ∪ η.coeff.support)
    Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]; push_cast; rw [add_smul]

/-- `algAct 0 = 0`. -/
theorem algAct_zero : algAct 0 = 0 := by
  have := algAct_add 0 0
  rw [add_zero] at this
  exact left_eq_add.mp this

/-- `algAct (ξ - η) = algAct ξ - algAct η`. -/
theorem algAct_sub (ξ η : HeckeAlg) : algAct (ξ - η) = algAct ξ - algAct η := by
  have := algAct_add (ξ - η) η
  rw [sub_add_cancel] at this
  rw [this]; abel

/-- The basis element `[M]` acts as `polyAct M`. -/
theorem algAct_hk (M : Mat2) : algAct (hk M) = polyAct M := by
  classical
  have hs : (hk M).coeff.support ⊆ {M} := by
    simp only [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]
    exact Finsupp.support_single_subset
  rw [algAct_eq_sum _ _ hs, Finset.sum_singleton]
  simp [hk, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single]

/-- `polyAct M P` has degree at most `10`: `polyAct M P ∈ V10` for every polynomial `P`. -/
theorem polyAct_mem_V10 (M : Mat2) (P : ℂ[X]) : polyAct M P ∈ V10 := by
  have hdeg : ∀ a b : ℂ, (C a * X + C b).natDegree ≤ 1 := fun a b => natDegree_linear_le
  unfold V10
  rw [polyAct_eq_hom, hom_apply]
  refine Submodule.sum_mem _ fun i hi => ?_
  simp only [Finset.mem_range] at hi
  rw [mem_degreeLT]
  refine lt_of_le_of_lt (degree_le_of_natDegree_le (n := 10) ?_) (by norm_num)
  refine (natDegree_mul_le).trans ?_
  have h1 := natDegree_pow_le (p := C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) (n := i)
  have h2 := natDegree_pow_le (p := C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) (n := 10 - i)
  have h3 := hdeg (M 0 0 : ℂ) (M 0 1 : ℂ)
  have h4 := hdeg (M 1 0 : ℂ) (M 1 1 : ℂ)
  have h5 := natDegree_mul_le (p := (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i)
    (q := (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i))
  have h6 : (C (P.coeff i)).natDegree = 0 := natDegree_C _
  have : i * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)).natDegree ≤ i := by nlinarith
  have : (10 - i) * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)).natDegree ≤ 10 - i := by nlinarith
  omega

/-- `algAct ξ P ∈ V10` for every polynomial `P`. -/
theorem algAct_mem_V10 (ξ : HeckeAlg) (P : ℂ[X]) : algAct ξ P ∈ V10 := by
  unfold algAct
  rw [LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun M _ => by
    rw [LinearMap.smul_apply]
    exact V10.smul_mem _ (polyAct_mem_V10 M P)

/-- `polyAct` is a right action on `V10`: `polyAct (M * N) P = polyAct N (polyAct M P)` for
`P ∈ V10`. -/
theorem polyAct_mul (M N : Mat2) (P : ℂ[X]) (_hP : P ∈ V10) :
    polyAct (M * N) P = polyAct N (polyAct M P) := by
  rw [polyAct_eq_hom N, hom_polyAct, polyAct_eq_hom (M * N)]
  congr 1
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring_nf

/-- `algAct` is a right action of `ℚ[M₂(ℤ)]` on `V10`: `algAct (ξ * η) P = algAct η (algAct ξ P)`
for `P ∈ V10`. -/
theorem algAct_mul (ξ η : HeckeAlg) (P : ℂ[X]) (hP : P ∈ V10) :
    algAct (ξ * η) P = algAct η (algAct ξ P) := by
  induction ξ using MonoidAlgebra.induction_on with
  | of M =>
    induction η using MonoidAlgebra.induction_on with
    | of N =>
      have : hk M * hk N = hk (M * N) := (map_mul (MonoidAlgebra.of ℚ Mat2) M N).symm
      rw [this, algAct_hk, algAct_hk, algAct_hk, polyAct_mul M N P hP]
    | add x y hx hy =>
      rw [mul_add, algAct_add, algAct_add, LinearMap.add_apply, LinearMap.add_apply, hx, hy]
    | smul r x hx =>
      rw [mul_smul_comm, algAct_smul, algAct_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]
  | add x y hx hy =>
    rw [add_mul, algAct_add, algAct_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, algAct_smul, algAct_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      map_smul, hx]

/-- `algAct 1 P = P` for `P ∈ V10`. -/
theorem algAct_one (P : ℂ[X]) (hP : P ∈ V10) : algAct 1 P = P := by
  have h1 : (1 : HeckeAlg) = hk 1 := (map_one (MonoidAlgebra.of ℚ Mat2)).symm
  rw [h1, algAct_hk]
  by_cases hP0 : P = 0
  · subst hP0; simp [polyAct]
  have hd : P.natDegree < 11 := by
    unfold V10 at hP
    rw [mem_degreeLT] at hP
    exact (natDegree_lt_iff_degree_lt hP0).mpr hP
  conv_rhs => rw [as_sum_range' P 11 hd]
  simp [polyAct, ← C_mul_X_pow_eq_monomial]

/-- `polyAct (-M) = polyAct M`, since the degree `10` is even. -/
theorem polyAct_neg (M : Mat2) : polyAct (-M) = polyAct M := by
  refine LinearMap.ext fun P => ?_
  simp only [polyAct, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_range] at hi
  have e1 : C (((-M) 0 0 : ℤ) : ℂ) * X + C (((-M) 0 1 : ℤ) : ℂ) =
      -(C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) := by simp; ring
  have e2 : C (((-M) 1 0 : ℤ) : ℂ) * X + C (((-M) 1 1 : ℤ) : ℂ) =
      -(C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) := by simp; ring
  rw [e1, e2, neg_pow, neg_pow _ (10 - i)]
  have : ((-1 : ℂ[X]) ^ i * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i) * C (P.coeff i) *
      ((-1) ^ (10 - i) * (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i)) = _ := rfl
  have h10 : (-1 : ℂ[X]) ^ i * (-1) ^ (10 - i) = 1 := by
    rw [← pow_add, Nat.add_sub_cancel' (by omega)]; norm_num
  calc _ = C (P.coeff i) * (C (M 0 0 : ℂ) * X + C (M 0 1 : ℂ)) ^ i *
        (C (M 1 0 : ℂ) * X + C (M 1 1 : ℂ)) ^ (10 - i) *
        ((-1 : ℂ[X]) ^ i * (-1) ^ (10 - i)) := by ring
    _ = _ := by rw [h10, mul_one]

/-- Elements equal modulo `±1` act equally on `V10`: if `PMEq ξ η` and `P ∈ V10`, then
`algAct ξ P = algAct η P`. -/
theorem algAct_eq_of_pmEq {ξ η : HeckeAlg} (h : PMEq ξ η) (P : ℂ[X]) (_hP : P ∈ V10) :
    algAct ξ P = algAct η P := by
  have key : ∀ x ∈ pmSpan, algAct x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨M, rfl⟩ := hx
      rw [algAct_sub, algAct_hk, algAct_hk, polyAct_neg, sub_self]
    | zero => exact algAct_zero
    | add x y _ _ hx hy => rw [algAct_add, hx, hy, add_zero]
    | smul r x _ hx => rw [algAct_smul, hx, smul_zero]
  have := key _ h
  rw [algAct_sub] at this
  have := congrArg (fun L => L P) this
  simpa [sub_eq_zero] using this

end RamanujanPetersson
