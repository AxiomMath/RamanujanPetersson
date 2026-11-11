module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Defs
public import RamanujanPetersson.Modular.ES.ES.PosDet
public import RamanujanPetersson.Modular.ES.ES.PeriodAlg

/-!
# Algebraic properties of the action `algActF` on function families

For `ξ ∈ HeckeAlg = ℚ[M₂(ℤ)]`, `Ψ|ξ = algActF L w ξ Ψ` is the action on families
`Ψ : PVec L → ℂ → ℂ` given by the linear extension `linA` of the weight-`(-w)` action `actF L w M`
of a matrix `M`. It is `ℚ`-linear in `ξ`; for even `w`, the matrices `M` and `-M` act in the same
way on even families; `Ψ|(ξ η) = (Ψ|ξ)|η` at every `z` where `jj N z = cz + d` does not vanish for
the matrices `N` in the support of `η`; and the elements `(1 - T) η` act as `0` on `T`-invariant
families vanishing at `z = 0`.

## Main definitions

* `linA a ξ`: the linear extension `∑_M ξ(M) a(M)` of `a : Mat2 → ℂ` to `HeckeAlg`.

## Main results

* `algActF_pmEq`: for even `w` and even `Ψ`, `algActF L w ξ Ψ = algActF L w η Ψ` if `ξ ≡ η` modulo
  `±1`.
* `algActF_mul`: `algActF L w (ξ * η) Ψ = algActF L w η (algActF L w ξ Ψ)` at every `z` with
  `jj N z ≠ 0` for all `N` in the support of `η`.
* `algActF_one_sub_T_mul`: `algActF L w ((1 - hk matT) * η) Ψ = 0` if `actF L w matT Ψ = Ψ` and
  `Ψ x 0 = 0` for all `x`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral.An4

open RamanujanPeterssonGeneral RamanujanPetersson Polynomial Finset

/-! ### The linear extension of a function on matrices -/

/-- The linear extension of `a : Mat2 → ℂ` to `HeckeAlg`: `linA a ξ = ∑_M ξ(M) a(M)`, the sum over
the support of `ξ`. -/
def linA (a : Mat2 → ℂ) (ξ : HeckeAlg) : ℂ := ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * a M

/-- `linA a ξ = ∑_{M ∈ s} ξ(M) a(M)` for every finite set `s` containing the support of `ξ`. -/
theorem linA_eq_sum_of_subset (a : Mat2 → ℂ) (ξ : HeckeAlg) (s : Finset Mat2)
    (hs : ξ.coeff.support ⊆ s) : linA a ξ = ∑ M ∈ s, (ξ.coeff M : ℂ) * a M := by
  unfold linA
  refine Finset.sum_subset hs fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]
  simp

/-- `linA a (ξ + η) = linA a ξ + linA a η`. -/
theorem linA_add (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ + η) = linA a ξ + linA a η := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [linA_eq_sum_of_subset _ _ _ hs,
    linA_eq_sum_of_subset a ξ (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_left,
    linA_eq_sum_of_subset a η (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add]
  simp [add_mul]

/-- `linA a (c • ξ) = c * linA a ξ` for `c : ℚ`. -/
theorem linA_smul (a : Mat2 → ℂ) (c : ℚ) (ξ : HeckeAlg) :
    linA a (c • ξ) = (c : ℂ) * linA a ξ := by
  have hs : (c • ξ).coeff.support ⊆ ξ.coeff.support := by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [linA_eq_sum_of_subset _ _ _ hs, linA, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul]
  simp [mul_assoc]

/-- `linA a 0 = 0`. -/
theorem linA_zero (a : Mat2 → ℂ) : linA a 0 = 0 := by simp [linA]

/-- `linA a (-ξ) = -linA a ξ`. -/
theorem linA_neg (a : Mat2 → ℂ) (ξ : HeckeAlg) : linA a (-ξ) = - linA a ξ := by
  have := linA_smul a (-1) ξ
  simpa using this

/-- `linA a (ξ - η) = linA a ξ - linA a η`. -/
theorem linA_sub (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ - η) = linA a ξ - linA a η := by
  rw [sub_eq_add_neg, linA_add, linA_neg, sub_eq_add_neg]

/-- `linA a` commutes with finite sums: `linA a (∑ i ∈ s, g i) = ∑ i ∈ s, linA a (g i)`. -/
theorem linA_sum {ι : Type*} (a : Mat2 → ℂ) (s : Finset ι) (g : ι → HeckeAlg) :
    linA a (∑ i ∈ s, g i) = ∑ i ∈ s, linA a (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [linA_zero]
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, linA_add, ih]

/-- `linA a (MonoidAlgebra.single M c) = c * a M`. -/
theorem linA_single (a : Mat2 → ℂ) (M : Mat2) (c : ℚ) :
    linA a (MonoidAlgebra.single M c) = (c : ℂ) * a M := by
  unfold linA
  rw [MonoidAlgebra.coeff_single]
  by_cases hc : c = 0
  · simp [hc]
  · rw [Finsupp.support_single_ne_zero _ hc]; simp

/-- `linA a (hk M) = a M`. -/
theorem linA_hk (a : Mat2 → ℂ) (M : Mat2) : linA a (hk M) = a M := by
  have := linA_single a M 1
  simpa [hk, MonoidAlgebra.of_apply] using this

/-- `linA a 1 = a 1`. -/
theorem linA_one (a : Mat2 → ℂ) : linA a 1 = a 1 := by
  have : (1 : HeckeAlg) = hk 1 := rfl
  rw [this, linA_hk]

/-- If `a (-M) = a M` for every `M`, then `linA a ξ = linA a η` whenever `ξ ≡ η` modulo `±1`
(`PMEq ξ η`). -/
theorem linA_pmEq (a : Mat2 → ℂ) (ha : ∀ M, a (-M) = a M) {ξ η : HeckeAlg} (h : PMEq ξ η) :
    linA a ξ = linA a η := by
  have key : ∀ x ∈ pmSpan, linA a x = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨M, rfl⟩
      rw [linA_sub, linA_hk, linA_hk, ha, sub_self]
    · exact linA_zero a
    · intro x y _ _ hx hy
      rw [linA_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [linA_smul, hx, mul_zero]
  have := key _ h
  rw [linA_sub] at this
  exact sub_eq_zero.mp this

/-- `linA a (ξ * η) = ∑_M ∑_N ξ(M) η(N) a(M * N)`, the sums over the supports of `ξ` and `η`. -/
theorem linA_mul (a : Mat2 → ℂ) (ξ η : HeckeAlg) :
    linA a (ξ * η) = ∑ M ∈ ξ.coeff.support, ∑ N ∈ η.coeff.support,
      (ξ.coeff M : ℂ) * (η.coeff N : ℂ) * a (M * N) := by
  have hx : ξ * η = ∑ M ∈ ξ.coeff.support, ∑ N ∈ η.coeff.support,
      MonoidAlgebra.single (M * N) (ξ.coeff M * η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single ξ, ← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
    exact Finset.sum_comm
  rw [hx, linA_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [linA_sum]
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [linA_single]
  push_cast
  ring

/-- `linA a (hk M * η) = ∑_N η(N) a(M * N)`, the sum over the support of `η`. -/
theorem linA_hk_mul (a : Mat2 → ℂ) (M : Mat2) (η : HeckeAlg) :
    linA a (hk M * η) = ∑ N ∈ η.coeff.support, (η.coeff N : ℂ) * a (M * N) := by
  have hx : hk M * η = ∑ N ∈ η.coeff.support, MonoidAlgebra.single (M * N) (η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.mul_sum, hk, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]
  rw [hx, linA_sum]
  simp only [linA_single]

/-! ### Reduction mod `L` and the row action -/

/-- Reduction mod `L` is multiplicative: `matN L (M * N) = matN L M * matN L N`. -/
theorem matN_mul (L : ℕ) (M N : Mat2) : matN L (M * N) = matN L M * matN L N := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_mul M N

/-- `matN L 1 = 1`. -/
theorem matN_one (L : ℕ) : matN L 1 = 1 := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_one

/-- `matN L (-M) = -matN L M`. -/
theorem matN_neg (L : ℕ) (M : Mat2) : matN L (-M) = - matN L M := by
  unfold matN
  exact (Int.castRingHom (ZMod L)).mapMatrix.map_neg M

/-- `rowAct L x (M * N) = rowAct L (rowAct L x M) N`: `x ↦ x · M` (mod `L`) is a right action. -/
theorem rowAct_mul (L : ℕ) (x : PVec L) (M N : Mat2) :
    rowAct L x (M * N) = rowAct L (rowAct L x M) N := by
  unfold rowAct
  rw [matN_mul, Matrix.vecMul_vecMul]

/-- `rowAct L x 1 = x`. -/
theorem rowAct_one (L : ℕ) (x : PVec L) : rowAct L x 1 = x := by
  unfold rowAct
  rw [matN_one, Matrix.vecMul_one]

/-- `rowAct L x (-M) = -rowAct L x M`. -/
theorem rowAct_neg (L : ℕ) (x : PVec L) (M : Mat2) : rowAct L x (-M) = - rowAct L x M := by
  unfold rowAct
  rw [matN_neg, Matrix.vecMul_neg]

/-- `rowAct L (-x) M = -rowAct L x M`. -/
theorem rowAct_neg_left (L : ℕ) (x : PVec L) (M : Mat2) : rowAct L (-x) M = - rowAct L x M := by
  unfold rowAct
  rw [Matrix.neg_vecMul]

/-! ### The actions `actF` and `algActF` -/

/-- `actF L w M Ψ y z` is the sum of `jj M z ^ w * Ψ x (mob M z)` over the `x` with
`rowAct L x M = y`, where `jj M z = cz + d` and `mob M z = (az + b)/(cz + d)` for
`M = [[a, b], [c, d]]`. -/
theorem actF_def (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    actF L w M Ψ y z = ∑ x with rowAct L x M = y, jj M z ^ w * Ψ x (mob M z) := rfl

/-- `algActF L w ξ Ψ y z = linA (fun M => actF L w M Ψ y z) ξ`. -/
theorem algActF_def (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) : algActF L w ξ Ψ y z = linA (fun M => actF L w M Ψ y z) ξ := rfl

/-- `algActF L w (hk M) Ψ y z = actF L w M Ψ y z`. -/
theorem algActF_hk (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) : algActF L w (hk M) Ψ y z = actF L w M Ψ y z := by
  rw [algActF_def, linA_hk]

/-- `jj 1 z = 1`. -/
theorem jj_one (z : ℂ) : jj 1 z = 1 := by simp [jj]

/-- `mob 1 z = z`. -/
theorem mob_one (z : ℂ) : mob 1 z = z := by simp [mob, jj_one]

/-- The identity matrix acts trivially: `actF L w 1 Ψ y z = Ψ y z`. -/
theorem actF_one (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    actF L w 1 Ψ y z = Ψ y z := by
  rw [actF_def]
  simp [rowAct_one, jj_one, mob_one, Finset.filter_eq']

/-- `algActF L w 1 Ψ y z = Ψ y z`. -/
theorem algActF_one (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w 1 Ψ y z = Ψ y z := by
  rw [algActF_def, linA_one]; exact actF_one L w Ψ y z

/-- `algActF L w (ξ - η) Ψ y z = algActF L w ξ Ψ y z - algActF L w η Ψ y z`. -/
theorem algActF_sub (L : ℕ) [NeZero L] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    algActF L w (ξ - η) Ψ y z = algActF L w ξ Ψ y z - algActF L w η Ψ y z := by
  simp only [algActF_def, linA_sub]

/-- `algActF L w (ξ + η) Ψ y z = algActF L w ξ Ψ y z + algActF L w η Ψ y z`. -/
theorem algActF_add (L : ℕ) [NeZero L] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    algActF L w (ξ + η) Ψ y z = algActF L w ξ Ψ y z + algActF L w η Ψ y z := by
  simp only [algActF_def, linA_add]

/-- `algActF L w (c • ξ) Ψ y z = c * algActF L w ξ Ψ y z` for `c : ℚ`. -/
theorem algActF_smul (L : ℕ) [NeZero L] (w : ℕ) (c : ℚ) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    algActF L w (c • ξ) Ψ y z = (c : ℂ) * algActF L w ξ Ψ y z := by
  simp only [algActF_def, linA_smul]

/-- `jj (-M) z = -jj M z`. -/
theorem jj_neg (M : Mat2) (z : ℂ) : jj (-M) z = - jj M z := by
  simp only [jj, Matrix.neg_apply, Int.cast_neg]; ring

/-- `mob (-M) z = mob M z`. -/
theorem mob_neg (M : Mat2) (z : ℂ) : mob (-M) z = mob M z := by
  simp only [mob, jj_neg, Matrix.neg_apply, Int.cast_neg]
  have h1 : (-(M 0 0 : ℂ)) * z + -(M 0 1 : ℂ) = -((M 0 0 : ℂ) * z + M 0 1) := by ring
  rw [h1, neg_div_neg_eq]

/-- For even `w` and a family `Ψ` with `Ψ (-x) = Ψ x`, the matrices `-M` and `M` act in the same
way: `actF L w (-M) Ψ y z = actF L w M Ψ y z`. -/
theorem actF_neg (L : ℕ) [NeZero L] (w : ℕ) (hw : Even w) (M : Mat2) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    actF L w (-M) Ψ y z = actF L w M Ψ y z := by
  rw [actF_def, actF_def, mob_neg, jj_neg, hw.neg_pow]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [← neg_eq_iff_eq_neg.mpr hx.symm]
    simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg, rowAct_neg_left] at hx ⊢
    rw [hx]; simp
  · intro x _
    rw [hΨ]

/-- For even `w` and a family `Ψ` with `Ψ (-x) = Ψ x`, `algActF L w ξ Ψ y z = algActF L w η Ψ y z`
whenever `ξ ≡ η` modulo `±1` (`PMEq ξ η`). -/
theorem algActF_pmEq (L : ℕ) [NeZero L] (w : ℕ) (hw : Even w) {ξ η : HeckeAlg} (h : PMEq ξ η)
    (Ψ : PVec L → ℂ → ℂ) (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ y z = algActF L w η Ψ y z := by
  rw [algActF_def, algActF_def]
  exact linA_pmEq _ (fun M => actF_neg L w hw M Ψ hΨ y z) h

/-- If `Ψ (-x) = Ψ x` for all `x`, then `actF L w M Ψ (-y) z = actF L w M Ψ y z`. -/
theorem actF_even (L : ℕ) [NeZero L] (w : ℕ) (M : Mat2) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    actF L w M Ψ (-y) z = actF L w M Ψ y z := by
  rw [actF_def, actF_def]
  refine Finset.sum_nbij' (fun x => -x) (fun x => -x) ?_ ?_ (by simp) (by simp) ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]; simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, rowAct_neg_left] at hx ⊢
    rw [hx]
  · intro x _
    rw [hΨ]

/-- If `Ψ (-x) = Ψ x` for all `x`, then `algActF L w ξ Ψ (-y) z = algActF L w ξ Ψ y z`. -/
theorem algActF_even (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (hΨ : ∀ x z, Ψ (-x) z = Ψ x z) (y : PVec L) (z : ℂ) :
    algActF L w ξ Ψ (-y) z = algActF L w ξ Ψ y z := by
  simp only [algActF_def, actF_even L w _ Ψ hΨ y z]

/-! ### Multiplicativity -/

/-- `mob (M * N) z = mob M (mob N z)` if `jj N z ≠ 0`. -/
theorem mob_mul (M N : Mat2) (z : ℂ) (hN : jj N z ≠ 0) : mob (M * N) z = mob M (mob N z) := by
  set v := mob N z with hv
  have hj : jj (M * N) z = jj M v * jj N z := jj_mul M N z hN
  by_cases hM : jj M v = 0
  · have h0 : jj (M * N) z = 0 := by rw [hj, hM, zero_mul]
    simp [mob, h0, hM]
  · have : ((M * N) 0 0 : ℂ) * z + ((M * N) 0 1 : ℂ) = ((M 0 0 : ℂ) * v + M 0 1) * jj N z := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hv, mob]
      unfold jj at hN ⊢
      field_simp
      ring
    unfold mob
    rw [this, hj]
    exact mul_div_mul_right _ _ hN

/-- `actF L w (M * N) Ψ y z = actF L w N (actF L w M Ψ) y z` if `jj N z ≠ 0`. -/
theorem actF_mul (L : ℕ) [NeZero L] (w : ℕ) (M N : Mat2) (Ψ : PVec L → ℂ → ℂ) (y : PVec L)
    (z : ℂ) (hN : jj N z ≠ 0) :
    actF L w (M * N) Ψ y z = actF L w N (actF L w M Ψ) y z := by
  classical
  have hrhs : actF L w N (actF L w M Ψ) y z =
      ∑ u ∈ Finset.univ.filter (fun u => rowAct L u N = y),
        ∑ x ∈ Finset.univ.filter (fun x => rowAct L x M = u),
          jj N z ^ w * (jj M (mob N z) ^ w * Ψ x (mob M (mob N z))) := by
    rw [actF_def]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [actF_def, Finset.mul_sum]
  rw [hrhs, actF_def,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun x => rowAct L x (M * N) = y)
      (t := Finset.univ.filter fun u => rowAct L u N = y) (g := fun x => rowAct L x M)
      (by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rwa [rowAct_mul] at hx)]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine Finset.sum_congr ?_ fun x _ => ?_
  · ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by rw [rowAct_mul, h, hu], h⟩
  · have hj : jj (M * N) z = jj M (mob N z) * jj N z := jj_mul M N z hN
    rw [hj, mob_mul M N z hN, mul_pow]
    ring

/-- `actF L w N (algActF L w ξ Ψ) y z = ∑_M ξ(M) actF L w N (actF L w M Ψ) y z`, the sum over the
support of `ξ`. -/
theorem actF_algActF (L : ℕ) [NeZero L] (w : ℕ) (N : Mat2) (ξ : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) :
    actF L w N (algActF L w ξ Ψ) y z =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * actF L w N (actF L w M Ψ) y z := by
  rw [actF_def]
  simp only [algActF_def, linA, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [actF_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-- `algActF L w (ξ * η) Ψ y z = algActF L w η (algActF L w ξ Ψ) y z` if `jj N z ≠ 0` for every `N`
in the support of `η`. -/
theorem algActF_mul (L : ℕ) [NeZero L] (w : ℕ) (ξ η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) (h : ∀ N ∈ η.coeff.support, jj N z ≠ 0) :
    algActF L w (ξ * η) Ψ y z = algActF L w η (algActF L w ξ Ψ) y z := by
  rw [algActF_def, linA_mul]
  simp only [algActF_def, linA, actF_algActF, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun M _ => ?_
  rw [actF_mul L w M N Ψ y z (h N hN)]
  ring

/-- If `Ψ x (mob M z) = Ψ' x (mob M z)` for all `x` and all `M` in the support of `ξ`, then
`algActF L w ξ Ψ y z = algActF L w ξ Ψ' y z`. -/
theorem algActF_congr (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (Ψ Ψ' : PVec L → ℂ → ℂ)
    (y : PVec L) (z : ℂ) (h : ∀ M ∈ ξ.coeff.support, ∀ x, Ψ x (mob M z) = Ψ' x (mob M z)) :
    algActF L w ξ Ψ y z = algActF L w ξ Ψ' y z := by
  simp only [algActF_def, linA]
  refine Finset.sum_congr rfl fun M hM => ?_
  simp only [actF_def]
  rw [Finset.sum_congr rfl fun x _ => by rw [h M hM x]]

/-- `algActF L w ξ (fun x t => c * Ψ x t) y z = c * algActF L w ξ Ψ y z` for `c : ℂ`. -/
theorem algActF_const_smul (L : ℕ) [NeZero L] (w : ℕ) (ξ : HeckeAlg) (c : ℂ)
    (Ψ : PVec L → ℂ → ℂ) (y : PVec L) (z : ℂ) :
    algActF L w ξ (fun x t => c * Ψ x t) y z = c * algActF L w ξ Ψ y z := by
  simp only [algActF_def, linA, Finset.mul_sum, actF_def]
  refine Finset.sum_congr rfl fun M _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ### `T`-invariant families -/

/-- `jj (matT * N) z = jj N z`: `T * N` has the same bottom row as `N`. -/
theorem jj_T_mul (N : Mat2) (z : ℂ) : jj (matT * N) z = jj N z := by
  simp [jj, matT, Matrix.mul_apply, Fin.sum_univ_two]

/-- If `actF L w matT Ψ = Ψ` and `Ψ x 0 = 0` for all `x`, then
`actF L w (matT * N) Ψ y z = actF L w N Ψ y z`. -/
theorem actF_T_mul (L : ℕ) [NeZero L] (w : ℕ) (Ψ : PVec L → ℂ → ℂ)
    (hT : ∀ y z, actF L w matT Ψ y z = Ψ y z) (h0 : ∀ x, Ψ x 0 = 0) (N : Mat2) (y : PVec L)
    (z : ℂ) : actF L w (matT * N) Ψ y z = actF L w N Ψ y z := by
  by_cases hN : jj N z = 0
  · have h1 : jj (matT * N) z = 0 := by rw [jj_T_mul, hN]
    simp only [actF_def, mob, h1, hN, div_zero, h0, mul_zero, Finset.sum_const_zero]
  · rw [actF_mul L w matT N Ψ y z hN]
    have : actF L w matT Ψ = Ψ := funext fun y => funext fun z => hT y z
    rw [this]

/-- If `actF L w matT Ψ = Ψ` and `Ψ x 0 = 0` for all `x`, then `(1 - hk matT) * η` acts as `0`:
`algActF L w ((1 - hk matT) * η) Ψ y z = 0`. -/
theorem algActF_one_sub_T_mul (L : ℕ) [NeZero L] (w : ℕ) (η : HeckeAlg) (Ψ : PVec L → ℂ → ℂ)
    (hT : ∀ y z, actF L w matT Ψ y z = Ψ y z) (h0 : ∀ x, Ψ x 0 = 0) (y : PVec L) (z : ℂ) :
    algActF L w ((1 - hk matT) * η) Ψ y z = 0 := by
  rw [sub_mul, one_mul, algActF_sub, algActF_def, algActF_def, linA_hk_mul, sub_eq_zero]
  unfold linA
  refine Finset.sum_congr rfl fun N _ => ?_
  rw [actF_T_mul L w Ψ hT h0 N y z]

end RamanujanPeterssonGeneral.An4
