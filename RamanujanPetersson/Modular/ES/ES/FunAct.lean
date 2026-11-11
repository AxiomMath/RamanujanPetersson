module

public import RamanujanPetersson.Modular.ES.ES.ActHelpers

/-!
# The weight `-10` action of `ℚ[M₂(ℤ)]` on functions `ℂ → ℂ`

`(f|M)(z) = (cz + d)¹⁰ f((az + b)/(cz + d))`, with `x / 0 = 0`. It is multiplicative (`faAlg_mul`)
at points where the relevant denominators do not vanish, `-M` acts as `M`, and on polynomials of
`V10` it agrees with `polyAct` where the denominators do not vanish.

## Main definitions

* `jj`: the denominator `cz + d`.
* `fa`: the action `(f|M)(z) = (cz + d)¹⁰ f((az + b)/(cz + d))` of a matrix.
* `faAlg`: its linear extension to `ℚ[M₂(ℤ)]`.
* `mob`: the Möbius image `(az + b)/(cz + d)`.

## Main results

* `fa_mul`: `f|(MN) = (f|M)|N` where `cz + d ≠ 0` for `N`.
* `faAlg_mul`: `f|(ξη) = (f|ξ)|η` where the denominators of `η` do not vanish.
* `faAlg_pmEq`: elements equal modulo `±1` act equally.
* `faAlg_one_sub_T_mul`: `f|((1 - T) η) = 0` for `1`-periodic `f`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Polynomial

/-- The denominator `cz + d`. -/
def jj (M : Mat2) (z : ℂ) : ℂ := (M 1 0 : ℂ) * z + M 1 1

/-- The weight `-10` action of `M = [[a, b], [c, d]]` on `f : ℂ → ℂ`:
`(f|M)(z) = (cz + d)¹⁰ f((az + b)/(cz + d))`. -/
def fa (M : Mat2) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  jj M z ^ 10 * f (((M 0 0 : ℂ) * z + M 0 1) / jj M z)

/-- The linear extension of `fa` to `ξ ∈ ℚ[M₂(ℤ)]`: `(f|ξ)(z) = ∑_M ξ(M) (f|M)(z)`. -/
def faAlg (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * fa M f z

/-- `-M` acts as `M`: `(f|(-M))(z) = (f|M)(z)`. -/
theorem fa_neg (M : Mat2) (f : ℂ → ℂ) (z : ℂ) : fa (-M) f z = fa M f z := by
  simp only [fa, jj, Matrix.neg_apply, Int.cast_neg]
  have h1 : (-(M 0 0 : ℂ)) * z + -(M 0 1 : ℂ) = -((M 0 0 : ℂ) * z + M 0 1) := by ring
  have h2 : (-(M 1 0 : ℂ)) * z + -(M 1 1 : ℂ) = -((M 1 0 : ℂ) * z + M 1 1) := by ring
  rw [h1, h2, neg_div_neg_eq, Even.neg_pow (by decide)]

/-- `(f|ξ)(z) = ∑_{M ∈ s} ξ(M) (f|M)(z)` for every finite set `s` containing the support of `ξ`. -/
theorem faAlg_eq_sum_of_subset (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) (s : Finset Mat2)
    (hs : ξ.coeff.support ⊆ s) :
    faAlg ξ f z = ∑ M ∈ s, (ξ.coeff M : ℂ) * fa M f z := by
  unfold faAlg
  refine Finset.sum_subset hs fun M _ hM => ?_
  rw [Finsupp.notMem_support_iff.mp hM]
  simp

/-- `(f|(ξ + η))(z) = (f|ξ)(z) + (f|η)(z)`. -/
theorem faAlg_add (ξ η : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (ξ + η) f z = faAlg ξ f z + faAlg η f z := by
  classical
  have hs : (ξ + η).coeff.support ⊆ ξ.coeff.support ∪ η.coeff.support := by
    rw [MonoidAlgebra.coeff_add]; exact Finsupp.support_add
  rw [faAlg_eq_sum_of_subset _ _ _ _ hs,
    faAlg_eq_sum_of_subset ξ f z (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_left,
    faAlg_eq_sum_of_subset η f z (ξ.coeff.support ∪ η.coeff.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_add]
  simp [add_mul]

/-- `(f|(c • ξ))(z) = c (f|ξ)(z)` for `c ∈ ℚ`. -/
theorem faAlg_smul (c : ℚ) (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (c • ξ) f z = (c : ℂ) * faAlg ξ f z := by
  have hs : (c • ξ).coeff.support ⊆ ξ.coeff.support := by
    rw [MonoidAlgebra.coeff_smul]; exact Finsupp.support_smul
  rw [faAlg_eq_sum_of_subset _ _ _ _ hs, faAlg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [MonoidAlgebra.coeff_smul]
  simp [mul_assoc]

/-- `(f|0)(z) = 0`. -/
theorem faAlg_zero (f : ℂ → ℂ) (z : ℂ) : faAlg 0 f z = 0 := by
  simp [faAlg]

/-- `(f|(-ξ))(z) = -(f|ξ)(z)`. -/
theorem faAlg_neg (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) : faAlg (-ξ) f z = - faAlg ξ f z := by
  have := faAlg_smul (-1) ξ f z
  simpa using this

/-- `(f|(ξ - η))(z) = (f|ξ)(z) - (f|η)(z)`. -/
theorem faAlg_sub (ξ η : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (ξ - η) f z = faAlg ξ f z - faAlg η f z := by
  rw [sub_eq_add_neg, faAlg_add, faAlg_neg, sub_eq_add_neg]

/-- `(f|∑ᵢ gᵢ)(z) = ∑ᵢ (f|gᵢ)(z)`. -/
theorem faAlg_sum {ι : Type*} (s : Finset ι) (g : ι → HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (∑ i ∈ s, g i) f z = ∑ i ∈ s, faAlg (g i) f z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [faAlg_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, faAlg_add, ih]

/-- `(f|(c [M]))(z) = c (f|M)(z)`. -/
theorem faAlg_single (M : Mat2) (c : ℚ) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (MonoidAlgebra.single M c) f z = (c : ℂ) * fa M f z := by
  unfold faAlg
  rw [MonoidAlgebra.coeff_single]
  by_cases hc : c = 0
  · simp [hc]
  · rw [Finsupp.support_single _ hc]; simp

/-- `(f|[M])(z) = (f|M)(z)`. -/
theorem faAlg_hk (M : Mat2) (f : ℂ → ℂ) (z : ℂ) : faAlg (hk M) f z = fa M f z := by
  have := faAlg_single M 1 f z
  simpa [hk, MonoidAlgebra.of_apply] using this

/-- Elements equal modulo `±1` act equally on functions: `PMEq ξ η` implies
`(f|ξ)(z) = (f|η)(z)`. -/
theorem faAlg_pmEq {ξ η : HeckeAlg} (h : PMEq ξ η) (f : ℂ → ℂ) (z : ℂ) :
    faAlg ξ f z = faAlg η f z := by
  have key : ∀ x ∈ pmSpan, faAlg x f z = 0 := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨M, rfl⟩
      rw [faAlg_sub, faAlg_hk, faAlg_hk, fa_neg, sub_self]
    · exact faAlg_zero f z
    · intro x y _ _ hx hy
      rw [faAlg_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [faAlg_smul, hx, mul_zero]
  have := key _ h
  rw [faAlg_sub] at this
  exact sub_eq_zero.mp this

/-- The cocycle relation `j(MN, z) = j(M, Nz) j(N, z)`, where `j(N, z) = cz + d ≠ 0`. -/
theorem jj_mul (M N : Mat2) (z : ℂ) (hN : jj N z ≠ 0) :
    jj (M * N) z = jj M (((N 0 0 : ℂ) * z + N 0 1) / jj N z) * jj N z := by
  simp only [jj, Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  unfold jj at hN
  field_simp
  ring

/-- `(f|(MN))(z) = ((f|M)|N)(z)` when `j(N, z) ≠ 0`. -/
theorem fa_mul (M N : Mat2) (f : ℂ → ℂ) (z : ℂ) (hN : jj N z ≠ 0) :
    fa (M * N) f z = fa N (fa M f) z := by
  set w := ((N 0 0 : ℂ) * z + N 0 1) / jj N z with hw
  have hj := jj_mul M N z hN
  rw [← hw] at hj
  have e1 : fa N (fa M f) z =
      jj N z ^ 10 * (jj M w ^ 10 * f (((M 0 0 : ℂ) * w + M 0 1) / jj M w)) := rfl
  rw [e1]
  by_cases hM : jj M w = 0
  · have : jj (M * N) z = 0 := by rw [hj, hM, zero_mul]
    simp [fa, this, hM]
  · have hMN : jj (M * N) z ≠ 0 := by rw [hj]; exact mul_ne_zero hM hN
    have : ((M * N) 0 0 : ℂ) * z + ((M * N) 0 1 : ℂ) = ((M 0 0 : ℂ) * w + M 0 1) * jj N z := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul, hw]
      unfold jj at hN ⊢
      field_simp
      ring
    have h3 : (((M * N) 0 0 : ℂ) * z + ((M * N) 0 1 : ℂ)) / jj (M * N) z =
        ((M 0 0 : ℂ) * w + M 0 1) / jj M w := by
      rw [this, hj]
      field_simp
    simp only [fa]
    rw [h3, hj]
    ring

/-- `((f|ξ)|N)(z) = ∑_M ξ(M) ((f|M)|N)(z)`. -/
theorem fa_faAlg (N : Mat2) (ξ : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    fa N (faAlg ξ f) z = ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * fa N (fa M f) z := by
  have e : fa N (faAlg ξ f) z = jj N z ^ 10 * faAlg ξ f (((N 0 0 : ℂ) * z + N 0 1) / jj N z) := rfl
  rw [e, faAlg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  have e2 : fa N (fa M f) z = jj N z ^ 10 * fa M f (((N 0 0 : ℂ) * z + N 0 1) / jj N z) := rfl
  rw [e2]
  ring

/-- `(f|(ξ η))(z) = ((f|ξ)|η)(z)` when `j(N, z) ≠ 0` for every `N` in the support of `η`. -/
theorem faAlg_mul (ξ η : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) (h : ∀ N ∈ η.coeff.support, jj N z ≠ 0) :
    faAlg (ξ * η) f z = faAlg η (faAlg ξ f) z := by
  have hx : ξ * η = ∑ M ∈ ξ.coeff.support, ∑ N ∈ η.coeff.support,
      MonoidAlgebra.single (M * N) (ξ.coeff M * η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single ξ, ← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
    exact Finset.sum_comm
  rw [hx, faAlg_sum]
  simp only [faAlg_sum, faAlg_single]
  rw [show faAlg η (faAlg ξ f) z = ∑ N ∈ η.coeff.support, (η.coeff N : ℂ) * fa N (faAlg ξ f) z
    from rfl]
  simp only [fa_faAlg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun N hN => Finset.sum_congr rfl fun M _ => ?_
  rw [fa_mul M N f z (h N hN)]
  push_cast
  ring

/-- `(f|([M] η))(z) = ∑_N η(N) (f|(MN))(z)`. -/
theorem faAlg_hk_mul (M : Mat2) (η : HeckeAlg) (f : ℂ → ℂ) (z : ℂ) :
    faAlg (hk M * η) f z = ∑ N ∈ η.coeff.support, (η.coeff N : ℂ) * fa (M * N) f z := by
  have hx : hk M * η = ∑ N ∈ η.coeff.support, MonoidAlgebra.single (M * N) (η.coeff N) := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single η]
    simp only [Finsupp.sum, Finset.mul_sum, hk, MonoidAlgebra.of_apply,
      MonoidAlgebra.single_mul_single, one_mul]
  rw [hx, faAlg_sum]
  simp only [faAlg_single]

/-- For `1`-periodic `f`, `(f|(T N))(z) = (f|N)(z)`. -/
theorem fa_T_mul (N : Mat2) (f : ℂ → ℂ) (hf : ∀ w, f (w + 1) = f w) (z : ℂ) :
    fa (matT * N) f z = fa N f z := by
  have hj : jj (matT * N) z = jj N z := by
    simp [jj, matT, Matrix.mul_apply, Fin.sum_univ_two]
  by_cases h : jj N z = 0
  · simp [fa, hj, h]
  · have : ((matT * N) 0 0 : ℂ) * z + ((matT * N) 0 1 : ℂ) =
        ((N 0 0 : ℂ) * z + N 0 1) + jj N z := by
      simp [jj, matT, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    unfold fa
    rw [hj, this, add_div, div_self h, hf]

/-- For `1`-periodic `f`, `(f|((1 - T) η))(z) = 0`. -/
theorem faAlg_one_sub_T_mul (η : HeckeAlg) (f : ℂ → ℂ) (hf : ∀ w, f (w + 1) = f w) (z : ℂ) :
    faAlg ((1 - hk matT) * η) f z = 0 := by
  rw [sub_mul, faAlg_sub, one_mul, faAlg_hk_mul]
  have : ∀ N ∈ η.coeff.support, (η.coeff N : ℂ) * fa (matT * N) f z = (η.coeff N : ℂ) * fa N f z :=
    fun N _ => by rw [fa_T_mul N f hf z]
  rw [Finset.sum_congr rfl this]
  rw [sub_eq_zero]
  rfl

/-- The Möbius image `(az + b)/(cz + d)`. -/
def mob (M : Mat2) (z : ℂ) : ℂ := ((M 0 0 : ℂ) * z + M 0 1) / jj M z

/-- `(f|M)(z) = j(M, z)¹⁰ f(Mz)`. -/
theorem fa_eq (M : Mat2) (f : ℂ → ℂ) (z : ℂ) : fa M f z = jj M z ^ 10 * f (mob M z) := rfl

/-- `cz + d ≠ 0` for `det M > 0` and `Im z > 0`. -/
theorem jj_ne_zero {M : Mat2} (hM : 0 < M.det) {z : ℂ} (hz : 0 < z.im) : jj M z ≠ 0 := by
  intro h
  have hre : (M 1 0 : ℝ) * z.re + M 1 1 = 0 := by
    have := congrArg Complex.re h
    simpa [jj] using this
  have him : (M 1 0 : ℝ) * z.im = 0 := by
    have := congrArg Complex.im h
    simpa [jj] using this
  have hc : M 1 0 = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hz.ne'
  have hd : M 1 1 = 0 := by
    rw [hc] at hre
    simpa using hre
  rw [Matrix.det_fin_two, hc, hd] at hM
  simp at hM

/-- `Im(Mz) > 0` for `det M > 0` and `Im z > 0`. -/
theorem mob_im {M : Mat2} (hM : 0 < M.det) {z : ℂ} (hz : 0 < z.im) : 0 < (mob M z).im := by
  have hj := jj_ne_zero hM hz
  have hns : 0 < Complex.normSq (jj M z) := Complex.normSq_pos.mpr hj
  have e : (mob M z).im = (M.det : ℝ) * z.im / Complex.normSq (jj M z) := by
    unfold mob
    rw [Complex.div_im]
    simp only [jj, Matrix.det_fin_two, Complex.add_im, Complex.add_re, Complex.mul_im,
      Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
      Complex.normSq_apply]
    push_cast
    field_simp
    ring
  rw [e]
  have : (0 : ℝ) < M.det := by exact_mod_cast hM
  positivity

/-- `(f|ξ)(z)` depends only on the values of `f` at the points `Mz`, `M` in the support of `ξ`. -/
theorem faAlg_congr (ξ : HeckeAlg) (f g : ℂ → ℂ) (z : ℂ)
    (h : ∀ M ∈ ξ.coeff.support, f (mob M z) = g (mob M z)) : faAlg ξ f z = faAlg ξ g z := by
  unfold faAlg
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [fa_eq, fa_eq, h M hM]

/-- `((c f)|ξ)(z) = c (f|ξ)(z)` for a constant `c`. -/
theorem faAlg_const_smul (ξ : HeckeAlg) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    faAlg ξ (fun w => c * f w) z = c * faAlg ξ f z := by
  unfold faAlg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [fa_eq, fa_eq]
  ring

/-- `(f|1)(z) = f(z)`. -/
theorem faAlg_one (f : ℂ → ℂ) (z : ℂ) : faAlg 1 f z = f z := by
  have : (1 : HeckeAlg) = MonoidAlgebra.single 1 1 := rfl
  rw [this, faAlg_single]
  simp [fa, jj]

end RamanujanPetersson
