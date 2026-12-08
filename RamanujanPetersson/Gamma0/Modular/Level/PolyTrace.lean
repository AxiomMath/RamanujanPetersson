module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The trace of `polyActW` on `ℂ[X]_{≤ w}`

For `M ∈ M₂(ℤ)`, the trace of the weight-`(-w)` action `polyActW w M` on `ℂ[X]_{≤ w}` is
`symTrace w (tr M) (det M)`. The complex version `rho w a b c d` of `polyActW` is an
anti-representation of `M₂(ℂ)` on `ℂ[X]_{≤ w}`, so its trace is invariant under conjugation, and on
an upper triangular matrix `[[α, e], [0, β]]` it is `∑_{i ≤ w} αⁱ β^(w-i)`.

## Main definitions

* `rho w a b c d`: `P ↦ ∑_{i ≤ w} pᵢ (aX + b)ⁱ (cX + d)^(w-i)` on `ℂ[X]`.
* `rhoE w a b c d`, `rhoM w A`: its restriction to `ℂ[X]_{≤ w}`, and the same for the entries of a
  matrix `A`.
* `degLTbasis w`: the basis `1, X, …, X^w` of `ℂ[X]_{≤ w}`.
* `symTraceC`: the complex version of `symTrace`.

## Main results

* `rhoM_mul`: `rhoM w (A * B) = rhoM w B * rhoM w A`.
* `trace_rhoE`: `tr(rhoE w a b c d) = symTraceC w (a + d) (ad - bc)`.
* `trace_polyActW`: `tr(polyActW w M | ℂ[X]_{≤ w}) = symTrace w (tr M) (det M)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral.TrVN

open RamanujanPetersson Polynomial Finset

/-- The linear map `P ↦ ∑_{i ≤ w} pᵢ (aX + b)ⁱ (cX + d)^(w-i)` on `ℂ[X]`. -/
noncomputable def rho (w : ℕ) (a b c d : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun P := ∑ i ∈ Finset.range (w + 1), C (P.coeff i) *
    (C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)
  map_add' P Q := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c P := by
    simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, C_mul,
      RingHom.id_apply, Finset.smul_sum, smul_eq_C_mul]
    refine Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, C_mul]; ring

/-- `polyActW w M` is `rho w` of the entries of `M`. -/
lemma polyActW_eq_rho (w : ℕ) (M : Mat2) :
    polyActW w M = rho w (M 0 0 : ℂ) (M 0 1 : ℂ) (M 1 0 : ℂ) (M 1 1 : ℂ) := rfl

/-- For `i ≤ w`, `rho w a b c d (Xⁱ) = (aX + b)ⁱ (cX + d)^(w-i)`. -/
lemma rho_X_pow (w : ℕ) (a b c d : ℂ) (i : ℕ) (hi : i ≤ w) :
    rho w a b c d (X ^ i) = (C a * X + C b) ^ i * (C c * X + C d) ^ (w - i) := by
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `deg (aX + b) ≤ 1`. -/
lemma natDegree_lin_le (a b : ℂ) : (C a * X + C b).natDegree ≤ 1 := natDegree_linear_le

/-- For `i ≤ w`, `deg ((aX + b)ⁱ (cX + d)^(w-i)) ≤ w`. -/
lemma natDegree_lin_pow_mul_le (a b c d : ℂ) (w i : ℕ) (hi : i ≤ w) :
    ((C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)).natDegree ≤ w := by
  refine (natDegree_mul_le).trans ?_
  have h1 := (natDegree_pow_le (p := C a * X + C b) (n := i)).trans
    (Nat.mul_le_mul_left i (natDegree_lin_le a b))
  have h2 := (natDegree_pow_le (p := C c * X + C d) (n := w - i)).trans
    (Nat.mul_le_mul_left (w - i) (natDegree_lin_le c d))
  omega

/-- A polynomial of `natDegree ≤ w` lies in `ℂ[X]_{≤ w}`. -/
lemma mem_degreeLT_of_natDegree_le {w : ℕ} {p : ℂ[X]} (h : p.natDegree ≤ w) :
    p ∈ degreeLT ℂ (w + 1) := by
  rw [mem_degreeLT]
  exact lt_of_le_of_lt (degree_le_of_natDegree_le h) (by exact_mod_cast Nat.lt_succ_self w)

/-- A polynomial in `ℂ[X]_{≤ w}` has `natDegree ≤ w`. -/
lemma natDegree_le_of_mem_degreeLT {w : ℕ} {p : ℂ[X]} (h : p ∈ degreeLT ℂ (w + 1)) :
    p.natDegree ≤ w := by
  rw [mem_degreeLT] at h
  by_cases hp : p = 0
  · simp [hp]
  · have := (natDegree_lt_iff_degree_lt hp).2 h
    omega

/-- `rho w a b c d` maps `ℂ[X]_{≤ w}` into itself. -/
lemma rho_mem (w : ℕ) (a b c d : ℂ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    rho w a b c d P ∈ degreeLT ℂ (w + 1) := by
  apply mem_degreeLT_of_natDegree_le
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [mul_assoc]
  refine (natDegree_C_mul_le _ _).trans ?_
  exact natDegree_lin_pow_mul_le a b c d w i hi'

/-- A polynomial `P ∈ ℂ[X]_{≤ w}` is `∑_{i ≤ w} pᵢ Xⁱ`. -/
lemma eq_sum_of_mem_degreeLT {w : ℕ} {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    P = ∑ i ∈ Finset.range (w + 1), C (P.coeff i) * X ^ i := by
  conv_lhs => rw [P.as_sum_range' (w + 1) (by
    have := natDegree_le_of_mem_degreeLT hP
    omega)]
  simp [C_mul_X_pow_eq_monomial]

/-- For `P ∈ ℂ[X]_{≤ w₁}` and `Q ∈ ℂ[X]_{≤ w₂}`, `rho (w₁ + w₂) a b c d (P Q)` is
`rho w₁ a b c d P · rho w₂ a b c d Q`. -/
lemma rho_mul_poly (w₁ w₂ : ℕ) (a b c d : ℂ) {P Q : ℂ[X]} (hP : P ∈ degreeLT ℂ (w₁ + 1))
    (hQ : Q ∈ degreeLT ℂ (w₂ + 1)) :
    rho (w₁ + w₂) a b c d (P * Q) = rho w₁ a b c d P * rho w₂ a b c d Q := by
  rw [eq_sum_of_mem_degreeLT hP, eq_sum_of_mem_degreeLT hQ]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hi' := Finset.mem_range.1 hi
  have hj' := Finset.mem_range.1 hj
  have e : (C (P.coeff j) * X ^ j) * (C (Q.coeff i) * X ^ i) =
      C (P.coeff j * Q.coeff i) * X ^ (j + i) := by rw [C_mul, pow_add]; ring
  have rC : ∀ (w : ℕ) (c' : ℂ) (k : ℕ), rho w a b c d (C c' * X ^ k) = C c' * rho w a b c d (X ^ k) := by
    intro w c' k; rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  rw [e, rC, rC, rC, rho_X_pow _ _ _ _ _ _ (by omega), rho_X_pow _ _ _ _ _ _ (by omega),
    rho_X_pow _ _ _ _ _ _ (by omega), C_mul, show w₁ + w₂ - (j + i) = (w₁ - j) + (w₂ - i) by omega,
    pow_add, pow_add]
  ring

/-- `rho 0 a b c d 1 = 1`. -/
lemma rho_zero_one (a b c d : ℂ) : rho 0 a b c d 1 = 1 := by
  simp [rho]

/-- For `Q` of degree `≤ 1`, `rho n a b c d (Qⁿ) = (rho 1 a b c d Q)ⁿ`. -/
lemma rho_pow (a b c d : ℂ) {Q : ℂ[X]} (hQ : Q ∈ degreeLT ℂ (1 + 1)) (n : ℕ) :
    rho n a b c d (Q ^ n) = (rho 1 a b c d Q) ^ n := by
  induction n with
  | zero => simpa using rho_zero_one a b c d
  | succ n ih =>
    have hQn : Q ^ n ∈ degreeLT ℂ (n + 1) := by
      apply mem_degreeLT_of_natDegree_le
      have := natDegree_le_of_mem_degreeLT hQ
      exact (natDegree_pow_le).trans (Nat.mul_le_mul_left n this |>.trans (by omega))
    rw [pow_succ, rho_mul_poly n 1 a b c d hQn hQ, ih, pow_succ]

/-- `rho 1 a' b' c' d' (aX + b) = (aa' + bc') X + (ab' + bd')`. -/
lemma rho_one_lin (a b a' b' c' d' : ℂ) :
    rho 1 a' b' c' d' (C a * X + C b) =
      C (a * a' + b * c') * X + C (a * b' + b * d') := by
  have h0 : (C a * X + C b).coeff 0 = b := by simp
  have h1 : (C a * X + C b).coeff 1 = a := by simp
  simp only [rho, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, h0, h1]
  simp only [C_add, C_mul]
  ring

/-- For `i ≤ w`, `rho w a' b' c' d'` maps `(aX + b)ⁱ (cX + d)^(w-i)` to
`((aa' + bc') X + (ab' + bd'))ⁱ ((ca' + dc') X + (cb' + dd'))^(w-i)`. -/
lemma rho_lin_pow_mul (w : ℕ) (a b c d : ℂ) (a' b' c' d' : ℂ) (i : ℕ) (hi : i ≤ w) :
    rho w a' b' c' d' ((C a * X + C b) ^ i * (C c * X + C d) ^ (w - i)) =
      (C (a * a' + b * c') * X + C (a * b' + b * d')) ^ i *
        (C (c * a' + d * c') * X + C (c * b' + d * d')) ^ (w - i) := by
  have hL : ∀ x y : ℂ, C x * X + C y ∈ degreeLT ℂ (1 + 1) := fun x y =>
    mem_degreeLT_of_natDegree_le (natDegree_lin_le x y)
  have hLp : ∀ (x y : ℂ) (n : ℕ), (C x * X + C y) ^ n ∈ degreeLT ℂ (n + 1) := fun x y n => by
    apply mem_degreeLT_of_natDegree_le
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left n (natDegree_lin_le x y)|>.trans (by omega))
  have := rho_mul_poly i (w - i) a' b' c' d' (hLp a b i) (hLp c d (w - i))
  rw [show i + (w - i) = w by omega] at this
  rw [this, rho_pow a' b' c' d' (hL a b), rho_pow a' b' c' d' (hL c d), rho_one_lin,
    rho_one_lin]

/-- Anti-multiplicativity on `ℂ[X]_{≤ w}`: `ρ(B) ∘ ρ(A) = ρ(AB)` for `A = [[a, b], [c, d]]` and
`B = [[a', b'], [c', d']]`. -/
lemma rho_rho (w : ℕ) (a b c d a' b' c' d' : ℂ) {P : ℂ[X]} (hP : P ∈ degreeLT ℂ (w + 1)) :
    rho w a' b' c' d' (rho w a b c d P) =
      rho w (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') P := by
  have rC : ∀ (w : ℕ) (a b c d : ℂ) (c' : ℂ) (Q : ℂ[X]), rho w a b c d (C c' * Q) =
      C c' * rho w a b c d Q := by
    intro w a b c d c' Q; rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  conv_lhs => rw [eq_sum_of_mem_degreeLT hP]
  conv_rhs => rw [eq_sum_of_mem_degreeLT hP]
  simp only [map_sum, rC]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [rho_X_pow _ _ _ _ _ _ hi', rho_lin_pow_mul _ _ _ _ _ _ _ _ _ _ hi',
    rho_X_pow _ _ _ _ _ _ hi']

/-- The restriction of `rho w a b c d` to an endomorphism of `ℂ[X]_{≤ w}`. -/
noncomputable def rhoE (w : ℕ) (a b c d : ℂ) : Module.End ℂ (degreeLT ℂ (w + 1)) :=
  (rho w a b c d).restrict (fun _ hP => rho_mem w a b c d hP)

/-- `rhoE w a b c d P = rho w a b c d P`, as polynomials. -/
lemma rhoE_apply (w : ℕ) (a b c d : ℂ) (P : degreeLT ℂ (w + 1)) :
    ((rhoE w a b c d P : degreeLT ℂ (w + 1)) : ℂ[X]) = rho w a b c d P := rfl

/-- `rhoE w a b c d` for a complex matrix `A = [[a, b], [c, d]]`. -/
noncomputable def rhoM (w : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) : Module.End ℂ (degreeLT ℂ (w + 1)) :=
  rhoE w (A 0 0) (A 0 1) (A 1 0) (A 1 1)

/-- `rhoM w (A * B) = rhoM w B * rhoM w A`. -/
lemma rhoM_mul (w : ℕ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    rhoM w (A * B) = rhoM w B * rhoM w A := by
  ext P : 2
  simp only [rhoM, Module.End.mul_apply, rhoE_apply, Matrix.mul_apply, Fin.sum_univ_two]
  exact (rho_rho w _ _ _ _ _ _ _ _ P.2).symm

/-- `rhoM w 1 = 1`. -/
lemma rhoM_one (w : ℕ) : rhoM w 1 = 1 := by
  ext P : 2
  simp only [rhoM, rhoE_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.isValue,
    ne_eq, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, not_false_eq_true, Module.End.one_apply]
  conv_rhs => rw [eq_sum_of_mem_degreeLT P.2]
  simp [rho]

/-- If `A g = g B` with `g` invertible (inverse `g'`), then `tr(rhoM w A) = tr(rhoM w B)`. -/
lemma trace_rhoM_conj (w : ℕ) (A B g g' : Matrix (Fin 2) (Fin 2) ℂ) (h : A * g = g * B)
    (h1 : g' * g = 1) (h2 : g * g' = 1) :
    LinearMap.trace ℂ _ (rhoM w A) = LinearMap.trace ℂ _ (rhoM w B) := by
  have hA : A = g * (B * g') := by
    calc A = A * (g * g') := by rw [h2, Matrix.mul_one]
      _ = (A * g) * g' := by rw [Matrix.mul_assoc]
      _ = g * (B * g') := by rw [h, Matrix.mul_assoc]
  have : rhoM w A = rhoM w g' * (rhoM w B * rhoM w g) := by
    rw [hA, rhoM_mul, rhoM_mul]; simp [mul_assoc]
  rw [this, LinearMap.trace_mul_comm, mul_assoc, ← rhoM_mul, h1, rhoM_one, mul_one]

/-- The basis `1, X, …, X^w` of `ℂ[X]_{≤ w}`. -/
noncomputable def degLTbasis (w : ℕ) : Module.Basis (Fin (w + 1)) ℂ (degreeLT ℂ (w + 1)) :=
  (Pi.basisFun ℂ (Fin (w + 1))).map (Polynomial.degreeLTEquiv ℂ (w + 1)).symm

/-- The `i`-th element of `degLTbasis w` is `Xⁱ`. -/
lemma degLTbasis_coe (w : ℕ) (i : Fin (w + 1)) : (degLTbasis w i : ℂ[X]) = X ^ (i : ℕ) := by
  rw [degLTbasis, Module.Basis.map_apply]
  show (∑ j : Fin (w + 1), monomial (j : ℕ) (Pi.basisFun ℂ (Fin (w + 1)) i j)) = X ^ (i : ℕ)
  simp [Pi.basisFun_apply, Pi.single_apply, ← C_mul_X_pow_eq_monomial]

/-- The `i`-th coordinate of `p` in `degLTbasis w` is the coefficient of `Xⁱ` in `p`. -/
lemma degLTbasis_repr (w : ℕ) (p : degreeLT ℂ (w + 1)) (i : Fin (w + 1)) :
    (degLTbasis w).repr p i = (p : ℂ[X]).coeff i := by
  simp [degLTbasis, Module.Basis.map_repr, Polynomial.degreeLTEquiv]

/-- The trace of `rhoE w a b c d` is the sum over `i ≤ w` of the coefficient of `Xⁱ` in
`rho w a b c d (Xⁱ)`. -/
lemma trace_rhoE_eq_sum (w : ℕ) (a b c d : ℂ) :
    LinearMap.trace ℂ _ (rhoE w a b c d) =
      ∑ i : Fin (w + 1), (rho w a b c d (X ^ (i : ℕ))).coeff i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (degLTbasis w), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, degLTbasis_repr, rhoE_apply, degLTbasis_coe]

/-- The coefficient of `X^m` in `(aX + b)^m` is `a^m`. -/
lemma coeff_lin_pow' (a b : ℂ) (m : ℕ) : ((C a * X + C b) ^ m).coeff m = a ^ m := by
  have := coeff_pow_of_natDegree_le (p := C a * X + C b) (n := 1) (m := m) (natDegree_lin_le a b)
  simpa using this

/-- The complex version of `symTrace`: `symTraceC 0 a q = 1`, `symTraceC 1 a q = a` and
`symTraceC (k + 2) a q = a symTraceC (k + 1) a q - q symTraceC k a q`. -/
noncomputable def symTraceC : ℕ → ℂ → ℂ → ℂ
  | 0, _, _ => 1
  | 1, a, _ => a
  | (k + 2), a, q => a * symTraceC (k + 1) a q - q * symTraceC k a q

/-- `symTrace w a q`, cast to `ℂ`, is `symTraceC w a q`. -/
lemma symTrace_cast (w : ℕ) (a q : ℤ) : ((symTrace w a q : ℤ) : ℂ) = symTraceC w a q := by
  induction w using Nat.twoStepInduction with
  | zero => simp [symTrace, symTraceC]
  | one => simp [symTrace, symTraceC]
  | more k ih1 ih2 => simp [symTrace, symTraceC, ih1, ih2]

/-- `∑_{i < n+2} αⁱ β^(n+1-i) = β ∑_{i < n+1} αⁱ β^(n-i) + α^(n+1)`. -/
lemma geom_two_succ (α β : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), α ^ i * β ^ (n + 1 - i) =
      β * ∑ i ∈ Finset.range (n + 1), α ^ i * β ^ (n - i) + α ^ (n + 1) := by
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]; ring
  · simp

/-- `∑_{i < n+2} αⁱ β^(n+1-i) = α ∑_{i < n+1} αⁱ β^(n-i) + β^(n+1)`. -/
lemma geom_two_succ' (α β : ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2), α ^ i * β ^ (n + 1 - i) =
      α * ∑ i ∈ Finset.range (n + 1), α ^ i * β ^ (n - i) + β ^ (n + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [show n + 1 - (i + 1) = n - i by omega, pow_succ]; ring

/-- `∑_{i ≤ w} αⁱ β^(w-i) = symTraceC w (α + β) (αβ)`. -/
lemma geom_two_eq (α β : ℂ) (w : ℕ) :
    ∑ i ∈ Finset.range (w + 1), α ^ i * β ^ (w - i) = symTraceC w (α + β) (α * β) := by
  induction w using Nat.twoStepInduction with
  | zero => simp [symTraceC]
  | one => simp [symTraceC, Finset.sum_range_succ]; ring
  | more k ih1 ih2 =>
    rw [symTraceC, ← ih1, ← ih2]
    have h1 := geom_two_succ α β (k + 1)
    have h2 := geom_two_succ α β k
    linear_combination h1 - α * h2

/-- For an upper triangular matrix `[[α, e], [0, β]]`,
`tr(rhoE w α e 0 β) = symTraceC w (α + β) (αβ)`. -/
lemma trace_rhoE_upper (w : ℕ) (α e β : ℂ) :
    LinearMap.trace ℂ _ (rhoE w α e 0 β) = symTraceC w (α + β) (α * β) := by
  rw [trace_rhoE_eq_sum, Fin.sum_univ_eq_sum_range (fun i => (rho w α e 0 β (X ^ i)).coeff i)
    (w + 1), ← geom_two_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := by have := Finset.mem_range.1 hi; omega
  rw [rho_X_pow _ _ _ _ _ _ hi']
  simp only [map_zero, zero_mul, zero_add, ← C_pow, coeff_mul_C, coeff_lin_pow']

/-- Every complex `2 × 2` matrix `A` is conjugate to an upper triangular matrix `[[α, e], [0, β]]`
with `α + β = tr A` and `αβ = det A`. -/
lemma exists_triangular (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (α β e : ℂ) (g g' : Matrix (Fin 2) (Fin 2) ℂ), A * g = g * !![α, e; 0, β] ∧
      g' * g = 1 ∧ g * g' = 1 ∧ α + β = A 0 0 + A 1 1 ∧ α * β = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℂ, A = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two A⟩
  by_cases hc : c = 0
  · refine ⟨a, d, b, 1, 1, ?_, by simp, by simp, rfl, by simp [hc]⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hc]
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((a - d) ^ 2 + 4 * (b * c))
      (by norm_num : 0 < 2)
    obtain ⟨α, hα⟩ : ∃ α : ℂ, α = (a + d + s) / 2 := ⟨_, rfl⟩
    have hroot : α ^ 2 - (a + d) * α + (a * d - b * c) = 0 := by
      rw [hα]; linear_combination (1 / 4 : ℂ) * hs
    refine ⟨α, a + d - α, 1, !![α - d, 1; c, 0], !![0, 1 / c; 1, -(α - d) / c], ?_, ?_, ?_,
      by show α + (a + d - α) = a + d; ring,
      by show α * (a + d - α) = a * d - b * c; linear_combination -hroot⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | linear_combination hroot | linear_combination -hroot
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | (field_simp; try ring1)
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | ring1 | (field_simp; try ring1)

/-- `tr(rhoE w a b c d) = symTraceC w (a + d) (ad - bc)`. -/
theorem trace_rhoE (w : ℕ) (a b c d : ℂ) :
    LinearMap.trace ℂ _ (rhoE w a b c d) = symTraceC w (a + d) (a * d - b * c) := by
  obtain ⟨α, β, e, g, g', h, h1, h2, h3, h4⟩ := exists_triangular !![a, b; c, d]
  have := trace_rhoM_conj w _ _ g g' h h1 h2
  simp only [rhoM] at this
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons] at this h3 h4
  rw [this, trace_rhoE_upper, h3, h4]

/-- The trace of `polyActW w M` on `ℂ[X]_{≤ w}` is `symTrace w (tr M) (det M)`. -/
theorem trace_polyActW (w : ℕ) (M : Mat2) :
    LinearMap.trace ℂ (degreeLT ℂ (w + 1))
      ((polyActW w M).restrict (fun _ hP => rho_mem w _ _ _ _ hP)) =
      (symTrace w M.trace M.det : ℂ) := by
  rw [symTrace_cast]
  have e : (polyActW w M).restrict (fun _ hP => rho_mem w _ _ _ _ hP) =
      rhoE w (M 0 0 : ℂ) (M 0 1 : ℂ) (M 1 0 : ℂ) (M 1 1 : ℂ) := rfl
  rw [e, trace_rhoE, Matrix.trace_fin_two, Matrix.det_fin_two]
  push_cast; rfl

end RamanujanPeterssonGeneral.TrVN
