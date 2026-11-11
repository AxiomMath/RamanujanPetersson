module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Defs

/-!
# Fixed-point counts of form matrices

The counts `fixPlus N M = #{u ∈ (ZMod N)² : ord u = N, u M = u}` and `fixN N M` (the fixed points
of `M` on `Γ₁(N)\PSL₂(ℤ)`) of an integer `2 × 2` matrix `M` depend only on the conjugacy class of
`M` modulo `N` under matrices with unit determinant.

* Write `formMat t a b c = s + f Θ` with `f` the content of `[a, b, c]` and
  `Θ = [[0, -c'], [a', b']]`. Then `Θ` is non-scalar modulo every prime, so it has a cyclic vector
  modulo `N` and is conjugate modulo `N` to its companion matrix. Hence `formMat t a b c` is
  conjugate modulo `N` to `ordMat t q f`, the matrix of `π` on the order of index `f` over `ℤ[π]`.
* For `u` prime to `N`, `ordMat t q (u f)` is conjugate modulo `N` to `ordMat t q f`.
* For `N ≥ 3`, `fixN N M = (fixPlus N M + fixPlus N (-M)) / 2`, since `v = -v` forces `ord v ≤ 2`;
  and `-ordMat t q f` is conjugate to `ordMat (-t) q f`.

## Main results

* `fixPlus_eq_of_conj`, `fixN_eq_of_conj`: `fixPlus` and `fixN` are invariant under conjugation
  modulo `N` by a matrix with unit determinant.
* `fixPlus_formMat`, `fixN_formMat`: `formMat t a b c` may be replaced by `ordMat t q f`, `f` the
  content of `[a, b, c]`.
* `fixPlus_ordMat_mul`, `fixN_ordMat_mul`: `ordMat t q (u f)` may be replaced by `ordMat t q f` for
  `u` prime to `N`.
* `fixN_eq_half`: `fixN N M = (fixPlus N M + fixPlus N (-M)) / 2` for `N ≥ 3`.
* `fixPlus_neg_ordMat`: `fixPlus N (-ordMat t q f) = fixPlus N (ordMat (-t) q f)`.
* `fixPlus_le`, `fixN_le`: both counts are at most `N²`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset



private def vecEquiv (N : ℕ) (P : Matrix (Fin 2) (Fin 2) (ZMod N)) (hP : IsUnit P.det) :
    PVec N ≃ PVec N where
  toFun u := Matrix.vecMul u P
  invFun u := Matrix.vecMul u P⁻¹
  left_inv u := by
    simp [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP]
  right_inv u := by
    simp [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hP]

private lemma addOrderOf_vecMul (N : ℕ) (P : Matrix (Fin 2) (Fin 2) (ZMod N)) (hP : IsUnit P.det)
    (u : PVec N) : addOrderOf (Matrix.vecMul u P) = addOrderOf u := by
  let f : PVec N →+ PVec N :=
    { toFun := fun u => Matrix.vecMul u P
      map_zero' := by simp
      map_add' := fun a b => by simp [Matrix.add_vecMul] }
  exact addOrderOf_injective f (vecEquiv N P hP).injective u

private lemma vecMul_cancel (N : ℕ) (P : Matrix (Fin 2) (Fin 2) (ZMod N)) (hP : IsUnit P.det)
    (u v : PVec N) : Matrix.vecMul u P = Matrix.vecMul v P ↔ u = v :=
  (vecEquiv N P hP).injective.eq_iff

private lemma card_fix_eq (N : ℕ) [NeZero N] (X Y P : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hP : IsUnit P.det) (h : X * P = P * Y) :
    (#{u : PVec N | addOrderOf u = N ∧ Matrix.vecMul u X = u} =
      #{u : PVec N | addOrderOf u = N ∧ Matrix.vecMul u Y = u}) ∧
    (#{u : PVec N | addOrderOf u = N ∧ (Matrix.vecMul u X = u ∨ Matrix.vecMul u X = -u)} =
      #{u : PVec N | addOrderOf u = N ∧ (Matrix.vecMul u Y = u ∨ Matrix.vecMul u Y = -u)}) := by
  have key : ∀ u : PVec N, Matrix.vecMul (Matrix.vecMul u P) Y = Matrix.vecMul (Matrix.vecMul u X) P := by
    intro u; rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, h]
  constructor
  · refine Finset.card_equiv (vecEquiv N P hP) ?_
    intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecEquiv, Equiv.coe_fn_mk]
    rw [addOrderOf_vecMul N P hP, key, vecMul_cancel N P hP]
  · refine Finset.card_equiv (vecEquiv N P hP) ?_
    intro u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, vecEquiv, Equiv.coe_fn_mk]
    rw [addOrderOf_vecMul N P hP, key, ← Matrix.neg_vecMul, vecMul_cancel N P hP,
      vecMul_cancel N P hP]



private lemma isCoprime_of_dvd_sub {g g' n : ℤ} (h : IsCoprime g' n) (hd : n ∣ g - g') :
    IsCoprime g n := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨w, hw⟩ := hd
  refine ⟨u, v - u * w, ?_⟩
  have : g = g' + n * w := by linarith
  subst this
  linear_combination huv

private lemma exists_coprime_rep (a b c : ℤ)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a → (p : ℤ) ∣ b → (p : ℤ) ∣ c → False) :
    ∀ N : ℕ, 0 < N → ∃ x y : ℤ, IsCoprime (a * x ^ 2 + b * x * y + c * y ^ 2) (N : ℤ) := by
  intro N
  refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_ N
  · intro p n hp hn _
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have key : ∃ x y : ℤ, ¬ (p : ℤ) ∣ a * x ^ 2 + b * x * y + c * y ^ 2 := by
      by_cases ha : (p : ℤ) ∣ a
      · by_cases hc : (p : ℤ) ∣ c
        · by_cases hs : (p : ℤ) ∣ a + b + c
          · exfalso
            have hb : (p : ℤ) ∣ b := by
              have : b = (a + b + c) - a - c := by ring
              rw [this]; exact (hs.sub ha).sub hc
            exact hprim p hp ha hb hc
          · exact ⟨1, 1, by simpa using hs⟩
        · exact ⟨0, 1, by simpa using hc⟩
      · exact ⟨1, 0, by simpa using ha⟩
    obtain ⟨x, y, hxy⟩ := key
    refine ⟨x, y, ?_⟩
    have h1 : IsCoprime (a * x ^ 2 + b * x * y + c * y ^ 2) (p : ℤ) :=
      (hpz.irreducible.coprime_iff_not_dvd.mpr hxy).symm
    have := h1.pow_right (n := n)
    simpa using this
  · intro h; omega
  · intro _; exact ⟨0, 0, by rw [Nat.cast_one]; exact isCoprime_one_right⟩
  · intro m n hm hn hmn ihm ihn _
    obtain ⟨x₁, y₁, h₁⟩ := ihm (by omega)
    obtain ⟨x₂, y₂, h₂⟩ := ihn (by omega)
    have hc : IsCoprime (m : ℤ) (n : ℤ) := by
      simpa using (Nat.isCoprime_iff_coprime.mpr hmn)
    obtain ⟨u, v, huv⟩ := hc
    set x : ℤ := x₁ * v * n + x₂ * u * m
    set y : ℤ := y₁ * v * n + y₂ * u * m
    have hx1 : (m : ℤ) ∣ x - x₁ := ⟨u * (x₂ - x₁), by simp only [x]; linear_combination x₁ * huv⟩
    have hy1 : (m : ℤ) ∣ y - y₁ := ⟨u * (y₂ - y₁), by simp only [y]; linear_combination y₁ * huv⟩
    have hx2 : (n : ℤ) ∣ x - x₂ := ⟨v * (x₁ - x₂), by simp only [x]; linear_combination x₂ * huv⟩
    have hy2 : (n : ℤ) ∣ y - y₂ := ⟨v * (y₁ - y₂), by simp only [y]; linear_combination y₂ * huv⟩
    have dv : ∀ (k x' y' xx yy : ℤ), k ∣ x' - xx → k ∣ y' - yy →
        k ∣ (a * x' ^ 2 + b * x' * y' + c * y' ^ 2) - (a * xx ^ 2 + b * xx * yy + c * yy ^ 2) := by
      intro k x' y' xx yy hx hy
      obtain ⟨p, hp⟩ := hx
      obtain ⟨r, hr⟩ := hy
      refine ⟨a * (p * (x' + xx)) + b * (p * y' + xx * r) + c * (r * (y' + yy)), ?_⟩
      have e1 : x' = xx + k * p := by linarith
      have e2 : y' = yy + k * r := by linarith
      subst e1 e2
      ring
    refine ⟨x, y, ?_⟩
    have c1 := isCoprime_of_dvd_sub h₁ (dv _ _ _ _ _ hx1 hy1)
    have c2 := isCoprime_of_dvd_sub h₂ (dv _ _ _ _ _ hx2 hy2)
    push_cast
    exact IsCoprime.mul_right c1 c2

private lemma matN_mul (N : ℕ) (A B : Mat2) : matN N (A * B) = matN N A * matN N B := by
  ext i j; simp [matN, Matrix.mul_apply]

private lemma matN_det (N : ℕ) (M : Mat2) : (matN N M).det = ((M.det : ℤ) : ZMod N) := by
  have := RingHom.map_det (Int.castRingHom (ZMod N)) M
  simpa [matN] using this.symm

private lemma isUnit_det_matN (N : ℕ) (M : Mat2) (h : IsCoprime M.det (N : ℤ)) :
    IsUnit (matN N M).det := by
  rw [matN_det]
  obtain ⟨u, v, huv⟩ := h
  have := congrArg (Int.cast : ℤ → ZMod N) huv
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast, ZMod.natCast_self,
    mul_zero, add_zero] at this
  exact IsUnit.of_mul_eq_one (u : ZMod N) (by rw [mul_comm]; exact this)

/-- `T` has a cyclic vector mod `N`: `det [v; vT]` is a unit for some `v = (x, y)`. -/
private def Cyc (N : ℕ) (T : Mat2) : Prop :=
  ∃ x y : ℤ, IsCoprime (T 0 1 * x ^ 2 + (T 1 1 - T 0 0) * x * y - T 1 0 * y ^ 2) (N : ℤ)

private def cycMat (T : Mat2) (x y : ℤ) : Mat2 :=
  !![x, y; x * T 0 0 + y * T 1 0, x * T 0 1 + y * T 1 1]

private lemma det_cycMat (T : Mat2) (x y : ℤ) :
    (cycMat T x y).det = T 0 1 * x ^ 2 + (T 1 1 - T 0 0) * x * y - T 1 0 * y ^ 2 := by
  simp [cycMat, Matrix.det_fin_two]; ring

private lemma cycMat_mul (T : Mat2) (x y : ℤ) :
    cycMat T x y * T = !![0, 1; -T.det, T 0 0 + T 1 1] * cycMat T x y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cycMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

private lemma conj_of_cyc (N : ℕ) [NeZero N] (T T' : Mat2)
    (htr : T 0 0 + T 1 1 = T' 0 0 + T' 1 1) (hdet : T.det = T'.det) (h : Cyc N T)
    (h' : Cyc N T') :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧ matN N T * P = P * matN N T' := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨x', y', hxy'⟩ := h'
  have u1 : IsUnit (matN N (cycMat T x y)).det :=
    isUnit_det_matN N _ (by rw [det_cycMat]; exact hxy)
  have u2 : IsUnit (matN N (cycMat T' x' y')).det :=
    isUnit_det_matN N _ (by rw [det_cycMat]; exact hxy')
  have e1 := congrArg (matN N) (cycMat_mul T x y)
  have e2 := congrArg (matN N) (cycMat_mul T' x' y')
  rw [matN_mul, matN_mul] at e1 e2
  have hC : (!![0, 1; -T.det, T 0 0 + T 1 1] : Mat2) = !![0, 1; -T'.det, T' 0 0 + T' 1 1] := by
    rw [hdet, htr]
  rw [hC] at e1
  generalize matN N (cycMat T x y) = X1 at *
  generalize matN N (cycMat T' x' y') = X2 at *
  generalize matN N !![0, 1; -T'.det, T' 0 0 + T' 1 1] = C at *
  have i1 : X1⁻¹ * X1 = 1 := Matrix.nonsing_inv_mul _ u1
  have i2 : X1 * X1⁻¹ = 1 := Matrix.mul_nonsing_inv _ u1
  have h1 : matN N T * X1⁻¹ = X1⁻¹ * C := by
    calc matN N T * X1⁻¹ = X1⁻¹ * (X1 * matN N T) * X1⁻¹ := by
          simp only [← Matrix.mul_assoc, i1, Matrix.one_mul]
      _ = X1⁻¹ * C := by
          rw [e1]; simp only [Matrix.mul_assoc, i2, Matrix.mul_one]
  refine ⟨X1⁻¹ * X2, ?_, ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det]
    exact ((Matrix.isUnit_nonsing_inv_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr u1))).mul
      ((Matrix.isUnit_iff_isUnit_det _).mpr u2)
  · rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← e2, ← Matrix.mul_assoc]

private lemma key_conj (N : ℕ) [NeZero N] (s f : ℤ) (T T' : Mat2)
    (htr : T 0 0 + T 1 1 = T' 0 0 + T' 1 1) (hdet : T.det = T'.det) (h : Cyc N T)
    (h' : Cyc N T') :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (s • (1 : Mat2) + f • T) * P = P * matN N (s • (1 : Mat2) + f • T') := by
  obtain ⟨P, hP, hPT⟩ := conj_of_cyc N T T' htr hdet h h'
  refine ⟨P, hP, ?_⟩
  have e : ∀ T : Mat2, matN N (s • (1 : Mat2) + f • T) =
      (s : ZMod N) • (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) + (f : ZMod N) • matN N T := by
    intro T; ext i j
    simp only [matN, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> simp
  rw [e, e]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hPT, one_mul, mul_one]

/-- If `matN N A * P = P * matN N B` for a matrix `P` over `ZMod N` with unit determinant, then
`fixPlus N A = fixPlus N B`. -/
theorem fixPlus_eq_Z (N : ℕ) [NeZero N] (A B : Mat2) (P : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hP : IsUnit P.det) (h : matN N A * P = P * matN N B) : fixPlus N A = fixPlus N B :=
  (card_fix_eq N _ _ P hP h).1

/-- If `matN N A * P = P * matN N B` for a matrix `P` over `ZMod N` with unit determinant, then
`fixN N A = fixN N B`. -/
theorem fixN_eq_Z (N : ℕ) [NeZero N] (A B : Mat2) (P : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hP : IsUnit P.det) (h : matN N A * P = P * matN N B) : fixN N A = fixN N B := by
  unfold fixN
  simp only [rowAct]
  have h2 := (card_fix_eq N _ _ P hP h).2
  congr 1

/-- If `A P ≡ P B` modulo `N` for an integer matrix `P` whose determinant is a unit modulo `N`,
then `fixPlus N A = fixPlus N B`. -/
theorem fixPlus_eq_of_conj (N : ℕ) [NeZero N] (A B P : Mat2) (hP : IsUnit (matN N P).det)
    (h : matN N A * matN N P = matN N P * matN N B) : fixPlus N A = fixPlus N B :=
  fixPlus_eq_Z N A B _ hP h

/-- If `A P ≡ P B` modulo `N` for an integer matrix `P` whose determinant is a unit modulo `N`,
then `fixN N A = fixN N B`. -/
theorem fixN_eq_of_conj (N : ℕ) [NeZero N] (A B P : Mat2) (hP : IsUnit (matN N P).det)
    (h : matN N A * matN N P = matN N P * matN N B) : fixN N A = fixN N B :=
  fixN_eq_Z N A B _ hP h

private lemma sq_mod_four (t : ℤ) :
    (t % 2 = 0 ∧ t ^ 2 % 4 = 0) ∨ (t % 2 = 1 ∧ t ^ 2 % 4 = 1) := by
  rcases Int.emod_two_eq_zero_or_one t with h | h
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
    left; refine ⟨h, ?_⟩
    have : t ^ 2 = 4 * k ^ 2 := by rw [hk]; ring
    omega
  · obtain ⟨k, hk⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
    right; refine ⟨h, ?_⟩
    have : t ^ 2 = 4 * (k ^ 2 + k) + 1 := by rw [hk]; ring
    omega

private lemma formMat_eq (t a b c s : ℤ) (h : t - b = 2 * s) :
    formMat t a b c = !![s, -c; a, s + b] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [formMat] <;> omega

private lemma principal_data (X : ℤ) (hX : X % 4 = 0 ∨ X % 4 = 3) :
    (X % 2 = 0 ∨ X % 2 = 1) ∧ 4 * ((X + X % 2) / 4) = X + X % 2 := by omega

private lemma ordMat_eq (t : ℤ) (q : ℕ) (f X s₀ : ℤ) (hf : 0 < f)
    (hX : 4 * (q : ℤ) - t ^ 2 = f ^ 2 * X) (h : t - f * (X % 2) = 2 * s₀) :
    ordMat t q f = !![s₀, -(f * ((X + X % 2) / 4)); f, s₀ + f * (X % 2)] := by
  have : (4 * (q : ℤ) - t ^ 2) / f ^ 2 = X := by
    rw [hX]; exact Int.mul_ediv_cancel_left _ (by positivity)
  unfold ordMat
  simp only [this]
  exact formMat_eq _ _ _ _ _ h

private lemma parity_t (t f X : ℤ) (q : ℕ) (hX : 4 * (q : ℤ) - t ^ 2 = f ^ 2 * X)
    (hm : X % 4 = 0 ∨ X % 4 = 3) : (t - f * (X % 2)) % 2 = 0 := by
  rcases sq_mod_four f with ⟨hf2, hf4⟩ | ⟨hf2, hf4⟩
  · obtain ⟨m, hm'⟩ : ∃ m, f = 2 * m := ⟨f / 2, by omega⟩
    have h1 : t ^ 2 + 4 * (m ^ 2 * X) = 4 * q := by rw [hm'] at hX; linarith
    have h2 : f * (X % 2) = 2 * (m * (X % 2)) := by rw [hm']; ring
    rcases sq_mod_four t with ⟨ht2, ht4⟩ | ⟨ht2, ht4⟩ <;> omega
  · obtain ⟨m, hm'⟩ : ∃ m, f = 2 * m + 1 := ⟨f / 2, by omega⟩
    have h1 : t ^ 2 + X + 4 * ((m ^ 2 + m) * X) = 4 * q := by rw [hm'] at hX; linarith
    have hx2 : X % 2 = 0 ∨ X % 2 = 1 := by omega
    rcases sq_mod_four t with ⟨ht2, ht4⟩ | ⟨ht2, ht4⟩ <;> rcases hx2 with h | h <;>
      simp only [h] <;> omega

private lemma cyc_of_entry (N : ℕ) (T : Mat2) (h : IsCoprime (T 1 0) (N : ℤ)) : Cyc N T :=
  ⟨0, 1, by simpa using h.neg_left⟩

private lemma sf_apply (s f : ℤ) (T : Mat2) (i j : Fin 2) :
    (s • (1 : Mat2) + f • T) i j = (if i = j then s else 0) + f * T i j := by
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The matrices `s₀ + f T` and `s₀ + f T'`, with `T = [[k, -c'], [a', b' + k]]` for a primitive
`[a', b', c']` and `T' = [[0, -c₀], [1, b₀]]` of the same trace and determinant, are conjugate
modulo `N` by a matrix with unit determinant. -/
private lemma conj_core (N : ℕ) [NeZero N] (f s₀ k a' b' c' b₀ c₀ : ℤ)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a' → (p : ℤ) ∣ b' → (p : ℤ) ∣ c' → False)
    (hk : 2 * k = b₀ - b') (hb0 : b₀ * b₀ = b₀) (hc0 : 4 * c₀ = 4 * (a' * c') - b' ^ 2 + b₀) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (!![s₀ + f * k, -(f * c'); f * a', s₀ + f * (b' + k)]) * P =
        P * matN N (!![s₀, -(f * c₀); f, s₀ + f * b₀]) := by
  have e1 : (!![s₀ + f * k, -(f * c'); f * a', s₀ + f * (b' + k)] : Mat2) =
      s₀ • (1 : Mat2) + f • !![k, -c'; a', b' + k] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  have e2 : (!![s₀, -(f * c₀); f, s₀ + f * b₀] : Mat2) =
      s₀ • (1 : Mat2) + f • !![0, -c₀; 1, b₀] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp
  rw [e1, e2]
  refine key_conj N s₀ f _ _ ?_ ?_ ?_ ?_
  · simp; linarith
  · simp [Matrix.det_fin_two]
    nlinarith
  · obtain ⟨x, y, h⟩ := exists_coprime_rep (-c') b' (-a')
      (fun p hp h1 h2 h3 => hprim p hp (by simpa using h3) h2 (by simpa using h1)) N
      (Nat.pos_of_ne_zero (NeZero.ne N))
    refine ⟨x, y, ?_⟩
    have e : (!![k, -c'; a', b' + k] : Mat2) 0 1 * x ^ 2 +
        ((!![k, -c'; a', b' + k] : Mat2) 1 1 - (!![k, -c'; a', b' + k] : Mat2) 0 0) * x * y -
        (!![k, -c'; a', b' + k] : Mat2) 1 0 * y ^ 2 =
        -c' * x ^ 2 + b' * x * y + -a' * y ^ 2 := by simp; ring
    rw [e]; exact h
  · exact cyc_of_entry N _ (by simpa using isCoprime_one_left)

private lemma formMat_conj_aux (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f a' b' c' : ℤ) (hf : 0 < f)
    (hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a' → (p : ℤ) ∣ b' → (p : ℤ) ∣ c' → False)
    (hD : 4 * (f * a') * (f * c') - (f * b') ^ 2 = 4 * (q : ℤ) - t ^ 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (formMat t (f * a') (f * b') (f * c')) * P = P * matN N (ordMat t q f) := by
  have hX : 4 * (q : ℤ) - t ^ 2 = f ^ 2 * (4 * (a' * c') - b' ^ 2) := by rw [← hD]; ring
  generalize hXd : 4 * (a' * c') - b' ^ 2 = X at hX
  have hXm : X % 4 = 0 ∨ X % 4 = 3 := by
    rcases sq_mod_four b' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨hb0, hc0⟩ := principal_data X hXm
  have hpar := parity_t t f X q hX hXm
  have hb' : b' % 2 = X % 2 := by
    rcases sq_mod_four b' with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  generalize hb₀ : X % 2 = b₀ at *
  generalize hc₀ : (X + b₀) / 4 = c₀ at *
  obtain ⟨k, hk⟩ : ∃ k, 2 * k = b₀ - b' := ⟨(b₀ - b') / 2, by omega⟩
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, t - f * b₀ = 2 * s₀ := ⟨(t - f * b₀) / 2, by
    have : (t - f * b₀) % 2 = 0 := hpar
    omega⟩
  have hA : formMat t (f * a') (f * b') (f * c') =
      !![s₀ + f * k, -(f * c'); f * a', s₀ + f * (b' + k)] := by
    rw [formMat_eq _ _ _ _ (s₀ + f * k) (by linear_combination hs₀ - f * hk)]
    rw [show s₀ + f * k + f * b' = s₀ + f * (b' + k) by ring]
  rw [hA, ordMat_eq t q f X s₀ hf hX (by rw [hb₀]; exact hs₀), hb₀, hc₀]
  refine conj_core N f s₀ k a' b' c' b₀ c₀ hprim hk ?_ ?_
  · rcases hb0 with h | h <;> simp [h]
  · omega

/-- If `4ac - b² = 4q - t² > 0`, then `matN N (formMat t a b c)` is conjugate, by a matrix over
`ZMod N` with unit determinant, to `matN N (ordMat t q f)`, where `f = formGcd a b c` is the
content of `[a, b, c]`. -/
theorem formMat_conj (N : ℕ) [NeZero N] (t a b c : ℤ) (q : ℕ)
    (hD : 4 * a * c - b ^ 2 = 4 * (q : ℤ) - t ^ 2) (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (formMat t a b c) * P = P * matN N (ordMat t q (formGcd a b c)) := by
  obtain ⟨⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩⟩ := formGcd_dvd a b c
  have hf : 0 < formGcd a b c := by
    have h0 : 0 ≤ formGcd a b c := by unfold formGcd; positivity
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at ha hb hc
      subst ha hb hc
      simp at hD
      omega
  have hg := formGcd_mul (formGcd a b c) a' b' c' hf
  rw [← ha, ← hb, ← hc] at hg
  generalize formGcd a b c = f at *
  have hprim1 : formGcd a' b' c' = 1 := by
    have : f * formGcd a' b' c' = f * 1 := by rw [← hg, mul_one]
    exact mul_left_cancel₀ hf.ne' this
  have hprim : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a' → (p : ℤ) ∣ b' → (p : ℤ) ∣ c' → False := by
    intro p hp h1 h2 h3
    have h4 : (p : ℤ) ∣ (Int.gcd a' b' : ℤ) := Int.dvd_coe_gcd h1 h2
    have h5 : (p : ℤ) ∣ (Int.gcd (Int.gcd a' b') c' : ℤ) := Int.dvd_coe_gcd h4 h3
    have h6 := (formGcd_eq_one_iff a' b' c').2 hprim1
    rw [h6] at h5
    exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (by simpa using h5)
  subst ha hb hc
  exact formMat_conj_aux N t q f a' b' c' hf hprim hD

/-- If `4ac - b² = 4q - t² > 0`, then `fixPlus N (formMat t a b c) = fixPlus N (ordMat t q f)`,
where `f = formGcd a b c` is the content of `[a, b, c]`. -/
theorem fixPlus_formMat (N : ℕ) [NeZero N] (t a b c : ℤ) (q : ℕ)
    (hD : 4 * a * c - b ^ 2 = 4 * (q : ℤ) - t ^ 2) (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    fixPlus N (formMat t a b c) = fixPlus N (ordMat t q (formGcd a b c)) := by
  obtain ⟨P, hP, h⟩ := formMat_conj N t a b c q hD hpos
  exact fixPlus_eq_Z N _ _ P hP h

/-- If `4ac - b² = 4q - t² > 0`, then `fixN N (formMat t a b c) = fixN N (ordMat t q f)`, where
`f = formGcd a b c` is the content of `[a, b, c]`. -/
theorem fixN_formMat (N : ℕ) [NeZero N] (t a b c : ℤ) (q : ℕ)
    (hD : 4 * a * c - b ^ 2 = 4 * (q : ℤ) - t ^ 2) (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    fixN N (formMat t a b c) = fixN N (ordMat t q (formGcd a b c)) := by
  obtain ⟨P, hP, h⟩ := formMat_conj N t a b c q hD hpos
  exact fixN_eq_Z N _ _ P hP h

private lemma u_sq_data (u X' : ℤ) (hm : X' % 4 = 0 ∨ X' % 4 = 3) :
    ((u ^ 2 * X') % 4 = 0 ∨ (u ^ 2 * X') % 4 = 3) ∧ (u * (X' % 2) - (u ^ 2 * X') % 2) % 2 = 0 := by
  rcases sq_mod_four u with ⟨hu2, hu4⟩ | ⟨hu2, hu4⟩
  · obtain ⟨j, hj⟩ : ∃ j, u ^ 2 = 4 * j := ⟨u ^ 2 / 4, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, u = 2 * w := ⟨u / 2, by omega⟩
    have e1 : u ^ 2 * X' = 4 * (j * X') := by rw [hj]; ring
    have e2 : u * (X' % 2) = 2 * (w * (X' % 2)) := by rw [hw]; ring
    omega
  · obtain ⟨j, hj⟩ : ∃ j, u ^ 2 = 4 * j + 1 := ⟨u ^ 2 / 4, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, u = 2 * w + 1 := ⟨u / 2, by omega⟩
    have e1 : u ^ 2 * X' = 4 * (j * X') + X' := by rw [hj]; ring
    have e2 : u * (X' % 2) = 2 * (w * (X' % 2)) + X' % 2 := by rw [hw]; ring
    omega

/-- For `f, u > 0` with `u` prime to `N`, `(u f)² ∣ 4q - t²` and `(4q - t²) / (u f)² ≡ 0` or
`3 mod 4`, `matN N (ordMat t q f)` is conjugate, by a matrix over `ZMod N` with unit determinant,
to `matN N (ordMat t q (u f))`. -/
theorem ordMat_mul_conj (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f u : ℤ) (hf : 0 < f)
    (hu : 0 < u) (hcop : IsCoprime u (N : ℤ))
    (hdvd : (u * f) ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 0 ∨
      ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 3) :
    ∃ P : Matrix (Fin 2) (Fin 2) (ZMod N), IsUnit P.det ∧
      matN N (ordMat t q f) * P = P * matN N (ordMat t q (u * f)) := by
  obtain ⟨X', hX'⟩ := hdvd
  have hdiv : (4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2 = X' := by
    rw [hX']; exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [hdiv] at hmod
  obtain ⟨hXm, hpar2⟩ := u_sq_data u X' hmod
  have hX : 4 * (q : ℤ) - t ^ 2 = f ^ 2 * (u ^ 2 * X') := by rw [hX']; ring
  have hpf := parity_t t f (u ^ 2 * X') q hX hXm
  have hpuf := parity_t t (u * f) X' q hX' hmod
  obtain ⟨sf, hsf⟩ : ∃ s, t - f * ((u ^ 2 * X') % 2) = 2 * s :=
    ⟨(t - f * ((u ^ 2 * X') % 2)) / 2, by omega⟩
  obtain ⟨s', hs'⟩ : ∃ s, t - (u * f) * (X' % 2) = 2 * s :=
    ⟨(t - (u * f) * (X' % 2)) / 2, by omega⟩
  have eF := ordMat_eq t q f (u ^ 2 * X') sf hf hX hsf
  have eU := ordMat_eq t q (u * f) X' s' (by positivity) hX' hs'
  obtain ⟨hb01, hc4⟩ := principal_data _ hXm
  obtain ⟨hb01', hc4'⟩ := principal_data _ hmod
  obtain ⟨m, hm⟩ : ∃ m, 2 * m = u * (X' % 2) - (u ^ 2 * X') % 2 := ⟨(u * (X' % 2) - (u ^ 2 * X') % 2) / 2, by omega⟩
  rw [eF, eU]
  generalize hb : (u ^ 2 * X') % 2 = b at *
  generalize hb' : X' % 2 = b' at *
  generalize hc : (u ^ 2 * X' + b) / 4 = c at *
  generalize hc' : (X' + b') / 4 = c' at *
  have hsf' : sf = s' + f * m := by
    have : 2 * sf = 2 * (s' + f * m) := by linear_combination -hsf + hs' - f * hm
    omega
  subst hsf'
  have e1 : (!![s' + f * m, -(f * c); f, s' + f * m + f * b] : Mat2) =
      s' • (1 : Mat2) + f • !![m, -c; 1, b + m] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  have e2 : (!![s', -(u * f * c'); u * f, s' + u * f * b'] : Mat2) =
      s' • (1 : Mat2) + f • !![0, -(u * c'); u, u * b'] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [e1, e2]
  refine key_conj N s' f _ _ ?_ ?_ ?_ ?_
  · simp; linarith
  · simp [Matrix.det_fin_two]
    have h1 : b * b = b := by rcases hb01 with h | h <;> simp [h]
    have h2 : b' * b' = b' := by rcases hb01' with h | h <;> simp [h]
    have key : m * (b + m) + c = u ^ 2 * c' := by
      have : 4 * (m * (b + m) + c) = 4 * (u ^ 2 * c') := by
        linear_combination hc4 - u ^ 2 * hc4' + (2 * m + b + u * b') * hm - h1 + u ^ 2 * h2
      linarith
    linear_combination key
  · exact cyc_of_entry N _ (by simpa using isCoprime_one_left)
  · exact cyc_of_entry N _ (by simpa using hcop)

/-- For `f, u > 0` with `u` prime to `N`, `t² < 4q`, `(u f)² ∣ 4q - t²` and
`(4q - t²) / (u f)² ≡ 0` or `3 mod 4`,
`fixPlus N (ordMat t q (u f)) = fixPlus N (ordMat t q f)`. -/
theorem fixPlus_ordMat_mul (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f u : ℤ) (hf : 0 < f) (hu : 0 < u)
    (hcop : IsCoprime u (N : ℤ)) (hpos : 0 < 4 * (q : ℤ) - t ^ 2)
    (hdvd : (u * f) ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 0 ∨
      ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 3) :
    fixPlus N (ordMat t q (u * f)) = fixPlus N (ordMat t q f) := by
  obtain ⟨P, hP, h⟩ := ordMat_mul_conj N t q f u hf hu hcop hdvd hmod
  exact (fixPlus_eq_Z N _ _ P hP h).symm

/-- For `f, u > 0` with `u` prime to `N`, `t² < 4q`, `(u f)² ∣ 4q - t²` and
`(4q - t²) / (u f)² ≡ 0` or `3 mod 4`, `fixN N (ordMat t q (u f)) = fixN N (ordMat t q f)`. -/
theorem fixN_ordMat_mul (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f u : ℤ) (hf : 0 < f) (hu : 0 < u)
    (hcop : IsCoprime u (N : ℤ)) (hpos : 0 < 4 * (q : ℤ) - t ^ 2)
    (hdvd : (u * f) ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 0 ∨
      ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 3) :
    fixN N (ordMat t q (u * f)) = fixN N (ordMat t q f) := by
  obtain ⟨P, hP, h⟩ := ordMat_mul_conj N t q f u hf hu hcop hdvd hmod
  exact (fixN_eq_Z N _ _ P hP h).symm

private lemma rowAct_neg (N : ℕ) (u : PVec N) (M : Mat2) : rowAct N u (-M) = -rowAct N u M := by
  have : matN N (-M) = -matN N M := by ext i j; simp [matN]
  simp [rowAct, this, Matrix.vecMul_neg]

private lemma even_card_neg (N : ℕ) [NeZero N] (S : Finset (PVec N)) (hS : ∀ v ∈ S, -v ∈ S)
    (hne : ∀ v ∈ S, -v ≠ v) : 2 ∣ S.card := by
  have h : ∑ x ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun v _ => -v) (fun a _ => by decide) (fun a ha _ => hne a ha) hS
      (fun a _ => neg_neg a)
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

private lemma neg_ne_self (N : ℕ) [NeZero N] (hN : 3 ≤ N) (v : PVec N) (hv : addOrderOf v = N) :
    -v ≠ v := by
  intro h
  have h2 : 2 • v = 0 := by rw [two_nsmul]; nth_rewrite 1 [← h]; exact neg_add_cancel v
  have := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hv] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

private lemma fixN_two_mul (N : ℕ) [NeZero N] (hN : 3 ≤ N) (M : Mat2) :
    fixPlus N M + fixPlus N (-M) = 2 * fixN N M := by
  set S : Finset (PVec N) :=
    {v | addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)} with hSdef
  have h1 : fixPlus N M + fixPlus N (-M) = S.card := by
    unfold fixPlus
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [hSdef, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        rowAct_neg, neg_eq_iff_eq_neg]
      tauto
    · rw [Finset.disjoint_filter]
      intro v _ ⟨hv, h1⟩ ⟨_, h2⟩
      rw [rowAct_neg, neg_eq_iff_eq_neg] at h2
      rw [h1] at h2
      exact neg_ne_self N hN v hv h2.symm
  have h2 : 2 ∣ S.card := by
    refine even_card_neg N S ?_ ?_
    · intro v hv
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨by rw [addOrderOf_neg]; exact hv.1, ?_⟩
      have : rowAct N (-v) M = -rowAct N v M := by simp [rowAct, Matrix.neg_vecMul]
      rw [this]
      rcases hv.2 with h | h
      · left; rw [h]
      · right; rw [h]
    · intro v hv
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact neg_ne_self N hN v hv.1
  have h3 : fixN N M = S.card / 2 := rfl
  omega

/-- For `N ≥ 3`, `fixN N M = (fixPlus N M + fixPlus N (-M)) / 2`. -/
theorem fixN_eq_half (N : ℕ) [NeZero N] (hN : 3 ≤ N) (M : Mat2) :
    (fixN N M : ℚ) = ((fixPlus N M : ℚ) + fixPlus N (-M)) / 2 := by
  have := fixN_two_mul N hN M
  have h : ((fixPlus N M : ℚ) + fixPlus N (-M)) = 2 * fixN N M := by exact_mod_cast this
  rw [h]; ring

/-- For `f > 0` with `t² < 4q`, `f² ∣ 4q - t²` and `(4q - t²) / f² ≡ 0` or `3 mod 4`,
`fixPlus N (-ordMat t q f) = fixPlus N (ordMat (-t) q f)`. -/
theorem fixPlus_neg_ordMat (N : ℕ) [NeZero N] (t : ℤ) (q : ℕ) (f : ℤ) (hf : 0 < f)
    (hpos : 0 < 4 * (q : ℤ) - t ^ 2) (hdvd : f ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / f ^ 2) % 4 = 0 ∨ ((4 * (q : ℤ) - t ^ 2) / f ^ 2) % 4 = 3) :
    fixPlus N (-ordMat t q f) = fixPlus N (ordMat (-t) q f) := by
  obtain ⟨X, hX⟩ := hdvd
  have hdiv : (4 * (q : ℤ) - t ^ 2) / f ^ 2 = X := by
    rw [hX]; exact Int.mul_ediv_cancel_left _ (by positivity)
  rw [hdiv] at hmod
  have hX2 : 4 * (q : ℤ) - (-t) ^ 2 = f ^ 2 * X := by rw [← hX]; ring
  have hpf := parity_t t f X q hX hmod
  obtain ⟨sf, hsf⟩ : ∃ s, t - f * (X % 2) = 2 * s := ⟨(t - f * (X % 2)) / 2, by omega⟩
  have eF := ordMat_eq t q f X sf hf hX hsf
  have eG := ordMat_eq (-t) q f X (-sf - f * (X % 2)) hf hX2 (by linarith)
  obtain ⟨hb01, hc4⟩ := principal_data _ hmod
  rw [eF, eG]
  generalize X % 2 = b at *
  generalize (X + b) / 4 = c at *
  have e1 : -(!![sf, -(f * c); f, sf + f * b] : Mat2) =
      (-sf - f * b) • (1 : Mat2) + f • !![b, c; -1, 0] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  have e2 : (!![-sf - f * b, -(f * c); f, -sf - f * b + f * b] : Mat2) =
      (-sf - f * b) • (1 : Mat2) + f • !![0, -c; 1, b] := by
    ext i j; rw [sf_apply]; fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [e1, e2]
  obtain ⟨P, hP, h⟩ := key_conj N (-sf - f * b) f !![b, c; -1, 0] !![0, -c; 1, b]
    (by simp) (by simp [Matrix.det_fin_two])
    (cyc_of_entry N _ (by simpa using isCoprime_one_left.neg_left))
    (cyc_of_entry N _ (by simpa using isCoprime_one_left))
  exact fixPlus_eq_Z N _ _ P hP h

/-- `fixPlus N M ≤ N²`. -/
theorem fixPlus_le (N : ℕ) [NeZero N] (M : Mat2) : fixPlus N M ≤ N ^ 2 := by
  classical
  unfold fixPlus
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Finset.card_univ, PVec]

/-- `fixN N M ≤ N²`. -/
theorem fixN_le (N : ℕ) [NeZero N] (M : Mat2) : fixN N M ≤ N ^ 2 := by
  classical
  unfold fixN
  refine (Nat.div_le_self _ _).trans ((Finset.card_filter_le _ _).trans ?_)
  simp [Finset.card_univ, PVec]

end RamanujanPeterssonGeneral
