module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs

/-!
# Conjugation invariance of `fixN` and sums of periodic functions

The count `fixN N M` depends only on `M` mod `N`, and `fixN N M' = fixN N M` whenever `M' ≡ H M G`
(mod `N`) for matrices `G`, `H` over `ZMod N` with `G H = H G = 1`. Conjugating an upper triangular
matrix by `[[1, j], [0, 1]]` gives `fixN N [[A, B + j (A - D)], [0, D]] = fixN N [[A, B], [0, D]]`.
A function `f` on `ℕ` with periods `L` and `N` satisfies `(∑_{b < L} f b) N = L ∑_{b < N} f b`; if
`s` is a unit mod `N` and `F : ℤ → ℚ` depends only on its argument mod `N`, then
`∑_{b < N} F (s b) = ∑_{b < N} F b`.

## Main results

* `fixN_conj_bdmu`: `fixN N M' = fixN N M` when `M' ≡ H M G` (mod `N`) with `G H = H G = 1`.
* `fixN_shift_bdmu`: `fixN N [[A, B + j (A - D)], [0, D]] = fixN N [[A, B], [0, D]]`.
* `sum_range_periodic_bdmu`: `(∑_{b < L} f b) N = L ∑_{b < N} f b` if `f` has periods `L`, `N`.
* `sum_scaled_bdmu`: `∑_{b < N} F (s b) = ∑_{b < N} F b` for `s` a unit mod `N` and `F` depending
  only on its argument mod `N`.
* `fixN_le_bdmu`: `fixN N M ≤ N²`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- The count `fixN N M` depends only on `M` mod `N`. -/
theorem fixN_congr_bdmu (N : ℕ) [NeZero N] {M M' : Mat2} (h : matN N M = matN N M') :
    fixN N M = fixN N M' := by
  unfold fixN rowAct
  rw [h]

/-- If `G H = H G = 1` and `K' = H K G` over `ZMod N`, then `v K' = c v` if and only if
`(v H) K = c (v H)`. -/
theorem vecMul_conj_iff_bdmu {N : ℕ} (K K' G H : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hGH : G * H = 1) (hHG : H * G = 1) (hK : K' = H * K * G) (v : PVec N) (c : ZMod N) :
    Matrix.vecMul v K' = c • v ↔
      Matrix.vecMul (Matrix.vecMul v H) K = c • Matrix.vecMul v H := by
  constructor
  · intro h
    have := congrArg (fun u => Matrix.vecMul u H) h
    simp only [Matrix.vecMul_vecMul, Matrix.smul_vecMul, hK] at this
    rw [Matrix.vecMul_vecMul]
    have e : H * K * G * H = H * K := by rw [Matrix.mul_assoc _ G H, hGH, Matrix.mul_one]
    rwa [e] at this
  · intro h
    have := congrArg (fun u => Matrix.vecMul u G) h
    simp only [Matrix.vecMul_vecMul, Matrix.smul_vecMul, hHG, Matrix.vecMul_one] at this
    rw [hK]
    exact this

/-- If `G H = H G = 1` over `ZMod N`, then `addOrderOf (v H) = addOrderOf v`. -/
theorem addOrderOf_vecMul_bdmu {N : ℕ} (G H : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hGH : G * H = 1) (hHG : H * G = 1) (v : PVec N) :
    addOrderOf (Matrix.vecMul v H) = addOrderOf v := by
  let f : PVec N →+ PVec N :=
    { toFun := fun u => Matrix.vecMul u H
      map_zero' := by simp
      map_add' := fun a b => by simp [Matrix.add_vecMul] }
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg (fun u => Matrix.vecMul u G) hab
    simpa [f, Matrix.vecMul_vecMul, hHG] using this
  exact addOrderOf_injective f hf v

/-- If `G H = H G = 1` over `ZMod N` and `M' ≡ H M G` (mod `N`), then `fixN N M' = fixN N M`. -/
theorem fixN_conj_bdmu (N : ℕ) [NeZero N] (M M' : Mat2) (G H : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hGH : G * H = 1) (hHG : H * G = 1) (h : matN N M' = H * matN N M * G) :
    fixN N M' = fixN N M := by
  unfold fixN
  congr 1
  refine Finset.card_nbij' (fun v => Matrix.vecMul v H) (fun v => Matrix.vecMul v G) ?_ ?_
    (fun v _ => ?_) (fun v _ => ?_)
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowAct] at hv ⊢
    refine ⟨by rw [addOrderOf_vecMul_bdmu G H hGH hHG]; exact hv.1, ?_⟩
    rcases hv.2 with h1 | h1
    · left
      have := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h v 1).1 (by simpa using h1)
      simpa using this
    · right
      have := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h v (-1)).1 (by simpa using h1)
      simpa using this
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowAct] at hv ⊢
    refine ⟨by rw [addOrderOf_vecMul_bdmu H G hHG hGH]; exact hv.1, ?_⟩
    have hvH : Matrix.vecMul (Matrix.vecMul v G) H = v := by
      simp [Matrix.vecMul_vecMul, hGH]
    rcases hv.2 with h1 | h1
    · left
      have := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h (Matrix.vecMul v G) 1).2
        (by rw [hvH]; simpa using h1)
      simpa using this
    · right
      have := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h (Matrix.vecMul v G) (-1)).2
        (by rw [hvH]; simpa using h1)
      simpa using this
  · simp [Matrix.vecMul_vecMul, hHG]
  · simp [Matrix.vecMul_vecMul, hGH]

/-- `matN N [[A, B], [0, D]]` is the matrix `[[A, B], [0, D]]` with entries cast to `ZMod N`. -/
theorem matN_upper_bdmu (N : ℕ) (A B D : ℤ) :
    matN N !![A, B; 0, D] = !![(A : ZMod N), (B : ZMod N); 0, (D : ZMod N)] := by
  ext i k; fin_cases i <;> fin_cases k <;> simp [matN]

/-- `fixN N [[A, B + j (A - D)], [0, D]] = fixN N [[A, B], [0, D]]`: the two matrices are conjugate
by `[[1, j], [0, 1]]`. -/
theorem fixN_shift_bdmu (N : ℕ) [NeZero N] (A B D j : ℤ) :
    fixN N !![A, B + j * (A - D); 0, D] = fixN N !![A, B; 0, D] := by
  refine fixN_conj_bdmu N _ _ !![1, (j : ZMod N); 0, 1] !![1, -(j : ZMod N); 0, 1] ?_ ?_ ?_
  · simp [Matrix.mul_fin_two, Matrix.one_fin_two]
  · simp [Matrix.mul_fin_two, Matrix.one_fin_two]
  · rw [matN_upper_bdmu, matN_upper_bdmu]
    simp [Matrix.mul_fin_two]
    ring

/-- If `f : ℕ → ℚ` has period `L`, then `f (m L + x) = f x`. -/
theorem periodic_mul_add_bdmu (f : ℕ → ℚ) (L : ℕ) (hL : ∀ n, f (n + L) = f n) (m x : ℕ) :
    f (m * L + x) = f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : (m + 1) * L + x = (m * L + x) + L := by ring
    rw [this, hL, ih]

/-- If `f : ℕ → ℚ` has period `L`, then `∑_{b < k L} f b = k ∑_{b < L} f b`. -/
theorem sum_range_mul_periodic_bdmu (f : ℕ → ℚ) (L : ℕ) (hL : ∀ n, f (n + L) = f n) (k : ℕ) :
    ∑ b ∈ Finset.range (k * L), f b = k * ∑ b ∈ Finset.range L, f b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [periodic_mul_add_bdmu f L hL]; push_cast; ring

/-- If `f : ℕ → ℚ` has periods `L` and `N`, then `(∑_{b < L} f b) N = L ∑_{b < N} f b`. -/
theorem sum_range_periodic_bdmu (f : ℕ → ℚ) (L N : ℕ) (hL : ∀ n, f (n + L) = f n)
    (hN : ∀ n, f (n + N) = f n) :
    (∑ b ∈ Finset.range L, f b) * N = L * ∑ b ∈ Finset.range N, f b := by
  have h1 := sum_range_mul_periodic_bdmu f L hL N
  have h2 := sum_range_mul_periodic_bdmu f N hN L
  rw [mul_comm N L] at h1
  rw [h1] at h2
  linarith

/-- `∑_{b < N} H (b : ZMod N) = ∑_{x : ZMod N} H x`. -/
theorem sum_range_zmod_bdmu (N : ℕ) [NeZero N] (H : ZMod N → ℚ) :
    ∑ b ∈ Finset.range N, H (b : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_nbij' (fun b => (b : ZMod N)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro b hb; simp at hb; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  · intro x _; simp
  · intro _ _; rfl

/-- If `s` is a unit mod `N` and `F : ℤ → ℚ` depends only on its argument mod `N`, then
`∑_{b < N} F (s b) = ∑_{b < N} F b`. -/
theorem sum_scaled_bdmu (N : ℕ) [NeZero N] (s : ℕ) (hs : IsUnit ((s : ℕ) : ZMod N)) (F : ℤ → ℚ)
    (hF : ∀ b b' : ℤ, (b : ZMod N) = (b' : ZMod N) → F b = F b') :
    ∑ b ∈ Finset.range N, F ((s : ℤ) * b) = ∑ b ∈ Finset.range N, F b := by
  let G : ZMod N → ℚ := fun x => F (x.val : ℤ)
  have hG : ∀ b : ℤ, F b = G (b : ZMod N) := by
    intro b; apply hF; simp
  obtain ⟨u, hu⟩ := hs
  have e1 : ∀ b : ℕ, F ((s : ℤ) * b) = G ((u : ZMod N) * (b : ZMod N)) := by
    intro b; rw [hG]; simp [← hu]
  have e2 : ∀ b : ℕ, F (b : ℤ) = G (b : ZMod N) := fun b => by rw [hG]; simp
  simp only [e1, e2]
  rw [sum_range_zmod_bdmu N (fun x => G (u * x)), sum_range_zmod_bdmu N G]
  exact Fintype.sum_equiv (Units.mulLeft u) _ _ (fun x => rfl)

/-- `fixN N (s • [[a, b], [0, d]]) = fixN N [[s a, s b], [0, s d]]`. -/
theorem fixN_upper_smul_bdmu (N : ℕ) [NeZero N] (s a b d : ℤ) :
    fixN N (s • !![a, b; 0, d]) = fixN N !![s * a, s * b; 0, s * d] := by
  congr 1
  ext i k; fin_cases i <;> fin_cases k <;> simp

/-- `fixN N M ≤ N²`. -/
theorem fixN_le_bdmu (N : ℕ) [NeZero N] (M : Mat2) : fixN N M ≤ N ^ 2 := by
  unfold fixN
  refine (Nat.div_le_self _ _).trans ?_
  calc _ ≤ (Finset.univ : Finset (PVec N)).card := Finset.card_filter_le _ _
    _ = N ^ 2 := by simp

end RamanujanPeterssonGeneral
