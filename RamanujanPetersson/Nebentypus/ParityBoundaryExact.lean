module

public import RamanujanPetersson.Nebentypus.ParityBoundaryBound
public import RamanujanPetersson.Gamma0.Modular.Level.BoundMu

/-!
# Identities for the signed fixed-point counts

The oriented fixed-point counts `fixNDir N negative M` (the number of primitive `v` with
`v · M = v`, or with `v · M = -v` when `negative`) and the signed count `fixNParity N w M` depend
only on `M` mod `N` and are invariant under conjugation mod `N`. For the upper triangular matrices
`[[A, b], [0, D]]` they are periodic in `b`, and their means over `b` are symmetric in `A` and `D`.

## Main results

* `fixNDir_congr`, `fixNParity_congr`: the counts depend only on `M` mod `N`.
* `fixNDir_conj_mod`: the oriented counts are invariant under conjugation by a matrix invertible
  mod `N`.
* `fixNParity_shift`: `fixNParity N w [[A, B + j (A - D)], [0, D]]` does not depend on `j`.
* `sum_fixNParity_range`: `∑_{0 ≤ b < a - d} fixNParity N w (s [[a, b], [0, d]])` equals
  `(a - d) muNParity N w (s a) (s d)` when `s` is a unit mod `N` and `d ≤ a`.
* `muNParity_symm`: `muNParity N w A D = muNParity N w D A`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Finset
open RamanujanPeterssonGeneral

/-- `fixNDir N negative M` depends only on `M` mod `N`. -/
theorem fixNDir_congr (N : ℕ) [NeZero N] (negative : Bool)
    {M M' : Mat2} (h : matN N M = matN N M') :
    fixNDir N negative M = fixNDir N negative M' := by
  unfold fixNDir rowAct
  rw [h]

/-- `fixNParity N w M` depends only on `M` mod `N`. -/
theorem fixNParity_congr (N : ℕ) [NeZero N] (w : ℕ)
    {M M' : Mat2} (h : matN N M = matN N M') :
    fixNParity N w M = fixNParity N w M' := by
  unfold fixNParity fixNPos fixNNeg
  rw [fixNDir_congr N false h, fixNDir_congr N true h]

/-- If `G H = 1` and `H G = 1` over `ZMod N` and `M' ≡ H M G` mod `N`, then
`fixNDir N negative M' = fixNDir N negative M`. -/
theorem fixNDir_conj_mod (N : ℕ) [NeZero N] (negative : Bool)
    (M M' : Mat2) (G H : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hGH : G * H = 1) (hHG : H * G = 1)
    (h : matN N M' = H * matN N M * G) :
    fixNDir N negative M' = fixNDir N negative M := by
  classical
  unfold fixNDir
  refine Finset.card_nbij' (fun v => Matrix.vecMul v H)
    (fun v => Matrix.vecMul v G) ?_ ?_ (fun v _ => ?_) (fun v _ => ?_)
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowAct] at hv ⊢
    refine ⟨by
      rw [addOrderOf_vecMul_bdmu G H hGH hHG]
      exact hv.1, ?_⟩
    have hv' := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h v
      (if negative then -1 else 1)).1 (by
        simpa only [ite_smul, one_smul, neg_one_smul] using hv.2)
    simpa only [ite_smul, one_smul, neg_one_smul] using hv'
  · intro v hv
    rw [Finset.mem_coe, Finset.mem_filter] at hv
    rw [Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, rowAct] at hv ⊢
    refine ⟨by
      rw [addOrderOf_vecMul_bdmu H G hHG hGH]
      exact hv.1, ?_⟩
    have hvH : Matrix.vecMul (Matrix.vecMul v G) H = v := by
      simp [Matrix.vecMul_vecMul, hGH]
    have hv' := (vecMul_conj_iff_bdmu _ _ G H hGH hHG h
      (Matrix.vecMul v G) (if negative then -1 else 1)).2 (by
        rw [hvH]
        simpa only [ite_smul, one_smul, neg_one_smul] using hv.2)
    simpa only [ite_smul, one_smul, neg_one_smul] using hv'
  · simp [Matrix.vecMul_vecMul, hHG]
  · simp [Matrix.vecMul_vecMul, hGH]

/-- `fixNParity N w [[A, B + j (A - D)], [0, D]] = fixNParity N w [[A, B], [0, D]]`; the two
matrices are conjugate by `[[1, j], [0, 1]]`. -/
theorem fixNParity_shift (N : ℕ) [NeZero N] (w : ℕ)
    (A B D j : ℤ) :
    fixNParity N w !![A, B + j * (A - D); 0, D] =
      fixNParity N w !![A, B; 0, D] := by
  unfold fixNParity fixNPos fixNNeg
  have key : ∀ negative : Bool,
      fixNDir N negative !![A, B + j * (A - D); 0, D] =
        fixNDir N negative !![A, B; 0, D] := by
    intro negative
    refine fixNDir_conj_mod N negative _ _
      !![1, (j : ZMod N); 0, 1] !![1, -(j : ZMod N); 0, 1] ?_ ?_ ?_
    · simp [Matrix.mul_fin_two, Matrix.one_fin_two]
    · simp [Matrix.mul_fin_two, Matrix.one_fin_two]
    · rw [matN_upper_bdmu, matN_upper_bdmu]
      simp [Matrix.mul_fin_two]
      ring
  rw [key false, key true]

private theorem periodic_mul_add_complex (f : ℕ → ℂ) (L : ℕ)
    (hL : ∀ n, f (n + L) = f n) (m x : ℕ) :
    f (m * L + x) = f x := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : (m + 1) * L + x = (m * L + x) + L := by ring
    rw [this, hL, ih]

private theorem sum_range_mul_periodic_complex (f : ℕ → ℂ) (L : ℕ)
    (hL : ∀ n, f (n + L) = f n) (k : ℕ) :
    ∑ b ∈ Finset.range (k * L), f b =
      k * ∑ b ∈ Finset.range L, f b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [periodic_mul_add_complex f L hL]
    push_cast
    ring

private theorem sum_range_periodic_complex (f : ℕ → ℂ) (L N : ℕ)
    (hL : ∀ n, f (n + L) = f n)
    (hN : ∀ n, f (n + N) = f n) :
    (∑ b ∈ Finset.range L, f b) * N =
      L * ∑ b ∈ Finset.range N, f b := by
  have h1 := sum_range_mul_periodic_complex f L hL N
  have h2 := sum_range_mul_periodic_complex f N hN L
  rw [mul_comm N L] at h1
  rw [h1] at h2
  linear_combination h2

private theorem sum_range_zmod_complex (N : ℕ) [NeZero N]
    (H : ZMod N → ℂ) :
    ∑ b ∈ Finset.range N, H (b : ZMod N) = ∑ x : ZMod N, H x := by
  refine Finset.sum_nbij' (fun b => (b : ZMod N)) (fun x => x.val)
    ?_ ?_ ?_ ?_ ?_
  · intro _ _; simp
  · intro x _; simp [ZMod.val_lt]
  · intro b hb; simp at hb; simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb]
  · intro x _; simp
  · intro _ _; rfl

private theorem sum_scaled_complex (N : ℕ) [NeZero N] (s : ℕ)
    (hs : IsUnit ((s : ℕ) : ZMod N)) (F : ℤ → ℂ)
    (hF : ∀ b b' : ℤ, (b : ZMod N) = (b' : ZMod N) → F b = F b') :
    ∑ b ∈ Finset.range N, F ((s : ℤ) * b) =
      ∑ b ∈ Finset.range N, F b := by
  let G : ZMod N → ℂ := fun x => F (x.val : ℤ)
  have hG : ∀ b : ℤ, F b = G (b : ZMod N) := by
    intro b
    apply hF
    simp
  obtain ⟨u, hu⟩ := hs
  have e1 : ∀ b : ℕ,
      F ((s : ℤ) * b) = G ((u : ZMod N) * (b : ZMod N)) := by
    intro b
    rw [hG]
    simp [← hu]
  have e2 : ∀ b : ℕ, F (b : ℤ) = G (b : ZMod N) := fun b => by
    rw [hG]
    simp
  simp only [e1, e2]
  rw [sum_range_zmod_complex N (fun x => G (u * x)),
    sum_range_zmod_complex N G]
  exact Fintype.sum_equiv (Units.mulLeft u) _ _ (fun x => rfl)

/-- For `N ≥ 3`, `s` a unit mod `N` and `d ≤ a`,
`∑_{0 ≤ b < a - d} fixNParity N w (s • [[a, b], [0, d]]) = (a - d) muNParity N w (s a) (s d)`. -/
theorem sum_fixNParity_range (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w s a d : ℕ) (hs : IsUnit ((s : ℕ) : ZMod N)) (hda : d ≤ a) :
    ∑ b ∈ Finset.range (a - d),
        fixNParity N w ((s : ℤ) • !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]) =
      ((a : ℂ) - d) *
        muNParity N w ((s : ℤ) * a) ((s : ℤ) * d) := by
  set A : ℤ := (s : ℤ) * a
  set D : ℤ := (s : ℤ) * d
  let F : ℤ → ℂ := fun B => fixNParity N w !![A, B; 0, D]
  have hF : ∀ b b' : ℤ, (b : ZMod N) = (b' : ZMod N) →
      F b = F b' := by
    intro b b' h
    simp only [F]
    apply fixNParity_congr N w
    rw [matN_upper_bdmu, matN_upper_bdmu, h]
  have e : ∀ b : ℕ,
      fixNParity N w
          ((s : ℤ) • !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]) =
        F ((s : ℤ) * b) := by
    intro b
    simp only [F]
    apply fixNParity_congr N w
    simp only [A, D]
    ext i k
    fin_cases i <;> fin_cases k <;> simp
  simp only [e]
  have hperN : ∀ n : ℕ,
      F ((s : ℤ) * ((n + N : ℕ) : ℤ)) = F ((s : ℤ) * n) := by
    intro n
    apply hF
    push_cast
    simp
  have hperL : ∀ n : ℕ,
      F ((s : ℤ) * ((n + (a - d) : ℕ) : ℤ)) = F ((s : ℤ) * n) := by
    intro n
    have heq :
        (s : ℤ) * ((n + (a - d) : ℕ) : ℤ) =
          (s : ℤ) * n + 1 * (A - D) := by
      push_cast [Nat.cast_sub hda]
      simp only [A, D]
      ring
    simp only [F]
    rw [heq]
    exact fixNParity_shift N w A ((s : ℤ) * n) D 1
  have hp := sum_range_periodic_complex
    (fun n : ℕ => F ((s : ℤ) * n)) (a - d) N hperL hperN
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold muNParity
  rw [← sum_scaled_complex N s hs F hF]
  simp only [F] at hp ⊢
  rw [Nat.cast_sub hda] at hp
  field_simp
  linear_combination hp

/-- `fixNDir N negative M`, cast to `ℂ`, is the number of `v` with `addOrderOf v = N` and
`v · M = -v` if `negative`, `v · M = v` otherwise, written as a sum of indicators. -/
theorem cast_fixNDir_eq_Ecnt (N : ℕ) [NeZero N] (negative : Bool)
    (M : Mat2) :
    (fixNDir N negative M : ℂ) =
      ∑ v : PVec N,
        if addOrderOf v = N ∧
            rowAct N v M = (if negative then (-1 : ZMod N) else 1) • v
        then (1 : ℂ) else 0 := by
  classical
  unfold fixNDir
  rw [Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro v _
  cases negative <;> simp

/-- The sum `∑_{0 ≤ b < N} fixNDir N negative [[A, b], [0, D]]` is unchanged when `A` and `D` are
exchanged. -/
theorem sum_fixNDir_upper_symm (N : ℕ) [NeZero N] (negative : Bool)
    (A D : ℤ) :
    ∑ b ∈ Finset.range N,
        (fixNDir N negative !![A, (b : ℤ); 0, D] : ℂ) =
      ∑ b ∈ Finset.range N,
        (fixNDir N negative !![D, (b : ℤ); 0, A] : ℂ) := by
  let c : ZMod N := if negative then -1 else 1
  have key : ∀ A D : ℤ,
      ∑ b ∈ Finset.range N,
          (fixNDir N negative !![A, (b : ℤ); 0, D] : ℂ) =
        (Tcnt_bdmu N ((A : ZMod N) - c) ((D : ZMod N) - c) : ℂ) := by
    intro A D
    simp_rw [cast_fixNDir_eq_Ecnt]
    have hq := sum_range_Ecnt_bdmu (N := N) A D c
    have hc :
        (if negative then (-1 : ZMod N) else 1) = c := rfl
    rw [hc]
    unfold Ecnt_bdmu at hq
    have hq' := congrArg (algebraMap ℚ ℂ) hq
    simpa using hq'
  rw [key A D, key D A, Tcnt_symm_bdmu]

/-- For `N ≥ 3`, `muNParity N w A D = muNParity N w D A`. -/
theorem muNParity_symm (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w : ℕ) (A D : ℤ) :
    muNParity N w A D = muNParity N w D A := by
  unfold muNParity fixNParity
  congr 1
  rw [← Finset.sum_div, ← Finset.sum_div]
  congr 1
  simp only [fixNPos, fixNNeg, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_fixNDir_upper_symm N false A D,
    sum_fixNDir_upper_symm N true A D]

end RamanujanPeterssonNebentypus
