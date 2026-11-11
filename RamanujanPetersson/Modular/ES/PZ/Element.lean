module

public import RamanujanPetersson.Modular.ES.PZ.Identities
public import RamanujanPetersson.Modular.ES.PZ.Fold

/-!
# The element `T̃_n` and its support

The Popa–Zagier element `T̃_n ∈ ℚ[M₂(ℤ)]` is the part of determinant `n` of `T₁ - T₂ - T₃ - T₄`,
whose coefficient function `pzFun` has finite support at each determinant `n ≥ 1`.

## Main definitions

* `pzElem`: the element `T̃_n`.

## Main results

* `pzFun_support_finite`: the support of `pzFun` at determinant `n` is finite.
* `pzElem_supported`: `T̃_n` is supported on matrices of determinant `n`.
* `hcFun_pzElem`: the coefficients of `T̃_n` modulo `±1`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

/-- The restriction of `pzFun` to the matrices of determinant `n ≥ 1` has finite support
(Popa–Zagier, Lemma 5(a)). -/
theorem pzFun_support_finite (n : ℕ) (hn : 1 ≤ n) :
    (Function.support fun M : Mat2 => if M.det = (n : ℤ) then pzFun M else 0).Finite := by
  have hfin : (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-(n : ℤ)) n).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  refine hfin.subset ?_
  intro (M : Mat2) hM
  have hM' : (if M.det = (n : ℤ) then pzFun M else 0) ≠ 0 := hM
  rw [Ne, ite_eq_right_iff, not_forall] at hM'
  obtain ⟨hd, hne⟩ := hM'
  intro i _ j _
  have := pzFun_bound hn hd hne i j
  rw [abs_le] at this
  exact this

/-- The Popa–Zagier element `T̃_n`: the part of `T₁ - T₂ - T₃ - T₄` of determinant `n`. -/
def pzElem (n : ℕ) (hn : 1 ≤ n) : HeckeAlg :=
  MonoidAlgebra.ofCoeff
    (Finsupp.ofSupportFinite (fun M : Mat2 => if M.det = (n : ℤ) then pzFun M else 0)
      (pzFun_support_finite n hn))

/-- The coefficient of `T̃_n` at `M` is `pzFun M` if `det M = n` and `0` otherwise. -/
theorem coeff_pzElem (n : ℕ) (hn : 1 ≤ n) (M : Mat2) :
    (pzElem n hn).coeff M = if M.det = (n : ℤ) then pzFun M else 0 := by
  simp [pzElem, Finsupp.ofSupportFinite_coe]

/-- `T̃_n` is supported on matrices of determinant `n`. -/
theorem pzElem_supported (n : ℕ) (hn : 1 ≤ n) : SupportedDet n (pzElem n hn) := by
  intro M hM
  rw [Finsupp.mem_support_iff, coeff_pzElem] at hM
  by_contra h
  exact hM (ite_eq_right h)

/-- The coefficient of `±M` in `T̃_n` modulo `±1` is `pzHat pzFun M` if `det M = n` and `0`
otherwise. -/
theorem hcFun_pzElem (n : ℕ) (hn : 1 ≤ n) (M : Mat2) :
    hcFun (pzElem n hn) M = if M.det = (n : ℤ) then pzHat pzFun M else 0 := by
  have hdet : (-M).det = M.det := by simp [Matrix.det_neg]
  simp only [hcFun, pzHat, coeff_pzElem, hdet]
  split_ifs <;> simp

end RamanujanPetersson
