module

public import RamanujanPetersson.Geometric.SymPow.Props
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The characteristic polynomial of `c • symPowMatrix k A` over `ℂ`

If `charpoly A = (X - α)(X - β)` for `A ∈ M₂(ℂ)`, then
`charpoly (c • symPowMatrix k A) = ∏_{i ≤ k} (X - c αⁱ β^(k-i))`: conjugating `A` to a lower
triangular matrix makes `symPowMatrix k A` upper triangular with diagonal entries `αⁱ β^(k-i)`.

## Main definitions

* `symPowHom R k`: `symPowMatrix k` as a monoid homomorphism.

## Main results

* `charpoly_smul_symPow`: `charpoly (c • symPowMatrix k A) = ∏_{i ≤ k} (X - c αⁱ β^(k-i))`.
-/

@[expose] public noncomputable section

open Matrix Polynomial

namespace RamanujanPetersson

namespace SymPow

/-- `symPowMatrix k` as a monoid homomorphism `M₂(R) →* M_{k+1}(R)`. -/
def symPowHom (R : Type*) [CommRing R] (k : ℕ) :
    Matrix (Fin 2) (Fin 2) R →* Matrix (Fin (k + 1)) (Fin (k + 1)) R where
  toFun := symPowMatrix k
  map_one' := symPowMatrix_one k
  map_mul' := symPowMatrix_mul k

/-- Every complex `2 × 2` matrix is conjugate to a lower triangular one. -/
lemma exists_lower_conj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ U : (Matrix (Fin 2) (Fin 2) ℂ)ˣ,
      (((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) * A *
        (U : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 := by
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (Matrix.toLin' A)
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hAv : A *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  have hv0 : v ≠ 0 := hv.2
  obtain ⟨P, hPdet, hPv⟩ : ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P.det ∧ ∀ i, P i 1 = v i := by
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1; apply hv0; funext i; fin_cases i <;> simp [h0, h1]
      refine ⟨!![1, v 0; 0, v 1], ?_, ?_⟩
      · simpa [Matrix.det_fin_two] using h1
      · intro i; fin_cases i <;> simp
    · refine ⟨!![0, v 0; 1, v 1], ?_, ?_⟩
      · simpa [Matrix.det_fin_two] using h0
      · intro i; fin_cases i <;> simp
  obtain ⟨U, hU⟩ := (Matrix.isUnit_iff_isUnit_det P).2 hPdet
  refine ⟨U, ?_⟩
  have hAP : ∀ i, (A * (U : Matrix (Fin 2) (Fin 2) ℂ)) i 1 = μ * v i := by
    intro i
    rw [hU, Matrix.mul_apply]
    have := congrFun hAv i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => by rw [hPv]
  have h1 : (((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) *
      (U : Matrix (Fin 2) (Fin 2) ℂ)) 0 1 = 0 := by simp
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [hAP]
  rw [Matrix.mul_apply] at h1
  rw [hU] at h1
  simp only [hPv] at h1
  calc _ = μ * ∑ j, ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) 0 j * v j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = 0 := by rw [h1, mul_zero]


/-- For a lower triangular `B ∈ M₂(ℂ)`, `charpoly B = (X - B₀₀)(X - B₁₁)`. -/
lemma charpoly_fin_two_lower (B : Matrix (Fin 2) (Fin 2) ℂ) (h : B 0 1 = 0) :
    B.charpoly = (X - C (B 0 0)) * (X - C (B 1 1)) := by
  rw [Matrix.charpoly_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, h]
  simp only [zero_mul, sub_zero, map_add]
  rw [Polynomial.C_mul]
  ring

/-- If `(X - a)(X - b) = (X - α)(X - β)` over `ℂ`, then `(a, b) = (α, β)` or `(a, b) = (β, α)`. -/
lemma pair_of_mul_eq {a b α β : ℂ} (h : (X - C a) * (X - C b) = (X - C α) * (X - C β)) :
    (a = α ∧ b = β) ∨ (a = β ∧ b = α) := by
  have h1 := congrArg (Polynomial.eval a) h
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul] at h1
  rcases (mul_eq_zero.1 h1.symm) with h2 | h2
  · have ha : a = α := sub_eq_zero.1 h2
    subst ha
    have := mul_left_cancel₀ (X_sub_C_ne_zero a) h
    exact Or.inl ⟨rfl, by simpa [sub_right_inj] using congrArg (Polynomial.eval 0) this⟩
  · have ha : a = β := sub_eq_zero.1 h2
    subst ha
    rw [mul_comm (X - C a)] at h
    have := mul_right_cancel₀ (X_sub_C_ne_zero a) h
    exact Or.inr ⟨rfl, by simpa [sub_right_inj] using congrArg (Polynomial.eval 0) this⟩

/-- If `charpoly A = (X - α)(X - β)`, then
`charpoly (c • symPowMatrix k A) = ∏_{i ≤ k} (X - c αⁱ β^(k-i))`. -/
lemma charpoly_smul_symPow (k : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) (α β c : ℂ)
    (h : A.charpoly = (X - C α) * (X - C β)) :
    (c • symPowMatrix k A).charpoly =
      ∏ i ∈ Finset.range (k + 1), (X - C (c * (α ^ i * β ^ (k - i)))) := by
  obtain ⟨U, hU⟩ := exists_lower_conj A
  set B : Matrix (Fin 2) (Fin 2) ℂ :=
    ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) * A *
      (U : Matrix (Fin 2) (Fin 2) ℂ) with hB
  have hBcp : B.charpoly = A.charpoly := by
    rw [hB, Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj' U A
  set Q := Units.map (symPowHom ℂ k) U with hQdef
  have hMB : symPowMatrix k B =
      ((Q⁻¹ : (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ˣ) : Matrix _ _ ℂ) * symPowMatrix k A *
        (Q : Matrix _ _ ℂ) := by
    have e1 : ((Q⁻¹ : (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ˣ) : Matrix _ _ ℂ) =
        symPowMatrix k ((U⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) :=
      Units.coe_map_inv (symPowHom ℂ k) U
    have e2 : ((Q : (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)ˣ) : Matrix _ _ ℂ) =
        symPowMatrix k (U : Matrix (Fin 2) (Fin 2) ℂ) := Units.coe_map (symPowHom ℂ k) U
    rw [e1, e2, hB, symPowMatrix_mul, symPowMatrix_mul]
  have hconj : (c • symPowMatrix k B).charpoly = (c • symPowMatrix k A).charpoly := by
    have := Matrix.charpoly_units_conj' Q (c • symPowMatrix k A)
    rw [← Matrix.coe_units_inv] at this
    rw [← this, hMB]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
  have hup : (c • symPowMatrix k B).IsUpperTriangular := by
    intro i j hji
    have := symPowMatrix_lower_upperTriangular B hU k hji
    simp [this]
  rw [← hconj, Matrix.charpoly_of_isUpperTriangular _ hup]
  have hdiag : ∀ i : Fin (k + 1), (c • symPowMatrix k B) i i =
      c * (B 0 0 ^ (i : ℕ) * B 1 1 ^ (k - i)) := by
    intro i; simp [symPowMatrix_lower_diag B hU]
  simp only [hdiag]
  rw [Fin.prod_univ_eq_prod_range (fun i => (X - C (c * (B 0 0 ^ i * B 1 1 ^ (k - i))) : ℂ[X]))]
  have hpair := pair_of_mul_eq (a := B 0 0) (b := B 1 1) (α := α) (β := β)
    (by rw [← charpoly_fin_two_lower B hU, hBcp, h])
  rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2]
  · simp only [h1, h2]
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.1 hi
    have e : k - (k + 1 - 1 - i) = i := by omega
    have e' : k + 1 - 1 - i = k - i := by omega
    rw [e, e']; ring_nf

end SymPow

end RamanujanPetersson
