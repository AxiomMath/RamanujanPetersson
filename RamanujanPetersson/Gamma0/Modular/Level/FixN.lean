module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Modular.ES.ClassGlue

/-!
# Invariance of `fixN` under `±`-conjugation

The number `fixN N M` of fixed points of `M` on `Γ₁(N)\PSL₂(ℤ)` is unchanged when `M` is replaced
by `±γ⁻¹ M γ` with `γ ∈ SL₂(ℤ)`.

## Main definitions

* `rowActHom N A`: `x ↦ x · A` on `(ZMod N)²`, as an additive map.

## Main results

* `fixN_conj`: `fixN N (γ⁻¹ M γ) = fixN N M`.
* `fixN_neg`: `fixN N (-M) = fixN N M`.
* `fixN_smul_pmConj`: `fixN N (s • M)` depends only on the `±SL₂(ℤ)`-conjugacy class of `M`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- Reduction mod `N` is multiplicative: `matN N (A * B) = matN N A * matN N B`. -/
lemma matN_mul_fx (N : ℕ) (A B : Mat2) : matN N (A * B) = matN N A * matN N B := by
  simpa [matN] using (Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom (ZMod N)))

/-- `matN N (-A) = -matN N A`. -/
lemma matN_neg_fx (N : ℕ) (A : Mat2) : matN N (-A) = -matN N A := by
  ext i j; simp [matN]

/-- `matN N 1 = 1`. -/
lemma matN_one_fx (N : ℕ) : matN N (1 : Mat2) = 1 := by
  ext i j; simp [matN, Matrix.one_apply]

/-- `(v · A) · B = v · (A * B)` (mod `N`). -/
lemma rowAct_mul_fx (N : ℕ) (v : PVec N) (A B : Mat2) :
    rowAct N (rowAct N v A) B = rowAct N v (A * B) := by
  simp [rowAct, matN_mul_fx, Matrix.vecMul_vecMul]

/-- `v · 1 = v`. -/
lemma rowAct_one_fx (N : ℕ) (v : PVec N) : rowAct N v 1 = v := by
  simp [rowAct, matN_one_fx]

/-- `(-v) · A = -(v · A)`. -/
lemma rowAct_neg_left (N : ℕ) (v : PVec N) (A : Mat2) :
    rowAct N (-v) A = -rowAct N v A := by
  simp [rowAct, Matrix.neg_vecMul]

/-- `v · (-A) = -(v · A)`. -/
lemma rowAct_neg_right (N : ℕ) (v : PVec N) (A : Mat2) :
    rowAct N v (-A) = -rowAct N v A := by
  simp [rowAct, matN_neg_fx, Matrix.vecMul_neg]

/-- `x ↦ x · A` on `(ZMod N)²`, as an additive map. -/
def rowActHom (N : ℕ) (A : Mat2) : PVec N →+ PVec N where
  toFun v := rowAct N v A
  map_zero' := by simp [rowAct]
  map_add' v w := by simp [rowAct, Matrix.add_vecMul]

/-- If `A * B = 1`, then `(v · A) · B = v`. -/
lemma rowAct_inv_left (N : ℕ) (v : PVec N) (A B : Mat2) (h : A * B = 1) :
    rowAct N (rowAct N v A) B = v := by
  rw [rowAct_mul_fx, h, rowAct_one_fx]

/-- If `A * B = 1` and `B * A = 1`, then `v ↦ v · A` (mod `N`) preserves additive orders. -/
lemma addOrderOf_rowAct (N : ℕ) (v : PVec N) (A B : Mat2) (h1 : A * B = 1) (h2 : B * A = 1) :
    addOrderOf (rowAct N v A) = addOrderOf v := by
  have hinj : Function.Injective (rowActHom N A) := fun x y hxy => by
    have := congrArg (fun z => rowAct N z B) hxy
    simpa [rowActHom, rowAct_inv_left N _ A B h1] using this
  exact addOrderOf_injective (rowActHom N A) hinj v

open Classical in
/-- If `A * B = 1` and `B * A = 1`, the number of primitive `v ∈ (ZMod N)²` with `v · (B M A) = ±v`
equals the number of primitive `v` with `v · M = ±v`. -/
lemma fixN_conj_aux (N : ℕ) [NeZero N] (M A B : Mat2) (h1 : A * B = 1) (h2 : B * A = 1) :
    #{v : PVec N | addOrderOf v = N ∧
        (rowAct N v (B * M * A) = v ∨ rowAct N v (B * M * A) = -v)} =
      #{v : PVec N | addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)} := by
  have key : ∀ u : PVec N, (rowAct N (rowAct N u A) (B * M * A) = rowAct N u A ∨
      rowAct N (rowAct N u A) (B * M * A) = -rowAct N u A) ↔
      (rowAct N u M = u ∨ rowAct N u M = -u) := by
    intro u
    have e : rowAct N (rowAct N u A) (B * M * A) = rowAct N (rowAct N u M) A := by
      rw [rowAct_mul_fx, rowAct_mul_fx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul]
    have inj : ∀ x y : PVec N, rowAct N x A = rowAct N y A → x = y := fun x y hxy => by
      have := congrArg (fun z => rowAct N z B) hxy
      simpa [rowAct_inv_left N _ A B h1] using this
    rw [e]
    constructor
    · rintro (h | h)
      · exact Or.inl (inj _ _ h)
      · exact Or.inr (inj _ _ (by rw [h, rowAct_neg_left]))
    · rintro (h | h)
      · exact Or.inl (by rw [h])
      · exact Or.inr (by rw [h, rowAct_neg_left])
  refine Finset.card_nbij' (fun v => rowAct N v B) (fun v => rowAct N v A) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
    refine ⟨by rw [addOrderOf_rowAct N v B A h2 h1]; exact hv.1, ?_⟩
    rw [← key, rowAct_inv_left N v B A h2]
    exact hv.2
  · intro u hu
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    refine ⟨by rw [addOrderOf_rowAct N u A B h1 h2]; exact hu.1, ?_⟩
    rw [key]
    exact hu.2
  · intro v _
    exact rowAct_inv_left N v B A h2
  · intro u _
    exact rowAct_inv_left N u A B h1

open Classical in
/-- `fixN` is invariant under `SL₂(ℤ)`-conjugation: `fixN N (γ⁻¹ M γ) = fixN N M`. -/
lemma fixN_conj (N : ℕ) [NeZero N] (M : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    fixN N ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) = fixN N M := by
  unfold fixN
  rw [fixN_conj_aux N M γ.1 (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 (sl_mul_inv γ)
    (sl_inv_mul γ)]

open Classical in
/-- `fixN N (-M) = fixN N M`. -/
lemma fixN_neg (N : ℕ) [NeZero N] (M : Mat2) : fixN N (-M) = fixN N M := by
  unfold fixN
  congr 1
  refine congrArg _ (Finset.filter_congr fun v _ => ?_)
  rw [rowAct_neg_right]
  constructor
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inr (neg_eq_iff_eq_neg.1 h)⟩
    · exact ⟨h0, Or.inl (neg_inj.1 h)⟩
  · rintro ⟨h0, h | h⟩
    · exact ⟨h0, Or.inr (by rw [h])⟩
    · exact ⟨h0, Or.inl (by rw [h, neg_neg])⟩

/-- `s • (γ⁻¹ M γ) = γ⁻¹ (s • M) γ`. -/
lemma smul_conj (s : ℤ) (M : Mat2) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    s • ((γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * M * γ.1) =
      (γ⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * (s • M) * γ.1 := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- If `M'` is `±SL₂(ℤ)`-conjugate to `M` (`PMConj M M'`), then
`fixN N (s • M') = fixN N (s • M)`. -/
lemma fixN_smul_pmConj (N : ℕ) [NeZero N] (s : ℤ) {M M' : Mat2} (h : PMConj M M') :
    fixN N (s • M') = fixN N (s • M) := by
  obtain ⟨γ, h | h⟩ := h
  · rw [h, smul_conj, fixN_conj]
  · rw [h, smul_neg, smul_conj, fixN_neg, fixN_conj]

end RamanujanPeterssonGeneral
