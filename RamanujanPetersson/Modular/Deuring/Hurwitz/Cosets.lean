module

public import RamanujanPetersson.Modular.Deuring.Hurwitz.Forms
public import Mathlib.Data.ZMod.Basic

/-!
# Right cosets of `M₂(ℤ)_{det p}` modulo `SL₂(ℤ)`

Every integer matrix of determinant `p` (prime) is uniquely `V_j * γ` with `γ ∈ SL₂(ℤ)` and `V_j`
one of the `p + 1` representatives (Hermite normal form for the column lattice, which is an
index-`p` sublattice of `ℤ²`).

## Main definitions

* `cosetRep`: the representatives `V_j = [[p, j], [0, 1]]` (`j < p`) and `V_p = [[1, 0], [0, p]]`.

## Main results

* `cosetRep_mul_inj`: `V_j γ = V_k γ'` forces `j = k` and `γ = γ'`.
* `coset_decomp`: every `X` with `det X = p` is uniquely `V_j γ`, `γ ∈ SL₂(ℤ)`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- Representatives: `V_j = [[p, j], [0, 1]]` for `j < p`, `V_p = [[1, 0], [0, p]]`. -/
def cosetRep (p : ℕ) (j : Fin (p + 1)) : M2 :=
  if (j : ℕ) < p then !![(p : ℤ), (j : ℕ); 0, 1] else !![1, 0; 0, (p : ℤ)]

/-- `det V_j = p`. -/
theorem det_cosetRep (p : ℕ) (j : Fin (p + 1)) : (cosetRep p j).det = p := by
  unfold cosetRep
  split_ifs <;> simp [Matrix.det_fin_two]

/-- `V_j = [[p, j], [0, 1]]` for `j < p`. -/
theorem cosetRep_of_lt {p : ℕ} {j : Fin (p + 1)} (h : (j : ℕ) < p) :
    cosetRep p j = !![(p : ℤ), (j : ℕ); 0, 1] := ite_eq_left h

/-- `V_p = [[1, 0], [0, p]]`. -/
theorem cosetRep_last (p : ℕ) : cosetRep p (Fin.last p) = !![1, 0; 0, (p : ℤ)] :=
  ite_eq_right (by simp)

/-- Every `j : Fin (p + 1)` satisfies `j < p` or `j = p`. -/
theorem fin_lt_or_last {p : ℕ} (j : Fin (p + 1)) : (j : ℕ) < p ∨ j = Fin.last p := by
  rcases Nat.lt_or_ge (j : ℕ) p with h | h
  · exact Or.inl h
  · right; ext; simp; omega

/-- A matrix of determinant one does not have its bottom row divisible by a prime. -/
theorem not_dvd_bottom_row {p : ℕ} (hp : p.Prime) (g : Gam) :
    ¬ ((p : ℤ) ∣ (g : M2) 1 0 ∧ (p : ℤ) ∣ (g : M2) 1 1) := by
  rintro ⟨h0, h1⟩
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  have : (p : ℤ) ∣ 1 := by
    rw [← hd]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h0 _)
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using this))

/-- For a prime `p`, `V_j γ = V_k γ'` with `γ, γ' ∈ SL₂(ℤ)` forces `j = k` and `γ = γ'`. -/
theorem cosetRep_mul_inj {p : ℕ} (hp : p.Prime) {j k : Fin (p + 1)} {g g' : Gam}
    (h : cosetRep p j * (g : M2) = cosetRep p k * (g' : M2)) : j = k ∧ g = g' := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have e := fun i l => congrFun (congrFun h i) l
  have key : j = k := by
    rcases fin_lt_or_last j with hj | hj <;> rcases fin_lt_or_last k with hk | hk
    · rw [cosetRep_of_lt hj, cosetRep_of_lt hk] at e
      have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
      simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_two, Matrix.cons_val_one,
        zero_mul, one_mul, zero_add] at e00 e01 e10 e11
      by_contra hne
      have hjk : ¬ (p : ℤ) ∣ ((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) := by
        intro hd
        have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
        exact hne (Fin.ext (by omega))
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      apply not_dvd_bottom_row hp g
      constructor
      · refine (hpr.dvd_or_dvd ⟨(g' : M2) 0 0 - (g : M2) 0 0, ?_⟩).resolve_left hjk
        rw [e10] at e00 ⊢; linear_combination e00
      · refine (hpr.dvd_or_dvd ⟨(g' : M2) 0 1 - (g : M2) 0 1, ?_⟩).resolve_left hjk
        rw [e11] at e01 ⊢; linear_combination e01
    · subst hk
      rw [cosetRep_of_lt hj, cosetRep_last] at e
      have e10 := e 1 0; have e11 := e 1 1
      simp only [Fin.isValue, Matrix.mul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two, Matrix.cons_val_zero,
        zero_mul, one_mul, zero_add] at e10 e11
      exact absurd ⟨⟨_, e10⟩, ⟨_, e11⟩⟩ (not_dvd_bottom_row hp g)
    · subst hj
      rw [cosetRep_of_lt hk, cosetRep_last] at e
      have e10 := e 1 0; have e11 := e 1 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at e10 e11
      exact absurd ⟨⟨_, e10.symm⟩, ⟨_, e11.symm⟩⟩ (not_dvd_bottom_row hp g')
    · rw [hj, hk]
  subst key
  refine ⟨rfl, ?_⟩
  have hdet : (cosetRep p j).det ≠ 0 := by rw [det_cosetRep]; exact hp0
  have := congrArg (fun M => (cosetRep p j).adjugate * M) h
  simp only [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul] at this
  exact Subtype.ext (smul_right_injective _ hdet this)

/-- Unique decomposition `X = V_j * γ`: for a prime `p`, every integer matrix `X` with `det X = p`
is `V_j γ` for a unique pair `(j, γ)`, `γ ∈ SL₂(ℤ)`. -/
theorem coset_decomp (p : ℕ) (hp : p.Prime) (X : M2) (hX : X.det = p) :
    ∃! x : Fin (p + 1) × Gam, X = cosetRep p x.1 * (x.2 : M2) := by
  have := Fact.mk hp
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Matrix.det_fin_two] at hX
  refine existsUnique_of_exists_of_unique ?_ ?_
  swap
  · rintro ⟨j, g⟩ ⟨k, g'⟩ h1 h2
    obtain ⟨rfl, rfl⟩ := cosetRep_mul_inj hp (h1.symm.trans h2)
    rfl
  have hdet0 : ((X 0 0 : ℤ) : ZMod p) * (X 1 1 : ℤ) - (X 0 1 : ℤ) * (X 1 0 : ℤ) = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hX
    simpa using this
  by_cases hb : (p : ℤ) ∣ X 1 0 ∧ (p : ℤ) ∣ X 1 1
  · obtain ⟨⟨r0, hr0⟩, ⟨r1, hr1⟩⟩ := hb
    have hd : X 0 0 * r1 - X 0 1 * r0 = 1 := by
      apply mul_left_cancel₀ hp0; rw [hr0, hr1] at hX; linear_combination hX
    refine ⟨(Fin.last p, ⟨!![X 0 0, X 0 1; r0, r1], by simp [Matrix.det_fin_two, hd]⟩), ?_⟩
    rw [cosetRep_last]
    ext i l; fin_cases i <;> fin_cases l <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hr0, hr1]
  · have hex : ∃ t : ZMod p, ((X 0 0 : ℤ) : ZMod p) = t * (X 1 0 : ℤ) ∧
        ((X 0 1 : ℤ) : ZMod p) = t * (X 1 1 : ℤ) := by
      simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, not_and_or] at hb
      rcases hb with h | h
      · refine ⟨(X 0 0 : ZMod p) / (X 1 0 : ZMod p), by field_simp, ?_⟩
        field_simp; linear_combination -hdet0
      · refine ⟨(X 0 1 : ZMod p) / (X 1 1 : ZMod p), ?_, by field_simp⟩
        field_simp; linear_combination hdet0
    obtain ⟨t, ht0, ht1⟩ := hex
    have hlt : t.val < p := ZMod.val_lt t
    set j : Fin (p + 1) := ⟨t.val, by omega⟩ with hj
    have hjt : (((j : ℕ) : ℤ) : ZMod p) = t := by simp [hj]
    have d0 : (p : ℤ) ∣ X 0 0 - (j : ℕ) * X 1 0 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hjt ⊢; rw [hjt, ht0]; ring
    have d1 : (p : ℤ) ∣ X 0 1 - (j : ℕ) * X 1 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hjt ⊢; rw [hjt, ht1]; ring
    obtain ⟨q0, hq0⟩ := d0
    obtain ⟨q1, hq1⟩ := d1
    have hd : q0 * X 1 1 - q1 * X 1 0 = 1 := by
      apply mul_left_cancel₀ hp0; linear_combination hX - X 1 1 * hq0 + X 1 0 * hq1
    refine ⟨(j, ⟨!![q0, q1; X 1 0, X 1 1], by simp [Matrix.det_fin_two, hd]⟩), ?_⟩
    rw [cosetRep_of_lt (show (j : ℕ) < p from hlt)]
    ext i l; fin_cases i <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_mul, Nat.succ_eq_add_one,
        Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, Int.zsmul_eq_mul,
        Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.add_cons,
        Matrix.empty_add_empty, zero_smul, one_smul, zero_add, Matrix.empty_mul,
        Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.cons_val_zero] <;>
      first
        | linear_combination hq0 | linear_combination -hq0
        | linear_combination hq1


end RamanujanPetersson
