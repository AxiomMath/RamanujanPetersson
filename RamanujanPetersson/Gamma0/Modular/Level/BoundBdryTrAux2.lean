module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux1

/-!
# Families in `IndT` take constant values

For `M = [[1, b], [0, 1]]`, `polyActW w M` is the translation `P(X) ↦ P(X + b)` on polynomials of
degree `≤ w`, and a complex polynomial with `P(X + N) = P(X)`, `N ≠ 0`, is constant. Every value of
a family `Q ∈ IndT N w` is a constant polynomial. The linear maps `iotaB_bdtr N` and `rhoB_bdtr N`
pass between functions `(ZMod N)² → ℂ` and constant-valued families.

## Main definitions

* `iotaB_bdtr`: `c ↦ (x ↦ C (c x))` on primitive `x`, `0` elsewhere.
* `rhoB_bdtr`: `Q ↦ (x ↦ (Q x).coeff 0)`, the constant terms of a family.

## Main results

* `IndT_sig_bdtr`: `Q (x · T) = (Q x)(X + 1)` for `Q ∈ IndT N w`.
* `IndT_const_bdtr`: `Q x = C ((Q x).coeff 0)` for `Q ∈ IndT N w`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `M = [[1, b], [0, 1]]` and `P` of degree `≤ w`, `polyActW w M P = P(X + b)`. -/
theorem polyActW_shift_bdtr (w : ℕ) (M : Mat2) (h0 : M 0 0 = 1) (h1 : M 1 0 = 0) (h2 : M 1 1 = 1)
    (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w M P = P.comp (X + C ((M 0 1 : ℤ) : ℂ)) := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases hz : P = 0
    · simp [hz]
    · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 hP)
  rw [comp_eq_sum_left, sum_over_range' _ (by simp) (w + 1) hdeg]
  simp [polyActW, h0, h1, h2]

/-- For `N ≠ 0`, a complex polynomial `P` with `P(X + N) = P` is the constant `C (P.coeff 0)`. -/
theorem const_of_comp_bdtr (N : ℕ) (hN : N ≠ 0) (P : ℂ[X]) (h : P.comp (X + C (N : ℂ)) = P) :
    P = C (P.coeff 0) := by
  have key : ∀ n : ℕ, P.eval ((n : ℂ) * N) = P.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := congrArg (eval ((n : ℂ) * N)) h
      rw [eval_comp] at this
      simp only [eval_add, eval_X, eval_C] at this
      rw [← ih, ← this]; push_cast; ring_nf
  have hinf : Set.Infinite {x | eval x P = eval x (C (P.eval 0))} := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ) * N) ?_ ?_
    · intro a b hab
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      simpa [this] using hab
    · intro n; simpa using key n
  have := eq_of_infinite_eval_eq _ _ hinf
  rw [coeff_zero_eq_eval_zero]; exact this

/-- The linear map sending `c : (ZMod N)² → ℂ` to the family equal to the constant polynomial
`C (c x)` at primitive `x` and to `0` elsewhere. -/
def iotaB_bdtr (N : ℕ) [NeZero N] : FnB_bdtr N →ₗ[ℂ] FunN N where
  toFun c x := open Classical in if addOrderOf x = N then C (c x) else 0
  map_add' a b := by
    ext x : 1; classical by_cases h : addOrderOf x = N <;> simp [h]
  map_smul' r a := by
    ext x : 1; classical by_cases h : addOrderOf x = N <;> simp [h]

/-- The linear map sending a family `Q` to its constant terms `x ↦ (Q x).coeff 0`. -/
def rhoB_bdtr (N : ℕ) [NeZero N] : FunN N →ₗ[ℂ] FnB_bdtr N where
  toFun Q x := (Q x).coeff 0
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp

/-- `iotaB_bdtr N c x` is `C (c x)` if `x` is primitive and `0` otherwise. -/
theorem iotaB_apply_bdtr (N : ℕ) [NeZero N] (c : FnB_bdtr N) (x : PVec N) :
    iotaB_bdtr N c x = open Classical in if addOrderOf x = N then C (c x) else 0 := rfl

/-- `rhoB_bdtr N Q x = (Q x).coeff 0`. -/
theorem rhoB_apply_bdtr (N : ℕ) [NeZero N] (Q : FunN N) (x : PVec N) :
    rhoB_bdtr N Q x = (Q x).coeff 0 := rfl

/-- `det T` is a unit mod `N`. -/
theorem det_matT_bdtr (N : ℕ) : IsUnit (((matT.det : ℤ)) : ZMod N) := by
  simp [matT, Matrix.det_fin_two_of]

/-- `(actN N w matT Q) (x · T) = polyActW w matT (Q x)`. -/
theorem actN_matT_sig_bdtr (N : ℕ) [NeZero N] (w : ℕ) (Q : FunN N) (x : PVec N) :
    actN N w matT Q (sigB_bdtr N 1 x) = polyActW w matT (Q x) := by
  classical
  rw [actN_apply]
  have : ({x' | rowAct N x' matT = sigB_bdtr N 1 x} : Finset (PVec N)) = {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← sigB_rowAct_bdtr]
    exact ⟨fun h => rowAct_inj N matT (det_matT_bdtr N) h, fun h => by rw [h]⟩
  rw [this, Finset.sum_singleton]

/-- For `Q ∈ IndT N w`, `Q (x · T) = (Q x)(X + 1)`. -/
theorem IndT_sig_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) (x : PVec N) :
    Q (sigB_bdtr N 1 x) = (Q x).comp (X + C (1 : ℂ)) := by
  have h1 : actN N w matT Q = Q := by
    have := hQ.2
    simpa [sub_eq_zero] using this
  have := actN_matT_sig_bdtr N w Q x
  rw [h1] at this
  rw [this, polyActW_shift_bdtr w matT (by simp [matT]) (by simp [matT]) (by simp [matT]) _
    (hQ.1 x).1]
  simp [matT]

/-- Every value of `Q ∈ IndT N w` is a constant polynomial: `Q x = C ((Q x).coeff 0)`. -/
theorem IndT_const_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w)
    (x : PVec N) : Q x = C ((Q x).coeff 0) := by
  have hn : ∀ n : ℕ, Q (sigB_bdtr N (n : ZMod N) x) = (Q x).comp (X + C (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have e := sigB_sigB_bdtr N 1 (n : ZMod N) x
      rw [add_comm] at e
      push_cast
      rw [← e, IndT_sig_bdtr N w hQ, ih, comp_assoc]
      simp only [add_comp, X_comp, C_comp]
      congr 1
      simp only [map_natCast, C_add, add_assoc, C_1]
      rw [add_comm (1 : ℂ[X]) _]
  have := hn N
  simp only [ZMod.natCast_self, sigB_zero_bdtr] at this
  exact const_of_comp_bdtr N (NeZero.ne N) _ this.symm

end RamanujanPeterssonGeneral
