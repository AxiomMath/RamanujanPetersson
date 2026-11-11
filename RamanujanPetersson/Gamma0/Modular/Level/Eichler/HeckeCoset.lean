module

public import RamanujanPetersson.Gamma0.Modular.Level.Eichler.Lift
public import RamanujanPetersson.Modular.Hecke.Cosets

/-!
# The coset decomposition for `T_p^∞` at level `N`

Let `p ∤ N` be prime and `y ∈ (ℤ/N)²` primitive (`addOrderOf y = N`). For each matrix
`M = [[a, b], [0, p/a]]` of `T_p^∞ = heckeInfty p` and each primitive `x` with `x · M = y`,
`liftSL N x · M = σ · M' · liftSL N y` with `σ ∈ Γ₀(N)` and `M'` again a matrix of `T_p^∞`, and `M`
is determined by `M'`.

## Main definitions

* `upM_an2 a b d`: the matrix `[[a, b], [0, d]]`.

## Main results

* `exists_coset_an2`: `liftSL N x · M = σ · M' · liftSL N y` with `σ ∈ Γ₀(N)` and `M'` in `T_p^∞`.
* `coset_inj_an2`: `M` is determined by `M'`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson
open scoped MatrixGroups
open CongruenceSubgroup

/-- The upper triangular integer matrix `[[a, b], [0, d]]`. -/
def upM_an2 (a b d : ℕ) : Mat2 := !![(a : ℤ), (b : ℤ); 0, (d : ℤ)]

/-- Reduction mod `N` is multiplicative: `matN N (A * B) = matN N A * matN N B`. -/
theorem matN_mul_an2 (N : ℕ) (A B : Mat2) : matN N (A * B) = matN N A * matN N B := by
  simp only [matN]
  exact (Int.castRingHom (ZMod N)).mapMatrix.map_mul A B

/-- `(x · A) · B = x · (A * B)` (mod `N`). -/
theorem rowAct_mul_an2 (N : ℕ) (x : PVec N) (A B : Mat2) :
    rowAct N (rowAct N x A) B = rowAct N x (A * B) := by
  simp only [rowAct, matN_mul_an2, Matrix.vecMul_vecMul]

/-- The identity matrix reduces to the identity matrix mod `N`. -/
theorem matN_one_an2 (N : ℕ) : matN N (1 : Mat2) = 1 := by
  simp [matN]

/-- The row vector `(0, 1)` mod `N`, the bottom row of the identity matrix. -/
def e1_an2 (N : ℕ) : PVec N := ![0, 1]

/-- If `x` has additive order `N`, then `(0, 1) · liftSL N x = x` (mod `N`): the bottom row of
`liftSL N x` is `x` mod `N`. -/
theorem rowAct_e1_liftSL_an2 (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    rowAct N (e1_an2 N) ((liftSL N x : SL(2, ℤ)) : Mat2) = x := by
  funext i
  rw [← liftSL_spec_an3 N x hx i]
  simp [rowAct, e1_an2, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-- Let `p ∤ N` be prime, let `x` and `y` have additive order `N`, and let `x · M = y` for
`M = [[a, b], [0, p/a]]` with `a ∣ p` and `b < p / a`. Then
`liftSL N x · M = σ · [[a', b'], [0, p/a']] · liftSL N y` for some `σ ∈ Γ₀(N)`, `a' ∣ p` and
`b' < p / a'`. -/
theorem exists_coset_an2 (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N)
    (y x : PVec N) (hy : addOrderOf y = N) (hx : addOrderOf x = N) (a b : ℕ) (ha : a ∣ p)
    (hb : b < p / a) (hxM : rowAct N x (upM_an2 a b (p / a)) = y) :
    ∃ (σ : SL(2, ℤ)) (a' b' : ℕ), σ ∈ Gamma0 N ∧ a' ∣ p ∧ b' < p / a' ∧
      ((liftSL N x : SL(2, ℤ)) : Mat2) * upM_an2 a b (p / a) =
        (σ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have inv_l : ∀ g : SL(2, ℤ), ((g⁻¹ : SL(2, ℤ)) : Mat2) * (g : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  have inv_r : ∀ g : SL(2, ℤ), (g : Mat2) * ((g⁻¹ : SL(2, ℤ)) : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl
  set γx := liftSL N x
  set γy := liftSL N y
  set M := upM_an2 a b (p / a) with hM
  set ε : Mat2 := (γx : Mat2) * M * ((γy⁻¹ : SL(2, ℤ)) : Mat2) with hε
  have hMdet : M.det = p := by
    rw [hM, upM_an2, Matrix.det_fin_two_of]
    have : a * (p / a) = p := Nat.mul_div_cancel' ha
    simp only [mul_zero, sub_zero]
    exact_mod_cast this
  have hεdet : ε.det = p := by
    rw [hε, Matrix.det_mul, Matrix.det_mul, hMdet, γx.det_coe, (γy⁻¹).det_coe]
    simp
  obtain ⟨ε'', a', b', ha', hb', hε''⟩ := exists_hnf p hp (ε 0 0) (ε 0 1) (ε 1 0) (ε 1 1)
    (by rw [← hεdet, Matrix.det_fin_two])
  rw [← Matrix.eta_fin_two ε] at hε''
  have hεσ : ε = ((ε''⁻¹ : SL(2, ℤ)) : Mat2) * upM_an2 a' b' (p / a') := by
    rw [upM_an2, ← hε'', ← Matrix.mul_assoc, inv_l, Matrix.one_mul]
  have hrow : rowAct N (e1_an2 N) ε = e1_an2 N := by
    rw [hε, ← rowAct_mul_an2, ← rowAct_mul_an2, rowAct_e1_liftSL_an2 N x hx, hxM,
      ← rowAct_e1_liftSL_an2 N y hy, rowAct_mul_an2, inv_r]
    funext i
    simp [rowAct, matN_one_an2]
  have hε10 : ((ε 1 0 : ℤ) : ZMod N) = 0 := by
    have := congrFun hrow 0
    simpa [rowAct, e1_an2, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using this
  have hσ10 : ((((ε''⁻¹ : SL(2, ℤ)) : Mat2) 1 0 : ℤ) : ZMod N) = 0 := by
    have h10 : ε 1 0 = ((ε''⁻¹ : SL(2, ℤ)) : Mat2) 1 0 * (a' : ℤ) := by
      have := congrFun (congrFun hεσ 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, upM_an2] using this
    rw [h10] at hε10
    push_cast at hε10
    have hcop : Nat.Coprime p N := (Nat.Prime.coprime_iff_not_dvd (Fact.out)).2 hpN
    have hu : IsUnit (a' : ZMod N) := by
      rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd a' ha' with h | h
      · simp [h]
      · rw [h]; exact (ZMod.isUnit_iff_coprime p N).2 hcop
    exact (hu.mul_left_eq_zero).1 hε10
  refine ⟨ε''⁻¹, a', b', ?_, ha', hb', ?_⟩
  · rw [Gamma0_mem]; exact hσ10
  · rw [← hεσ, hε, Matrix.mul_assoc _ _ (γy : Mat2), inv_l γy, Matrix.mul_one]

/-- Let `0 < p`, `aᵢ ∣ p` and `bᵢ < p / aᵢ`. If
`liftSL N xᵢ · [[aᵢ, bᵢ], [0, p/aᵢ]] = σᵢ · [[a', b'], [0, p/a']] · liftSL N y` with `σᵢ ∈ SL₂(ℤ)`
for `i = 1, 2`, then `a₁ = a₂` and `b₁ = b₂`. -/
theorem coset_inj_an2 (N : ℕ) [NeZero N] (p : ℕ) (x₁ x₂ y : PVec N) (a₁ b₁ a₂ b₂ a' b' : ℕ)
    (ha₁ : a₁ ∣ p) (hb₁ : b₁ < p / a₁) (ha₂ : a₂ ∣ p) (hb₂ : b₂ < p / a₂) (hp : 0 < p)
    (σ₁ σ₂ : SL(2, ℤ))
    (h₁ : ((liftSL N x₁ : SL(2, ℤ)) : Mat2) * upM_an2 a₁ b₁ (p / a₁) =
        (σ₁ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2))
    (h₂ : ((liftSL N x₂ : SL(2, ℤ)) : Mat2) * upM_an2 a₂ b₂ (p / a₂) =
        (σ₂ : Mat2) * upM_an2 a' b' (p / a') * ((liftSL N y : SL(2, ℤ)) : Mat2)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have inv_l : ∀ g : SL(2, ℤ), ((g⁻¹ : SL(2, ℤ)) : Mat2) * (g : Mat2) = 1 := fun g => by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl
  set γ₁ := liftSL N x₁
  set γ₂ := liftSL N x₂
  set γy := liftSL N y
  set M' := upM_an2 a' b' (p / a')
  set ε : SL(2, ℤ) := γ₂⁻¹ * σ₂ * σ₁⁻¹ * γ₁ with hε
  have key : (ε : Mat2) * upM_an2 a₁ b₁ (p / a₁) = upM_an2 a₂ b₂ (p / a₂) := by
    have e1 : (ε : Mat2) * upM_an2 a₁ b₁ (p / a₁) =
        (γ₂⁻¹ : SL(2, ℤ)) * (σ₂ : Mat2) * ((σ₁⁻¹ : SL(2, ℤ)) : Mat2) *
          ((γ₁ : Mat2) * upM_an2 a₁ b₁ (p / a₁)) := by
      rw [hε]; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
    rw [e1, h₁]
    calc (γ₂⁻¹ : SL(2, ℤ)) * (σ₂ : Mat2) * ((σ₁⁻¹ : SL(2, ℤ)) : Mat2) *
            ((σ₁ : Mat2) * M' * (γy : Mat2))
        = (γ₂⁻¹ : SL(2, ℤ)) * ((σ₂ : Mat2) * M' * (γy : Mat2)) := by
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc _ ((σ₁⁻¹ : SL(2, ℤ)) : Mat2), inv_l, Matrix.mul_one]
      _ = upM_an2 a₂ b₂ (p / a₂) := by
          rw [← h₂, ← Matrix.mul_assoc, inv_l, Matrix.one_mul]
  have hpos : ∀ a, a ∣ p → 0 < a := fun a h => Nat.pos_of_dvd_of_pos h hp
  have hdpos : ∀ a, a ∣ p → 0 < p / a := fun a h => Nat.div_pos (Nat.le_of_dvd hp h) (hpos a h)
  have := hnf_unique (a₁ : ℤ) (b₁ : ℤ) ((p / a₁ : ℕ) : ℤ) (a₂ : ℤ) (b₂ : ℤ) ((p / a₂ : ℕ) : ℤ)
    (by exact_mod_cast hpos a₁ ha₁) (by exact_mod_cast hpos a₂ ha₂)
    (by exact_mod_cast hdpos a₁ ha₁) (by exact_mod_cast hdpos a₂ ha₂)
    (by positivity) (by exact_mod_cast hb₁) (by positivity) (by exact_mod_cast hb₂) ε key
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2.1⟩


end RamanujanPeterssonGeneral
