module

public import RamanujanPetersson.Modular.ES.ES.Eichler
public import RamanujanPetersson.Modular.ES.ES.ActHelpers
public import RamanujanPetersson.Modular.ES.ES.PosDet

/-!
# Algebra of the period polynomial `r = Δ̃ - Δ̃|S`

The weight `-10` action `(f|M)(z) = (cz + d)¹⁰ f((az + b)/(cz + d))` of `M₂(ℤ)` (`det > 0`) on
functions on `ℍ` agrees with `polyAct` on polynomials `P ∈ V10` (`(P|M)(z) = (cz + d)¹⁰ P(Mz)`),
and `-M` acts as `M`.

`Δ̃|T = Δ̃` (`etilde_add_one`) and `S² ≡ 1`, `U = TS`, `(ST)³ ≡ 1` modulo `±1` give `r|(1 + S) = 0`
(as `r|S = Δ̃|S - Δ̃|S² = -r`) and `r|(1 + U + U²) = 0` (as
`(1 - S)(1 + U + U²) ∈ (1 - T) ℚ[M₂(ℤ)]` modulo `±1`). By (A),
`(1 - S)ξ ≡ T_n^∞(1 - S) + (1 - T)η`, so
`r|ξ = Δ̃|(1-S)ξ = Δ̃|T_n^∞|(1-S) + Δ̃|(1-T)|η = τ(n) Δ̃|(1-S) = τ(n) r` (`etilde_hecke`,
`etilde_add_one`); two polynomials agreeing on `ℍ` are equal.

## Main results

* `period_mem_W10`: `r ∈ W10`.
* `period_eigen`: `r|ξ = τ(n) r` for `ξ` supported on determinant `n` satisfying (A).
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- `T⁻¹ = [[1, -1], [0, 1]]`. -/
def matTinv : Mat2 := !![1, -1; 0, 1]

/-- `[A] [B] = [A B]`. -/
theorem hk_mul (A B : Mat2) : hk A * hk B = hk (A * B) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) A B).symm

/-- `[1] = 1`. -/
theorem hk_one : hk 1 = 1 := map_one (MonoidAlgebra.of ℚ Mat2)

/-- `(1 - S)(1 + S) ≡ 0` modulo `±1`. -/
theorem pmEq_S : PMEq ((1 - hk matS) * (1 + hk matS)) 0 := by
  have e : matS * matS = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matS, Matrix.mul_apply, Fin.sum_univ_two]
  have : (1 - hk matS) * (1 + hk matS) - 0 = hk 1 - hk (-1) := by
    simp only [mul_add, sub_mul, mul_one, one_mul, hk_mul, e, hk_one, sub_zero]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨1, rfl⟩

/-- `(1 - S)(1 + U + U²) ≡ (1 - T)(-T⁻¹ - S - SU)` modulo `±1`. -/
theorem pmEq_U : PMEq ((1 - hk matS) * (1 + hk matU + hk (matU * matU)))
    ((1 - hk matT) * (-hk matTinv - hk matS - hk (matS * matU))) := by
  have e1 : matT * matS = matU := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matT, matS, matU, Matrix.mul_apply, Fin.sum_univ_two]
  have e2 : matT * (matS * matU) = matU * matU := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matT, matS, matU, Matrix.mul_apply, Fin.sum_univ_two]
  have e3 : matT * matTinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matT, matTinv, Matrix.mul_apply, Fin.sum_univ_two]
  have e4 : matS * (matU * matU) = -matTinv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matTinv, matS, matU, Matrix.mul_apply, Fin.sum_univ_two]
  have : (1 - hk matS) * (1 + hk matU + hk (matU * matU)) -
      (1 - hk matT) * (-hk matTinv - hk matS - hk (matS * matU)) = hk matTinv - hk (-matTinv) := by
    simp only [mul_add, sub_mul, mul_sub, mul_neg, mul_one, one_mul, hk_mul, e1, e2, e3,
      e4, hk_one]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨matTinv, rfl⟩

/-- `det U² = 1`. -/
theorem det_matUU : (matU * matU).det = 1 := by rw [Matrix.det_mul, det_matU]; norm_num

/-- `(F|T_n^∞)(w) = ∑_{ad = n} ∑_{b < d} d¹⁰ F((a w + b)/d)`. -/
theorem faAlg_heckeInfty (n : ℕ) (F : ℂ → ℂ) (w : ℂ) :
    faAlg (heckeInfty n) F w = ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a),
      (((n / a : ℕ) : ℂ)) ^ 10 * F (((a : ℂ) * w + b) / ((n / a : ℕ) : ℂ)) := by
  unfold heckeInfty
  rw [faAlg_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [faAlg_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [faAlg_hk, fa_eq]
  simp only [jj, mob, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Int.cast_natCast, Int.cast_zero,
    zero_mul, zero_add]

/-- `(F|(1 - S))(w) = F(w) - w¹⁰ F(-1/w)`. -/
theorem faAlg_oneSubS (F : ℂ → ℂ) (w : ℂ) :
    faAlg (1 - hk matS) F w = F w - w ^ 10 * F (-1 / w) := by
  rw [faAlg_sub, faAlg_one, faAlg_hk, fa_eq]
  simp [jj, mob, matS]

/-- If `r ∈ V10` agrees on `ℍ` with `Δ̃(z) - z¹⁰ Δ̃(-1/z)`, and `ξ` is supported on matrices of
determinant `n ≥ 1` and satisfies (A), then `algAct ξ r = τ(n) r`. -/
theorem period_eigen {r : ℂ[X]} (hrV : r ∈ V10)
    (hr : ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z)
    (n : ℕ) (ξ : HeckeAlg) (hn : 1 ≤ n) (hS : SupportedDet n ξ) (hA : PropA n ξ) :
    algAct ξ r = tau n • r := by
  obtain ⟨η, hη⟩ := hA
  have hPξ : PosDet ξ := PosDet.of_supportedDet hn hS
  have hF : ∀ w, etilde (w + 1) = etilde w := etilde_add_one
  have h1S : PosDet (1 - hk matS) := PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))
  have hG : ∀ w : ℂ, 0 < w.im → faAlg (1 - hk matS) etilde w = r.eval w := by
    intro w hw
    rw [faAlg_oneSubS, hr w hw]
  have hHecke : ∀ w : ℂ, 0 < w.im → faAlg (heckeInfty n) etilde w = tau n * etilde w := by
    intro w hw
    rw [faAlg_heckeInfty]
    exact etilde_hecke n hn w hw
  apply eq_of_eval_eq_on_upper
  intro z hz
  rw [Polynomial.eval_smul, smul_eq_mul, ← faAlg_eval ξ r hrV z (hPξ.jj hz)]
  have step : faAlg ((1 - hk matS) * ξ) etilde z =
      faAlg (heckeInfty n * (1 - hk matS)) etilde z + faAlg ((1 - hk matT) * η) etilde z := by
    have := faAlg_pmEq hη etilde z
    rw [faAlg_sub] at this
    linear_combination this
  calc faAlg ξ (fun w => r.eval w) z
      = faAlg ξ (faAlg (1 - hk matS) etilde) z :=
        faAlg_congr _ _ _ _ (fun M hM => (hG _ (hPξ.mob hz M hM)).symm)
    _ = faAlg ((1 - hk matS) * ξ) etilde z := (faAlg_mul _ _ _ z (hPξ.jj hz)).symm
    _ = faAlg (heckeInfty n * (1 - hk matS)) etilde z := by
        rw [step, faAlg_one_sub_T_mul η etilde hF z, add_zero]
    _ = faAlg (1 - hk matS) (faAlg (heckeInfty n) etilde) z :=
        faAlg_mul _ _ _ z (h1S.jj hz)
    _ = faAlg (1 - hk matS) (fun w => tau n * etilde w) z :=
        faAlg_congr _ _ _ _ (fun M hM => hHecke _ (h1S.mob hz M hM))
    _ = tau n * faAlg (1 - hk matS) etilde z := faAlg_const_smul _ _ _ _
    _ = tau n * r.eval z := by rw [hG z hz]

/-- If `r ∈ V10` agrees on `ℍ` with `Δ̃(z) - z¹⁰ Δ̃(-1/z)`, then `r ∈ W10`. -/
theorem period_mem_W10 {r : ℂ[X]} (hrV : r ∈ V10)
    (hr : ∀ z : ℂ, 0 < z.im → etilde z - z ^ 10 * etilde (-1 / z) = r.eval z) : r ∈ W10 := by
  have h1S : PosDet (1 - hk matS) := PosDet.one.sub (PosDet.hk (by rw [det_matS]; norm_num))
  have hG : ∀ w : ℂ, 0 < w.im → faAlg (1 - hk matS) etilde w = r.eval w := by
    intro w hw
    rw [faAlg_oneSubS, hr w hw]
  have hF : ∀ w, etilde (w + 1) = etilde w := etilde_add_one
  have key : ∀ ξ : HeckeAlg, PosDet ξ → PMEq ((1 - hk matS) * ξ) 0 ∨
      (∃ η, PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * η)) → algAct ξ r = 0 := by
    intro ξ hξ hp
    have : algAct ξ r = algAct ξ r - 0 := by simp
    apply eq_of_eval_eq_on_upper
    intro z hz
    rw [Polynomial.eval_zero, ← faAlg_eval ξ r hrV z (hξ.jj hz)]
    calc faAlg ξ (fun w => r.eval w) z
        = faAlg ξ (faAlg (1 - hk matS) etilde) z :=
          faAlg_congr _ _ _ _ (fun M hM => (hG _ (hξ.mob hz M hM)).symm)
      _ = faAlg ((1 - hk matS) * ξ) etilde z := (faAlg_mul _ _ _ z (hξ.jj hz)).symm
      _ = 0 := by
        rcases hp with hp | ⟨η, hη⟩
        · rw [faAlg_pmEq hp, faAlg_zero]
        · rw [faAlg_pmEq hη, faAlg_one_sub_T_mul η etilde hF z]
  refine ⟨⟨hrV, ?_⟩, ?_⟩
  · change algAct (1 + hk matS) r = 0
    refine key _ (PosDet.one.add (PosDet.hk (by rw [det_matS]; norm_num))) (Or.inl pmEq_S)
  · change algAct (1 + hk matU + hk (matU * matU)) r = 0
    refine key _ ((PosDet.one.add (PosDet.hk (by rw [det_matU]; norm_num))).add
      (PosDet.hk (by rw [det_matUU]; norm_num))) (Or.inr ⟨_, pmEq_U⟩)

end RamanujanPetersson
