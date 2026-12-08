module

public import RamanujanPetersson.Modular.ES.Action
public import RamanujanPetersson.Modular.ES.ES.W10Basis
public import RamanujanPetersson.Modular.ES.ES.Eisenstein
public import RamanujanPetersson.Modular.ES.ES.PeriodPoly
public import RamanujanPetersson.Modular.ES.ES.TauReal
public import RamanujanPetersson.Modular.ES.ES.Conj
public import Mathlib.LinearAlgebra.Trace

/-!
# Eichler–Shimura in weight 12: `tr(T̃_n | W10) = σ₁₁(n) + 2τ(n)` under (A)

Popa–Zagier Prop. 1 (Choie–Zagier; Zagier, *Periods of modular forms and Jacobi theta functions*):
`dim W10 = 3`, with basis `X¹⁰ - 1`, `r_Δ⁺`, `r_Δ⁻` (even/odd parts of the period polynomial
`r_Δ(X) = ∫_0^{i∞} Δ(z)(X - z)¹⁰ dz`). (A) gives `(X¹⁰ - 1)|T̃_n = σ₁₁(n)(X¹⁰ - 1)`
(`X¹⁰ - 1 = 1|(S - 1)` up to sign, `1|(1 - T) = 0`, `1|T_n^∞ = σ₁₁(n)`) and, via the Eichler
integral `Δ̃` (`Δ̃|(1 - S) = r_Δ`, `Δ̃|(1 - T) = 0`, `Δ̃|T_n^∞ = (T_n Δ)~ = τ(n) Δ̃`),
`r_Δ|T̃_n = τ(n) r_Δ`; `T̃_n` commutes with `X ↦ -X`, so `r_Δ^±` are eigenvectors.
`r_Δ⁺ ∉ ℂ(X¹⁰ - 1)` and `r_Δ⁻ ≠ 0` because `∫_0^∞ Δ(it) tʲ dt > 0` (`Δ(it) > 0`).

## Main results

* `trace_W10_eq_sigma_add_tau`: `tr(algAct ξ | W10) = σ₁₁(n) + 2τ(n)` for `ξ` supported on
  determinant `n`, satisfying (A) and preserving `W10`.
-/

@[expose] public section

namespace RamanujanPetersson

open Polynomial

/-- Eichler–Shimura with Hecke equivariance in weight 12: if `ξ ∈ ℚ[M₂(ℤ)]` is supported on
matrices of determinant `n ≥ 1`, satisfies Popa–Zagier's property (A), and maps `W10` to itself,
then the trace of `algAct ξ` on `W10` is `σ₁₁(n) + 2τ(n)`. -/
theorem trace_W10_eq_sigma_add_tau (n : ℕ) (hn : 1 ≤ n) (ξ : HeckeAlg) (hS : SupportedDet n ξ)
    (hA : PropA n ξ) (hW : ∀ P ∈ W10, algAct ξ P ∈ W10) :
    LinearMap.trace ℂ W10 ((algAct ξ).restrict hW) =
      (ArithmeticFunction.sigma 11 n : ℂ) + 2 * tau n := by
  obtain ⟨r, hrW, hrE, hrc⟩ := exists_period_poly
  have hre : algAct ξ r = tau n • r := hrE n ξ hn hS hA
  have hrb : algAct ξ (conjPoly r) = tau n • conjPoly r := by
    rw [algAct_conj, hre]
    have : conjPoly (tau n • r) = (starRingEnd ℂ) (tau n) • conjPoly r := by
      ext k; simp [conjPoly]
    rw [this]
    have h0 : (starRingEnd ℂ) (tau n) = tau n := Complex.conj_eq_iff_im.mpr (tau_im_eq_zero n)
    rw [h0]
  have hp0 := algAct_p0 n hn ξ hS hA
  let v : Fin 3 → W10 := ![⟨X ^ 10 - 1, p0_mem_W10⟩, ⟨r, hrW⟩, ⟨conjPoly r, conjPoly_mem_W10 hrW⟩]
  let μ : Fin 3 → ℂ := ![(ArithmeticFunction.sigma 11 n : ℂ), tau n, tau n]
  have hv : ∀ i, (algAct ξ).restrict hW (v i) = μ i • v i := by
    intro i
    apply Subtype.ext
    fin_cases i
    · simpa [v, μ] using hp0
    · simpa [v, μ] using hre
    · simpa [v, μ] using hrb
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : g 0 • (X ^ 10 - 1 : ℂ[X]) + g 1 • r + g 2 • conjPoly r = 0 := by
      have := congrArg Subtype.val hg
      simpa [Fin.sum_univ_three, v] using this
    obtain ⟨c1, hc1, e1⟩ := hrc 1 (by norm_num)
    obtain ⟨c2, hc2, e2⟩ := hrc 2 (by norm_num)
    have k9 := congrArg (fun P => P.coeff 9) hg'
    have k8 := congrArg (fun P => P.coeff 8) hg'
    have k10 := congrArg (fun P => P.coeff 10) hg'
    simp only [coeff_add, AddMonoidAlgebra.coeff_smul_apply, coeff_zero, smul_eq_mul,
      coeff_sub, coeff_X_pow, coeff_one,
      conjPoly, coeff_map] at k9 k8 k10
    norm_num at k9 k8 k10 e1 e2
    rw [e1] at k9
    rw [e2] at k8
    obtain ⟨c0, hc0, e0⟩ := hrc 0 (by norm_num)
    rw [Nat.sub_zero] at e0
    rw [e0] at k10
    simp only [Fin.isValue, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_neg,
      pow_zero, one_mul, map_neg] at k9 k8 k10
    have hc1' : (c1 : ℂ) ≠ 0 := by exact_mod_cast hc1.ne'
    have hc2' : (c2 : ℂ) ≠ 0 := by exact_mod_cast hc2.ne'
    have h12 : g 2 = g 1 := by
      have : (g 1 - g 2) * (Complex.I * c1) = 0 := by linear_combination k9
      rcases mul_eq_zero.mp this with h | h
      · linear_combination -h
      · exact absurd h (mul_ne_zero Complex.I_ne_zero hc1')
    have h1 : g 1 = 0 := by
      rw [h12] at k8
      have : g 1 * c2 = 0 := by linear_combination (1/2 : ℂ) * k8
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd h hc2'
    have h2 : g 2 = 0 := by rw [h12, h1]
    have h0 : g 0 = 0 := by rw [h1, h2] at k10; simpa using k10
    intro i; fin_cases i <;> simpa
  have hcard : Fintype.card (Fin 3) = Module.finrank ℂ W10 := by simp [finrank_W10]
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have : ∀ i, (LinearMap.toMatrix b b ((algAct ξ).restrict hW)) i i = μ i := by
    intro i
    rw [LinearMap.toMatrix_apply]
    have hb : b i = v i := by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
    rw [hb, hv, map_smul]
    simp [← hb]
  simp only [Matrix.diag, this, Fin.sum_univ_three, μ]
  simp
  ring

end RamanujanPetersson
