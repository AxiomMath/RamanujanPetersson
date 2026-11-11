module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Defs
public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.TowerPrimAux
public import RamanujanPetersson.Gamma0.Defs
public import RamanujanPetersson.EllipticCurve.SymTrace
public import RamanujanPetersson.Modular.Deuring.PrimForms
public import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

/-!
# Vanishing and size of the terms of the trace comparison

## Main results

* `HNs_eq_zero_of_nonpos`: `HNs N s t n = 0` when `t² ≥ 4n`.
* `ellN_eq_HNs_of_not_dvd`: `ellN N p n t = HNs N 1 t pⁿ` for `p ∤ t`.
* `ellN_eq_zero_of_le`: `ellN N p n t = 0` when `t² ≥ 4pⁿ`.
* `traceFrob_sq_le`: Hasse's bound `a_W² ≤ 4pⁿ` for an equation over `F_{pⁿ}` with `Δ ≠ 0`.
* `abs_symTr_le`: `|symTr (w + 2) pⁿ t| ≤ (w + 1) (pⁿ)^(w/2)` for `t² ≤ 4pⁿ`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- `HNs N s t n = 0` when `4n - t² ≤ 0`. -/
theorem HNs_eq_zero_of_nonpos (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ)
    (h : 4 * (n : ℤ) - t ^ 2 ≤ 0) : HNs N s t n = 0 := by
  unfold HNs
  refine Finset.sum_eq_zero fun x hx => ?_
  simp only [mem_filter, mem_product, mem_Icc] at hx
  omega

/-- For `p ∤ t`, `ellN` is `HNs N 1 t pⁿ`. -/
theorem ellN_eq_HNs_of_not_dvd (N : ℕ) [NeZero N] (p n : ℕ) (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    ellN N p n t = HNs N 1 t (p ^ n) := by
  unfold ellN
  rw [ite_eq_right (fun h => ht h.1), sub_zero]

/-- `ellN = 0` when `t² ≥ 4pⁿ`. -/
theorem ellN_eq_zero_of_le (N : ℕ) [NeZero N] (p : ℕ) [Fact p.Prime] (n : ℕ) (t : ℤ)
    (h : 4 * (p : ℤ) ^ n ≤ t ^ 2) : ellN N p n t = 0 := by
  unfold ellN
  rw [HNs_eq_zero_of_nonpos N 1 t (p ^ n) (by push_cast; omega)]
  split_ifs with hc
  · obtain ⟨⟨k, hk⟩, hn⟩ := hc
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [HNs_eq_zero_of_nonpos N p (t / p) (p ^ (m + 2 - 2))]
    · simp
    · have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      have e : t / (p : ℤ) = k := by rw [hk]; exact Int.mul_ediv_cancel_left _ hp.ne'
      rw [e]
      subst hk
      have h2 : 4 * (p : ℤ) ^ (m + 2) ≤ ((p : ℤ) * k) ^ 2 := h
      have h3 : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * (p : ℤ) ^ m := by ring
      have h4 : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := by ring
      rw [h3, h4] at h2
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have : 4 * (p : ℤ) ^ m ≤ k ^ 2 := by nlinarith
      simp only [Nat.add_sub_cancel]
      push_cast
      omega
  · simp

/-- Hasse's bound: for `n ≥ 1` and `a ∈ F_{pⁿ}⁵` whose Weierstrass curve `W` has `Δ ≠ 0`,
`traceFrob W ^ 2 ≤ 4pⁿ`. -/
theorem traceFrob_sq_le (p n : ℕ) [Fact p.Prime] (a : Fin 5 → GaloisField p n)
    (h : (weierstrassOfCoeffs a).Δ ≠ 0) (hn : 1 ≤ n) :
    traceFrob (weierstrassOfCoeffs a) ^ 2 ≤ 4 * (p : ℤ) ^ n := by
  haveI : (weierstrassOfCoeffs a).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩
  have := (weierstrassOfCoeffs a).hasse_bound
  have hc : (Nat.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by
    rw [GaloisField.card p n (by omega)]; push_cast; rfl
  unfold traceFrob
  rw [hc] at this
  have e : (Fintype.card (GaloisField p n) : ℤ) = (p : ℤ) ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact hc
  rw [e]
  nlinarith

/-- `|symTr (w + 2) pⁿ t| ≤ (w + 1) (pⁿ) ^ (w / 2)` for `t² ≤ 4pⁿ`. -/
theorem abs_symTr_le (w p n : ℕ) (t : ℤ) (ht : t ^ 2 ≤ 4 * (p : ℤ) ^ n) :
    |(symTr ((w : ℤ) + 2) (p ^ n) t : ℝ)| ≤ ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  have h := abs_symTrace_le w t ((p ^ n : ℕ) : ℤ) (by positivity) (by push_cast; exact ht)
  have e : symTr ((w : ℤ) + 2) (p ^ n) t = symTrace w t ((p ^ n : ℕ) : ℤ) := by
    unfold symTr
    congr 1
    omega
  rw [e]
  simpa using h

end RamanujanPeterssonGeneral
