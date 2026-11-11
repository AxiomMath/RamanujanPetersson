module

public import RamanujanPetersson.EllipticCurve.Hasse.FrobSub
public import Mathlib.FieldTheory.Finite.Basic

/-!
# The gcd of the numerator and the denominator of `x(Ψ - P₀)`

Let `q = #F` be odd and `f = X³ + a X + b`. For `c ∈ F`, `nPoly(c) = 2 f(c) (1 + f(c)^((q-1)/2))`
and `nPoly'(c) = f'(c) (1 + f(c)^((q-1)/2))`. Hence `c` is a root of `gcd(nPoly, (X^q - X)²)` of
multiplicity `2` if `f(c)` is a non-square, `1` if `f(c) = 0` (then `f'(c) ≠ 0`, as
`4a³ + 27b² ≠ 0`), and `0` otherwise.

## Main results

* `natDegree_nPoly`: `deg nPoly = 2q + 1`.
* `natDegree_gcd_nPoly`: `deg gcd(nPoly, (X^q - X)²) = 2M + Z`, where `M` is the number of `c ∈ F`
  with `f(c)` a non-square and `Z` the number of roots of `f` in `F`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F)

omit [DecidableEq F] in
/-- A finite field of odd cardinality has at least `3` elements. -/
theorem card_ge_three (hq : Odd (Fintype.card F)) : 3 ≤ Fintype.card F := by
  have := Fintype.one_lt_card (α := F)
  obtain ⟨k, hk⟩ := hq
  omega

omit [Fintype F] [DecidableEq F] in
/-- `deg (X³ + a X + b) ≤ 3`. -/
theorem natDegree_fPoly_le : (fPoly a b).natDegree ≤ 3 := by
  unfold fPoly; compute_degree

omit [DecidableEq F] in
/-- For `q = #F` odd and `q ≥ 3`, `deg nPoly = 2q + 1`. -/
theorem natDegree_nPoly (hq3 : 3 ≤ Fintype.card F) (hq : Odd (Fintype.card F)) :
    (nPoly a b).natDegree = 2 * Fintype.card F + 1 := by
  obtain ⟨k, hk⟩ := hq
  have hk' : (Fintype.card F - 1) / 2 = k := by omega
  have hf : (2 * fPoly a b * fPoly a b ^ ((Fintype.card F - 1) / 2)).natDegree ≤
      2 * Fintype.card F := by
    rw [hk']
    have h1 : (fPoly a b ^ k).natDegree ≤ 3 * k :=
      (natDegree_pow_le).trans (by have := natDegree_fPoly_le a b; nlinarith)
    have h2 : (2 * fPoly a b).natDegree ≤ 3 := by
      refine (natDegree_mul_le).trans ?_
      have := natDegree_fPoly_le a b
      have : (2 : F[X]).natDegree ≤ 0 := by compute_degree
      omega
    have := natDegree_mul_le (p := 2 * fPoly a b) (q := fPoly a b ^ k)
    omega
  have hrest : (nPoly a b - X ^ (2 * Fintype.card F + 1)).natDegree < 2 * Fintype.card F + 1 := by
    have : nPoly a b - X ^ (2 * Fintype.card F + 1) = X ^ (Fintype.card F + 2) +
        C a * X ^ Fintype.card F + C a * X + 2 * C b +
        2 * fPoly a b * fPoly a b ^ ((Fintype.card F - 1) / 2) := by
      unfold nPoly; ring
    rw [this]
    have e1 : (X ^ (Fintype.card F + 2) : F[X]).natDegree ≤ 2 * Fintype.card F := by
      rw [natDegree_X_pow]; omega
    have e2 : (C a * X ^ Fintype.card F).natDegree ≤ 2 * Fintype.card F :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
    have e3 : (C a * X : F[X]).natDegree ≤ 2 * Fintype.card F :=
      (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; omega)
    have e4 : (2 * C b : F[X]).natDegree ≤ 2 * Fintype.card F := by
      refine (natDegree_mul_le).trans ?_
      have : (2 : F[X]).natDegree ≤ 0 := by compute_degree
      rw [natDegree_C]; omega
    have := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le e1 e2) e3) e4) hf
    omega
  have := natDegree_add_eq_left_of_natDegree_lt (p := (X ^ (2 * Fintype.card F + 1) : F[X]))
    (q := nPoly a b - X ^ (2 * Fintype.card F + 1)) (by rwa [natDegree_X_pow])
  rw [natDegree_X_pow] at this
  rw [show nPoly a b = X ^ (2 * Fintype.card F + 1) + (nPoly a b - X ^ (2 * Fintype.card F + 1))
    by ring]
  exact this

omit [DecidableEq F] in
/-- For `q = #F` odd and `c ∈ F`, `nPoly(c) = 2 f(c) (1 + f(c)^(q / 2))`, where
`q / 2 = (q - 1) / 2`. -/
theorem eval_nPoly (hq : Odd (Fintype.card F)) (c : F) :
    (nPoly a b).eval c =
      2 * (fPoly a b).eval c * (1 + (fPoly a b).eval c ^ (Fintype.card F / 2)) := by
  have hk : (Fintype.card F - 1) / 2 = Fintype.card F / 2 := by
    obtain ⟨k, hk⟩ := hq; omega
  have hc : c ^ Fintype.card F = c := FiniteField.pow_card c
  have e1 : c ^ (2 * Fintype.card F + 1) = c ^ 3 := by
    rw [pow_succ, pow_mul', hc]; ring
  have e2 : c ^ (Fintype.card F + 2) = c ^ 3 := by
    rw [pow_add, hc]; ring
  unfold nPoly
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, hk, e1, e2, hc]
  simp only [fPoly, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  ring

omit [DecidableEq F] in
/-- For `q = #F` odd and `c ∈ F`, `nPoly'(c) = f'(c) (1 + f(c)^(q / 2))`, where
`q / 2 = (q - 1) / 2`. -/
theorem eval_derivative_nPoly (hq : Odd (Fintype.card F)) (c : F) :
    (derivative (nPoly a b)).eval c =
      (derivative (fPoly a b)).eval c * (1 + (fPoly a b).eval c ^ (Fintype.card F / 2)) := by
  obtain ⟨k, hk⟩ := hq
  have hk1 : (Fintype.card F - 1) / 2 = k := by omega
  have hk2 : Fintype.card F / 2 = k := by omega
  have hq0 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  have hc : c ^ Fintype.card F = c := FiniteField.pow_card c
  have hk0 : 1 ≤ k := by have := Fintype.one_lt_card (α := F); omega
  have e1 : c ^ (2 * Fintype.card F) = c ^ 2 := by rw [pow_mul', hc]
  have e2 : c ^ (Fintype.card F + 1) = c ^ 2 := by rw [pow_succ, hc]; ring
  have hfk : (fPoly a b ^ k) = fPoly a b * fPoly a b ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq1 : ((2 * k : ℕ) : F) = -1 := by
    have : Fintype.card F = 2 * k + 1 := hk
    have h := hq0; rw [this] at h; push_cast at h ⊢; linear_combination h
  unfold nPoly
  rw [hk1]
  simp only [derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C,
    eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat, 
    derivative_ofNat, zero_mul, zero_add, add_zero, mul_one, mul_zero]
  have hD : (derivative (fPoly a b)).eval c = 3 * c ^ 2 + a := by
    simp [fPoly]; norm_num
  have hv : (fPoly a b).eval c * (fPoly a b).eval c ^ (k - 1) = (fPoly a b).eval c ^ k := by
    rw [← pow_succ']; congr 1; omega
  rw [hk2]
  simp only [Nat.add_sub_cancel, show Fintype.card F + 2 - 1 = Fintype.card F + 1 by omega,
    e1, e2]
  push_cast
  simp only [hq0]
  rw [hD]
  have hq1' : 2 * (k : F) = -1 := by exact_mod_cast hq1
  linear_combination ((3 * c ^ 2 + a) * (fPoly a b).eval c ^ k) * hq1' +
    (2 * (k : F) * (3 * c ^ 2 + a)) * hv

omit [Fintype F] [DecidableEq F] in
/-- If `2 ≠ 0`, `3 ≠ 0` and `4a³ + 27b² ≠ 0` in `F`, then `f = X³ + a X + b` and its derivative
have no common root in `F`. -/
theorem fPoly_separable (_h2 : (2 : F) ≠ 0) (_h3 : (3 : F) ≠ 0) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (c : F) (hc : (fPoly a b).eval c = 0) : (derivative (fPoly a b)).eval c ≠ 0 := by
  intro hd
  simp only [fPoly, derivative_add, derivative_mul, derivative_pow, derivative_X, derivative_C,
    eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_zero] at hc hd
  have ha : a = -3 * c ^ 2 := by push_cast at hd; linear_combination hd
  have hb : b = 2 * c ^ 3 := by push_cast at hd hc; linear_combination hc - c * hd
  apply hΔ
  rw [ha, hb]; ring

omit [DecidableEq F] in
/-- Every `c ∈ F` is a simple root of `X^q - X`, where `q = #F`. -/
theorem rootMultiplicity_X_pow_card_sub_X (c : F) :
    rootMultiplicity c (X ^ Fintype.card F - X : F[X]) = 1 := by
  classical
  rw [← count_roots, FiniteField.roots_X_pow_card_sub_X]
  exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ c)

omit [DecidableEq F] in
/-- `X^q - X ≠ 0`, where `q = #F`. -/
theorem X_pow_card_sub_X_ne_zero : (X ^ Fintype.card F - X : F[X]) ≠ 0 := by
  intro h
  have := FiniteField.X_pow_card_sub_X_natDegree_eq F (p := Fintype.card F)
    Fintype.one_lt_card
  rw [h] at this
  simp at this
  have := Fintype.one_lt_card (α := F)
  omega

omit [DecidableEq F] in
/-- Every `c ∈ F` is a root of multiplicity `2` of `(X^q - X)²`, where `q = #F`. -/
theorem rootMultiplicity_sq (c : F) :
    rootMultiplicity c ((X ^ Fintype.card F - X : F[X]) ^ 2) = 2 := by
  rw [pow_two, rootMultiplicity_mul (mul_ne_zero X_pow_card_sub_X_ne_zero X_pow_card_sub_X_ne_zero),
    rootMultiplicity_X_pow_card_sub_X]

omit [DecidableEq F] in
/-- `(X^q - X)²` splits over `F`, where `q = #F`. -/
theorem splits_sq : ((X ^ Fintype.card F - X : F[X]) ^ 2).Splits := by
  refine Splits.pow ?_ 2
  rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
    FiniteField.X_pow_card_sub_X_natDegree_eq F Fintype.one_lt_card]
  simp

omit [Fintype F] [DecidableEq F] in
/-- If `2 ≠ 0` in `F`, then the characteristic of `F` is not `2`. -/
theorem ringChar_ne_two (h2 : (2 : F) ≠ 0) : ringChar F ≠ 2 := by
  intro h
  apply h2
  have := ringChar.Nat.cast_ringChar (R := F)
  rw [h] at this
  simpa using this

/-- In characteristic `≠ 2, 3`, with `4a³ + 27b² ≠ 0` and `q = #F` odd,
`deg gcd(nPoly, (X^q - X)²) = 2M + Z`, where `M` is the number of `c ∈ F` with `f(c)` nonzero and
not a square and `Z` the number of `c ∈ F` with `f(c) = 0`. -/
theorem natDegree_gcd_nPoly (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hq : Odd (Fintype.card F)) :
    (EuclideanDomain.gcd (nPoly a b) ((X ^ Fintype.card F - X) ^ 2)).natDegree =
      2 * Fintype.card {c : F // (fPoly a b).eval c ≠ 0 ∧ ¬ IsSquare ((fPoly a b).eval c)} +
        Fintype.card {c : F // (fPoly a b).eval c = 0} := by
  have hq3 := card_ge_three (F := F) hq
  have hN0 : nPoly a b ≠ 0 := by
    intro h
    have := natDegree_nPoly a b hq3 hq
    rw [h] at this
    simp at this
  have hD0 : ((X ^ Fintype.card F - X : F[X]) ^ 2) ≠ 0 := pow_ne_zero _ X_pow_card_sub_X_ne_zero
  set g := EuclideanDomain.gcd (nPoly a b) ((X ^ Fintype.card F - X) ^ 2) with hg
  have hgN : g ∣ nPoly a b := EuclideanDomain.gcd_dvd_left _ _
  have hgD : g ∣ (X ^ Fintype.card F - X : F[X]) ^ 2 := EuclideanDomain.gcd_dvd_right _ _
  have hg0 : g ≠ 0 := by
    intro h; rw [h] at hgD; exact hD0 (zero_dvd_iff.1 hgD)
  have hmg : ∀ c, rootMultiplicity c g = min (rootMultiplicity c (nPoly a b)) 2 := by
    intro c
    apply le_antisymm
    · exact le_min (rootMultiplicity_le_rootMultiplicity_of_dvd hN0 hgN c)
        ((rootMultiplicity_le_rootMultiplicity_of_dvd hD0 hgD c).trans (rootMultiplicity_sq c).le)
    · rw [le_rootMultiplicity_iff hg0]
      refine EuclideanDomain.dvd_gcd ?_ ?_
      · exact (pow_dvd_pow _ (min_le_left _ _)).trans (pow_rootMultiplicity_dvd _ _)
      · exact (pow_dvd_pow _ (min_le_right _ _)).trans
          ((le_rootMultiplicity_iff hD0).1 (rootMultiplicity_sq c).ge)
  have hk1 : 1 ≤ Fintype.card F / 2 := by obtain ⟨k, hk⟩ := hq; omega
  have hm : ∀ c, rootMultiplicity c g =
      if (fPoly a b).eval c = 0 then 1 else if IsSquare ((fPoly a b).eval c) then 0 else 2 := by
    intro c
    rw [hmg]
    have hev := eval_nPoly a b hq c
    have hdev := eval_derivative_nPoly a b hq c
    by_cases h0 : (fPoly a b).eval c = 0
    · rw [ite_eq_left h0]
      have hroot : (nPoly a b).IsRoot c := by simp [IsRoot, hev, h0]
      have hpos := (rootMultiplicity_pos hN0).2 hroot
      have hnot : ¬ 1 < rootMultiplicity c (nPoly a b) := by
        rw [one_lt_rootMultiplicity_iff_isRoot hN0]
        rintro ⟨-, h⟩
        simp only [IsRoot, hdev, h0, zero_pow (by omega : Fintype.card F / 2 ≠ 0), add_zero,
          mul_one] at h
        exact fPoly_separable a b h2 h3 hΔ c h0 h
      omega
    · rw [ite_eq_right h0]
      have hd := FiniteField.pow_dichotomy (ringChar_ne_two h2) h0
      have hsq := FiniteField.isSquare_iff (ringChar_ne_two h2) h0
      by_cases hs : IsSquare ((fPoly a b).eval c)
      · rw [ite_eq_left hs]
        have h1 := hsq.1 hs
        have hnr : ¬ (nPoly a b).IsRoot c := by
          simp only [IsRoot, hev, h1]
          have h4 : (2 : F) * (fPoly a b).eval c * (1 + 1) ≠ 0 :=
            mul_ne_zero (mul_ne_zero h2 h0) (by rw [one_add_one_eq_two]; exact h2)
          exact h4
        rw [rootMultiplicity_eq_zero hnr]; simp
      · rw [ite_eq_right hs]
        have hm1 : (fPoly a b).eval c ^ (Fintype.card F / 2) = -1 := by
          rcases hd with h | h
          · exact absurd (hsq.2 h) hs
          · exact h
        have hroot : (nPoly a b).IsRoot c := by simp [IsRoot, hev, hm1]
        have hroot' : (derivative (nPoly a b)).IsRoot c := by simp [IsRoot, hdev, hm1]
        have := (one_lt_rootMultiplicity_iff_isRoot hN0).2 ⟨hroot, hroot'⟩
        omega
  have hspl : g.Splits := Splits.of_dvd (splits_sq (F := F)) hD0 hgD
  rw [hspl.natDegree_eq_card_roots, ← Multiset.sum_count_eq_card (s := Finset.univ)
    (fun x _ => Finset.mem_univ x)]
  simp_rw [count_roots, hm]
  have e : ∀ c : F,
      (if (fPoly a b).eval c = 0 then 1 else if IsSquare ((fPoly a b).eval c) then 0 else 2) =
        (if (fPoly a b).eval c ≠ 0 ∧ ¬ IsSquare ((fPoly a b).eval c) then 2 else 0) +
          (if (fPoly a b).eval c = 0 then 1 else 0) := by
    intro c
    by_cases h0 : (fPoly a b).eval c = 0 <;> by_cases hs : IsSquare ((fPoly a b).eval c) <;>
      simp [h0, hs]
  simp_rw [e]
  rw [Finset.sum_add_distrib, Fintype.card_subtype, Fintype.card_subtype, Finset.card_filter,
    Finset.card_filter, Finset.mul_sum]
  simp

end RamanujanPetersson.Hasse
