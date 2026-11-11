module

public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.Gamma0.Modular.Level.ClassSumAux

/-!
# The class sum with level structure

Let `ξ ∈ ℚ[M₂(ℤ)]` be supported on matrices of determinant `m ≥ 1` and satisfy property (C)
(`PropC m ξ`): for every `M₀` of determinant `m`, the coefficients of `ξ` summed over the
`±SL₂(ℤ)`-conjugacy class of `M₀` give the Popa–Zagier weight `pzWeight M₀`. Then
`∑_M ξ(M) g(M) = ∑_C pzWeight(C) g(C)`, over the classes `C` of determinant `m`, for every function
`g` constant on these classes. For even `w`, `g(M) = symTrace w (tr M) m · fixN N (s • M)` (`gfun`)
is such a function. The classes of nonzero weight are:

* elliptic (`t² < 4m`, weight `-1/|Γ_M|`, `Γ_M` the centraliser of `M` in `PSL₂(ℤ)`): the
  `SL₂(ℤ)`-classes of trace `t` and determinant `m` correspond to the reduced positive definite
  forms `[a, b, c]` with `4ac - b² = 4m - t²` (via `formMat t`) and to the negative definite ones;
  the latter give the matrices `-formMat (-t) a b c`, so the `±`-classes contribute
  `-∑_{|t| ≤ 2m} symTrace w t m · HNs N s t m`;
* split hyperbolic (weight `1`): the classes of `[[a, b], [0, d]]` with `ad = m`, `a > d > 0` and
  `0 ≤ b < a - d` (each such class also has upper triangular representatives with diagonal
  `(d, a)`), which contribute `hypN N w s m`;
* scalar `e I` (`m = e²`, weight `1/6`), which contributes `scalN N w s m`.

## Main results

* `sum_coeff_fixN`: for `N ≥ 3` and even `w`, `∑_M ξ(M) · symTrace w (tr M) m · fixN N (s • M)`
  equals `-∑_{|t| ≤ 2m} symTrace w t m · HNs N s t m + hypN N w s m + scalN N w s m`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset

/-- For `N ≥ 3`, even `w`, `m ≥ 1` and `ξ ∈ ℚ[M₂(ℤ)]` supported on matrices of determinant `m` with
property (C) (`PropC m ξ`): `∑_M ξ(M) · symTrace w (tr M) m · fixN N (s • M)`, over `M` in the
support of `ξ`, equals
`-∑_{|t| ≤ 2m} symTrace w t m · HNs N s t m + hypN N w s m + scalN N w s m`. -/
theorem sum_coeff_fixN (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (s : ℕ) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hC : PropC m ξ) :
    ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) * (symTrace w M.trace m : ℂ) * (fixN N ((s : ℤ) • M) : ℂ) =
      -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m), (symTrace w t m : ℂ) * (HNs N s t m : ℂ) +
        hypN N w s m + scalN N w s m := by
  classical
  have hg : ∀ M M' : Mat2, PMConj M M' → gfun N w m s M' = gfun N w m s M :=
    fun M M' h => gfun_pmConj N w hw m s h
  have hC' : ∀ M₀ : Mat2, M₀.det = m →
      ∑ M ∈ ξ.coeff.support with PMConj M₀ M, (ξ.coeff M : ℂ) = (pzWeight M₀ : ℂ) := by
    intro M₀ h
    rw [← hC M₀ h]
    push_cast
    rfl
  set B : ℕ := ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * m with hB
  have hmaps : ∀ M ∈ ξ.coeff.support, M.trace.natAbs ∈ Finset.range (B + 1) := by
    intro M hM
    have : M.trace.natAbs ≤ ξ.coeff.support.sup (fun M => M.trace.natAbs) :=
      Finset.le_sup (f := fun M => M.trace.natAbs) hM
    simp only [Finset.mem_range]; omega
  have step1 : ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * (symTrace w M.trace m : ℂ) *
      (fixN N ((s : ℤ) • M) : ℂ) = ∑ t ∈ Finset.range (B + 1),
        ∑ M ∈ ξ.coeff.support with M.trace.natAbs = t, (ξ.coeff M : ℂ) * gfun N w m s M := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun M _ => ?_
    unfold gfun; ring
  have step2 : ∀ t ∈ Finset.range (B + 1),
      ∑ M ∈ ξ.coeff.support with M.trace.natAbs = t, (ξ.coeff M : ℂ) * gfun N w m s M =
        (-((symTrace w t m : ℂ) * HNs N s t m +
          if t = 0 then 0 else (symTrace w (-(t : ℤ)) m : ℂ) * HNs N s (-(t : ℤ)) m)) +
        (∑ d ∈ hypSet m t, ∑ b ∈ Finset.range (m / d - d),
          gfun N w m s (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b)) +
        (if t = 2 * Nat.sqrt m ∧ IsSquare m then
          (1 / 6 : ℂ) * gfun N w m s (scalRep (Nat.sqrt m : ℤ)) else 0) := by
    intro t _
    rw [fiber_sum m hm1 ξ.coeff.support (fun M => (ξ.coeff M : ℂ)) (gfun N w m s) hS hg hC' t,
      ell_term N w hw m s t]
  rw [step1, Finset.sum_congr rfl step2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hyp_total_sum N w m s B (by omega), scal_total_sum N w m s B (by omega)]
  congr 2
  rw [Finset.sum_neg_distrib]
  congr 1
  have hsplit := Icc_sum_split (fun t : ℤ => (symTrace w t m : ℂ) * (HNs N s t m : ℂ)) (2 * m)
  push_cast at hsplit
  rw [hsplit]
  refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) ?_ |>.symm
  intro t _ ht
  simp only [Finset.mem_range, not_lt] at ht
  have hbig : 4 * (m : ℤ) ≤ (t : ℤ) ^ 2 := by
    have : (2 * m + 1 : ℤ) ≤ t := by exact_mod_cast ht
    nlinarith
  have h1 : (HNs N s (t : ℤ) m : ℂ) = 0 := HNs_eq_zero_cs N s _ m hbig
  have h2 : (HNs N s (-(t : ℤ)) m : ℂ) = 0 := HNs_eq_zero_cs N s _ m (by rw [neg_sq]; exact hbig)
  simp [h1, h2]

end RamanujanPeterssonGeneral
