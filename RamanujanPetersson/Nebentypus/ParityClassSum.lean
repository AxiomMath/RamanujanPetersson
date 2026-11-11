module

public import RamanujanPetersson.Nebentypus.ParityClassKernel
public import RamanujanPetersson.Gamma0.Modular.Level.ClassSumAux

/-!
# The class sum of the signed fixed-point counts

Let `ξ ∈ ℚ[M₂(ℤ)]` be supported on matrices of determinant `m` and satisfy property (C) of
Popa–Zagier. Since `gfunParity N w m s M = symTrace w (tr M) m · fixNParity N w (s M)` is constant
on `±SL₂(ℤ)`-conjugacy classes, the sum `∑_M ξ(M) symTrace w (tr M) m fixNParity N w (s M)` can be
computed class by class: it is
`-∑_{|t| ≤ 2m} symTrace w t m HNsParity N w s t m + hypNParity N w s m + scalNParity N w s m`, the
elliptic, split hyperbolic and scalar contributions with `fixN` replaced by `fixNParity`.

## Main definitions

* `HNsParity N w s t m`: the sum over the reduced forms `x = [a, b, c]` with `4ac - b² = 4m - t²`
  of `hurwitzWeight a b c · fixNParity N w (s · matOf t x)`.
* `hypNParity N w s m`: the sum over `d ∣ m` with `d² < m` of
  `symTrace w (m/d + d) m ∑_{0 ≤ b < m/d - d} fixNParity N w (s · [[m/d, b], [0, d]])`.
* `scalNParity N w s m`: `symTrace w (2e) m / 6 · fixNParity N w (s e · I)` if `m = e²`, and `0` if
  `m` is not a square.

## Main results

* `sum_coeff_fixNParity`: the class decomposition above, for `N ≥ 3` and `m ≥ 1`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

/-- The sum, over the reduced forms `x = [a, b, c]` with `4ac - b² = 4m - t²`, of
`hurwitzWeight a b c * fixNParity N w (s • matOf t x)`: the level-`N` Hurwitz class number `HNs`
with `fixN` replaced by `fixNParity`. -/
def HNsParity (N : ℕ) [NeZero N] (w s : ℕ) (t : ℤ) (m : ℕ) : ℂ :=
  ∑ x ∈ redForms (4 * m - t ^ 2),
    (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
      fixNParity N w ((s : ℤ) • matOf t x)

/-- The split hyperbolic contribution: the sum over `d ∣ m` with `d² < m` of
`symTrace w (m/d + d) m * ∑_{0 ≤ b < m/d - d} fixNParity N w (s • [[m/d, b], [0, d]])`. -/
def hypNParity (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  ∑ d ∈ m.divisors.filter (fun d => d * d < m),
    (symTrace w ((m / d : ℕ) + d) m : ℂ) *
      ∑ b ∈ Finset.range (m / d - d),
        fixNParity N w
          ((s : ℤ) • !![((m / d : ℕ) : ℤ), (b : ℤ); 0, (d : ℤ)])

/-- The scalar contribution: `symTrace w (2e) m / 6 * fixNParity N w ((s e) • 1)` if `m = e²`, and
`0` if `m` is not a square. -/
def scalNParity (N : ℕ) [NeZero N] (w s m : ℕ) : ℂ :=
  if IsSquare m then
    (1 / 6 : ℂ) *
      (symTrace w (2 * Nat.sqrt m) m : ℂ) *
      fixNParity N w (((s * Nat.sqrt m : ℕ) : ℤ) • (1 : Mat2))
  else 0

/-- `HNsParity N w s t m = 0` when `4m ≤ t²`. -/
lemma HNsParity_eq_zero (N : ℕ) [NeZero N] (w s : ℕ)
    (t : ℤ) (m : ℕ) (h : 4 * (m : ℤ) ≤ t ^ 2) :
    HNsParity N w s t m = 0 := by
  unfold HNsParity
  rw [redForms_eq_empty _ (by linarith)]
  simp

/-- For a reduced form `x` with `4ac - b² = 4m - t²`,
`gfunParity N w m s (matOf t x) = symTrace w t m * fixNParity N w (s • matOf t x)` and
`gfunParity N w m s (matOf t (negF x)) = symTrace w (-t) m * fixNParity N w (s • matOf (-t) x)`.
-/
lemma gfunParity_matOf (N : ℕ) [NeZero N] (w m s t : ℕ)
    (x : QF) (hx : x ∈ redForms (4 * m - (t : ℤ) ^ 2)) :
    gfunParity N w m s (matOf t x) =
        (symTrace w t m : ℂ) *
          fixNParity N w ((s : ℤ) • matOf t x) ∧
    gfunParity N w m s (matOf t (negF x)) =
        (symTrace w (-(t : ℤ)) m : ℂ) *
          fixNParity N w ((s : ℤ) • matOf (-(t : ℤ)) x) := by
  have hpos : 0 < 4 * (m : ℤ) - (t : ℤ) ^ 2 := by
    by_contra hcon
    rw [redForms_eq_empty _ (by omega)] at hx
    simp at hx
  have ht : (t : ℤ) ^ 2 < 4 * m := by omega
  have hpar := (ell_hfacts m t ht x hx).2.2.2
  constructor
  · unfold gfunParity
    rw [ell_htrp m t ht x hx]
  · unfold gfunParity
    rw [ell_htrm m t ht x hx, matOf_negF_eq t x hpar,
      smul_neg, fixNParity_neg, symTrace_neg_parity]
    ring

/-- The elliptic terms of trace `±t`: the sum, over the reduced forms `x` with
`4ac - b² = 4m - t²`, of `hurwitzWeight a b c` times
`gfunParity N w m s (matOf t x) + gfunParity N w m s (matOf t (negF x))` (the second term only for
`t ≠ 0`) is `symTrace w t m * HNsParity N w s t m + symTrace w (-t) m * HNsParity N w s (-t) m`
(the second term only for `t ≠ 0`). -/
lemma ell_termParity (N : ℕ) [NeZero N] (w m s t : ℕ) :
    -(∑ x ∈ redForms (4 * m - (t : ℤ) ^ 2),
        (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
          (gfunParity N w m s (matOf t x) +
            if t = 0 then 0 else
              gfunParity N w m s (matOf t (negF x)))) =
      -((symTrace w t m : ℂ) * HNsParity N w s t m +
        if t = 0 then 0 else
          (symTrace w (-(t : ℤ)) m : ℂ) *
            HNsParity N w s (-(t : ℤ)) m) := by
  unfold HNsParity
  rw [neg_sq]
  congr 1
  by_cases ht : t = 0
  · simp only [ite_eq_left ht, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(gfunParity_matOf N w m s t x hx).1]
    ring
  · simp only [ite_eq_right ht, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(gfunParity_matOf N w m s t x hx).1,
      (gfunParity_matOf N w m s t x hx).2]
    ring

/-- For `B ≥ 2m`, the sum of `gfunParity N w m s [[m/d, b], [0, d]]` over `0 ≤ t ≤ B`,
`d ∈ hypSet m t` and `0 ≤ b < m/d - d` is `hypNParity N w s m`. -/
lemma hyp_total_sumParity (N : ℕ) [NeZero N]
    (w m s B : ℕ) (hB : 2 * m ≤ B) :
    ∑ t ∈ Finset.range (B + 1),
      ∑ d ∈ hypSet m t,
        ∑ b ∈ Finset.range (m / d - d),
          gfunParity N w m s
            (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b) =
      hypNParity N w s m := by
  classical
  have hset : ∀ t, hypSet m t =
      (m.divisors.filter (fun d => d * d < m)).filter
        (fun d => m / d + d = t) := by
    intro t
    ext d
    simp only [hypSet, Finset.mem_filter]
    tauto
  simp_rw [hset]
  rw [Finset.sum_fiberwise_of_maps_to
    (s := m.divisors.filter (fun d => d * d < m))
    (t := Finset.range (B + 1)) (g := fun d => m / d + d)
    (f := fun d => ∑ b ∈ Finset.range (m / d - d),
      gfunParity N w m s
        (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b))]
  · unfold hypNParity
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold gfunParity
    simp only [hypRep, Matrix.trace_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    simp only [Finset.mem_range]
    have h1 : m / d ≤ m := Nat.div_le_self m d
    have h2 : d ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
    omega

/-- For `B ≥ 2m`, the sum over `0 ≤ t ≤ B` of `gfunParity N w m s (scalRep e) / 6`, the term being
present only when `t = 2e` and `m = e²` (`e = Nat.sqrt m`), is `scalNParity N w s m`. -/
lemma scal_total_sumParity (N : ℕ) [NeZero N]
    (w m s B : ℕ) (hB : 2 * m ≤ B) :
    ∑ t ∈ Finset.range (B + 1),
      (if t = 2 * Nat.sqrt m ∧ IsSquare m then
        (1 / 6 : ℂ) *
          gfunParity N w m s (scalRep (Nat.sqrt m : ℤ))
       else 0) = scalNParity N w s m := by
  unfold scalNParity
  by_cases hsq : IsSquare m
  · simp only [hsq, and_true, ite_true]
    rw [Finset.sum_ite_eq' (Finset.range (B + 1))
      (2 * Nat.sqrt m)]
    have hmem : 2 * Nat.sqrt m ∈ Finset.range (B + 1) := by
      have hsqrt := Nat.sqrt_le_self m
      simp only [Finset.mem_range]
      omega
    rw [ite_eq_left hmem]
    unfold gfunParity
    have e1 :
        (s : ℤ) • scalRep (Nat.sqrt m : ℤ) =
          ((s * Nat.sqrt m : ℕ) : ℤ) • (1 : Mat2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [scalRep]
    have e2 :
        (scalRep (Nat.sqrt m : ℤ)).trace =
          ((2 * Nat.sqrt m : ℕ) : ℤ) := by
      simp [scalRep, Matrix.trace_fin_two]
      ring
    rw [e1, e2]
    ring_nf
    ac_rfl
  · simp [hsq]

/-- Let `N ≥ 3`, `m ≥ 1`, and let `ξ` be supported on matrices of determinant `m` and satisfy
property (C) of Popa–Zagier. Then `∑_M ξ(M) symTrace w (tr M) m fixNParity N w (s • M)` equals
`-∑_{|t| ≤ 2m} symTrace w t m HNsParity N w s t m + hypNParity N w s m + scalNParity N w s m`. -/
theorem sum_coeff_fixNParity
    (N : ℕ) [NeZero N] (hN : 3 ≤ N)
    (w m : ℕ) (hm1 : 1 ≤ m) (s : ℕ)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hC : PropC m ξ) :
    ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) * (symTrace w M.trace m : ℂ) *
          fixNParity N w ((s : ℤ) • M) =
      -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m),
        (symTrace w t m : ℂ) * HNsParity N w s t m +
      hypNParity N w s m + scalNParity N w s m := by
  classical
  have hg : ∀ M M' : Mat2, PMConj M M' →
      gfunParity N w m s M' = gfunParity N w m s M :=
    fun M M' h => gfunParity_pmConj N w m s h
  have hC' : ∀ M₀ : Mat2, M₀.det = m →
      ∑ M ∈ ξ.coeff.support with PMConj M₀ M,
        (ξ.coeff M : ℂ) = (pzWeight M₀ : ℂ) := by
    intro M₀ h
    rw [← hC M₀ h]
    push_cast
    rfl
  set B : ℕ :=
    ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * m with hB
  have hmaps : ∀ M ∈ ξ.coeff.support,
      M.trace.natAbs ∈ Finset.range (B + 1) := by
    intro M hM
    have hle : M.trace.natAbs ≤
        ξ.coeff.support.sup (fun M => M.trace.natAbs) :=
      Finset.le_sup (f := fun M => M.trace.natAbs) hM
    simp only [Finset.mem_range]
    omega
  have step1 :
      ∑ M ∈ ξ.coeff.support,
          (ξ.coeff M : ℂ) * (symTrace w M.trace m : ℂ) *
            fixNParity N w ((s : ℤ) • M) =
        ∑ t ∈ Finset.range (B + 1),
          ∑ M ∈ ξ.coeff.support with M.trace.natAbs = t,
            (ξ.coeff M : ℂ) * gfunParity N w m s M := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ =>
      Finset.sum_congr rfl fun M _ => ?_
    unfold gfunParity
    ring
  have step2 : ∀ t ∈ Finset.range (B + 1),
      ∑ M ∈ ξ.coeff.support with M.trace.natAbs = t,
          (ξ.coeff M : ℂ) * gfunParity N w m s M =
        (-((symTrace w t m : ℂ) * HNsParity N w s t m +
          if t = 0 then 0 else
            (symTrace w (-(t : ℤ)) m : ℂ) *
              HNsParity N w s (-(t : ℤ)) m)) +
        (∑ d ∈ hypSet m t,
          ∑ b ∈ Finset.range (m / d - d),
            gfunParity N w m s
              (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b)) +
        (if t = 2 * Nat.sqrt m ∧ IsSquare m then
          (1 / 6 : ℂ) *
            gfunParity N w m s (scalRep (Nat.sqrt m : ℤ))
         else 0) := by
    intro t _
    rw [fiber_sum m hm1 ξ.coeff.support
      (fun M => (ξ.coeff M : ℂ))
      (gfunParity N w m s) hS hg hC' t,
      ell_termParity N w m s t]
  rw [step1, Finset.sum_congr rfl step2,
    Finset.sum_add_distrib, Finset.sum_add_distrib,
    hyp_total_sumParity N w m s B (by omega),
    scal_total_sumParity N w m s B (by omega)]
  congr 2
  rw [Finset.sum_neg_distrib]
  congr 1
  have hsplit := Icc_sum_split
    (fun t : ℤ =>
      (symTrace w t m : ℂ) * HNsParity N w s t m)
    (2 * m)
  push_cast at hsplit
  rw [hsplit]
  refine Finset.sum_subset
    (fun x hx => by
      simp only [Finset.mem_range] at hx ⊢
      omega) ?_ |>.symm
  intro t _ ht
  simp only [Finset.mem_range, not_lt] at ht
  have hbig : 4 * (m : ℤ) ≤ (t : ℤ) ^ 2 := by
    have : (2 * m + 1 : ℤ) ≤ t := by exact_mod_cast ht
    nlinarith
  have h1 : HNsParity N w s (t : ℤ) m = 0 :=
    HNsParity_eq_zero N w s _ m hbig
  have h2 : HNsParity N w s (-(t : ℤ)) m = 0 :=
    HNsParity_eq_zero N w s _ m (by rw [neg_sq]; exact hbig)
  simp [h1, h2]

end RamanujanPeterssonNebentypus
