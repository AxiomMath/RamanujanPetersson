module

public import RamanujanPetersson.Gamma0.Modular.Level.ClassFiber
public import RamanujanPetersson.Gamma0.Modular.Level.FixN
public import RamanujanPetersson.Gamma0.Modular.Level.Defs
public import RamanujanPetersson.EllipticCurve.SymTrace

/-!
# The terms of the class sum with level structure

For even `w`, the function `gfun N w m s M = symTrace w (tr M) m * fixN N (s • M)` is constant on
`±SL₂(ℤ)`-conjugacy classes (`PMConj`), and for `g = gfun N w m s` the elliptic term of `fiber_sum`
at trace `t` is `-(symTrace w t m * HNs N s t m + symTrace w (-t) m * HNs N s (-t) m)` (the second
summand only for `t ≠ 0`). Summed over `0 ≤ t ≤ B` with `2m ≤ B`, the split hyperbolic and the
scalar terms of `fiber_sum` for `g = gfun N w m s` are `hypN N w s m` and `scalN N w s m`.

## Main definitions

* `gfun N w m s`: the function `M ↦ symTrace w (tr M) m * fixN N (s • M)`.

## Main results

* `HNs_eq_sum`: `HNs N s t n` as a sum over the reduced forms `redForms (4n - t²)`.
* `gfun_pmConj`: for even `w`, `gfun N w m s` is constant on `PMConj`-classes.
* `ell_term`: the elliptic term of `fiber_sum` for `g = gfun N w m s`, in terms of `HNs`.
* `hyp_total_sum`: the split hyperbolic terms, summed over the traces, give `hypN N w s m`.
* `scal_total_sum`: the scalar terms, summed over the traces, give `scalN N w s m`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- `HNs N s t n` (in `ℂ`) is the sum over `x = [a, b, c] ∈ redForms (4n - t²)` of
`hurwitzWeight a b c * fixN N (s • matOf t x)`. -/
lemma HNs_eq_sum (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) :
    (HNs N s t n : ℂ) = ∑ x ∈ redForms (4 * n - t ^ 2), (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
      (fixN N ((s : ℤ) • matOf t x) : ℂ) := by
  unfold HNs redForms
  push_cast
  rfl

/-- `HNs N s t n = 0` (in `ℂ`) if `4n ≤ t²`. -/
lemma HNs_eq_zero_cs (N : ℕ) [NeZero N] (s : ℕ) (t : ℤ) (n : ℕ) (h : 4 * (n : ℤ) ≤ t ^ 2) :
    (HNs N s t n : ℂ) = 0 := by
  rw [HNs_eq_sum, redForms_eq_empty _ (by linarith)]
  simp

/-- For `x = [a, b, c]` with `t ≡ b (mod 2)`, `matOf t (negF x) = -matOf (-t) x`. -/
lemma matOf_negF_eq (t : ℤ) (x : QF) (h : (t - x.2.1) % 2 = 0) :
    matOf t (negF x) = -(matOf (-t) x) := by
  obtain ⟨a, b, c⟩ := x
  simp only at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matOf, negF] <;> omega

/-- `∑_{t = -L}^{L} f t = ∑_{t = 0}^{L} (f t + f (-t))`, the term `f (-t)` only for `t ≠ 0`. -/
lemma Icc_sum_split (f : ℤ → ℂ) (L : ℕ) :
    ∑ t ∈ Finset.Icc (-(L : ℤ)) L, f t =
      ∑ t ∈ Finset.range (L + 1), (f t + if t = 0 then 0 else f (-t)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have : Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ) =
        insert (-((L + 1 : ℕ) : ℤ)) (insert ((L + 1 : ℕ) : ℤ) (Finset.Icc (-(L : ℤ)) L)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [this, Finset.sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      Finset.sum_insert (by simp only [mem_Icc]; omega), ih, Finset.sum_range_succ _ (L + 1)]
    simp
    ring

/-- The function `M ↦ symTrace w (tr M) m * fixN N (s • M)`; for even `w` it is constant on
`PMConj`-classes (`gfun_pmConj`). -/
def gfun (N : ℕ) [NeZero N] (w m s : ℕ) (M : Mat2) : ℂ :=
  (symTrace w M.trace m : ℂ) * (fixN N ((s : ℤ) • M) : ℂ)

/-- For even `w`, `PMConj M M'` implies `gfun N w m s M' = gfun N w m s M`. -/
lemma gfun_pmConj (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m s : ℕ) {M M' : Mat2}
    (h : PMConj M M') : gfun N w m s M' = gfun N w m s M := by
  unfold gfun
  rw [fixN_smul_pmConj N (s : ℤ) h]
  congr 2
  obtain ⟨γ, h | h⟩ := h
  · rw [h, trace_conj]
  · rw [h, Matrix.trace_neg, trace_conj, symTrace_neg_of_even w hw]

/-- For even `w` and `x ∈ redForms (4m - t²)`:
`gfun N w m s (matOf t x) = symTrace w t m * fixN N (s • matOf t x)` and
`gfun N w m s (matOf t (negF x)) = symTrace w t m * fixN N (s • matOf (-t) x)`. -/
lemma gfun_matOf (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m s t : ℕ)
    (x : QF) (hx : x ∈ redForms (4 * m - (t : ℤ) ^ 2)) :
    gfun N w m s (matOf t x) = (symTrace w t m : ℂ) * (fixN N ((s : ℤ) • matOf t x) : ℂ) ∧
    gfun N w m s (matOf t (negF x)) =
      (symTrace w t m : ℂ) * (fixN N ((s : ℤ) • matOf (-(t : ℤ)) x) : ℂ) := by
  have hpos : 0 < 4 * (m : ℤ) - (t : ℤ) ^ 2 := by
    by_contra hcon
    rw [redForms_eq_empty _ (by omega)] at hx
    simp at hx
  have h : (t : ℤ) ^ 2 < 4 * m := by omega
  have hpar := (ell_hfacts m t h x hx).2.2.2
  refine ⟨?_, ?_⟩
  · unfold gfun
    rw [ell_htrp m t h x hx]
  · unfold gfun
    rw [ell_htrm m t h x hx, matOf_negF_eq t x hpar, smul_neg, fixN_neg]

/-- For even `w` and `g = gfun N w m s`: the sum over `x = [a, b, c] ∈ redForms (4m - t²)` of
`-hurwitzWeight a b c * (g (matOf t x) + g (matOf t (negF x)))`, the `negF` term only for `t ≠ 0`,
equals `-(symTrace w t m * HNs N s t m + symTrace w (-t) m * HNs N s (-t) m)`, the second summand
only for `t ≠ 0`. -/
lemma ell_term (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m s t : ℕ) :
    -(∑ x ∈ redForms (4 * m - (t : ℤ) ^ 2), (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
        (gfun N w m s (matOf t x) + if t = 0 then 0 else gfun N w m s (matOf t (negF x)))) =
      -((symTrace w t m : ℂ) * HNs N s t m +
        if t = 0 then 0 else (symTrace w (-(t : ℤ)) m : ℂ) * HNs N s (-(t : ℤ)) m) := by
  rw [HNs_eq_sum, HNs_eq_sum, neg_sq, symTrace_neg_of_even w hw]
  congr 1
  by_cases ht : t = 0
  · simp only [ite_eq_left ht, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(gfun_matOf N w hw m s t x hx).1]; ring
  · simp only [ite_eq_right ht, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(gfun_matOf N w hw m s t x hx).1, (gfun_matOf N w hw m s t x hx).2]; ring

/-- For `2m ≤ B`, the sum of `gfun N w m s (hypRep (m / d) d b)` over `0 ≤ t ≤ B`, `d ∈ hypSet m t`
and `0 ≤ b < m / d - d` is `hypN N w s m`. -/
lemma hyp_total_sum (N : ℕ) [NeZero N] (w m s B : ℕ) (hB : 2 * m ≤ B) :
    ∑ t ∈ Finset.range (B + 1), ∑ d ∈ hypSet m t, ∑ b ∈ Finset.range (m / d - d),
        gfun N w m s (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b) = hypN N w s m := by
  classical
  have hset : ∀ t, hypSet m t =
      (m.divisors.filter (fun d => d * d < m)).filter (fun d => m / d + d = t) := by
    intro t
    ext d
    simp only [hypSet, Finset.mem_filter]
    tauto
  simp_rw [hset]
  rw [Finset.sum_fiberwise_of_maps_to (s := m.divisors.filter (fun d => d * d < m))
    (t := Finset.range (B + 1)) (g := fun d => m / d + d)
    (f := fun d => ∑ b ∈ Finset.range (m / d - d),
        gfun N w m s (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b))]
  · unfold hypN
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold gfun
    simp only [hypRep, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    rfl
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    simp only [Finset.mem_range]
    have h1 : m / d ≤ m := Nat.div_le_self m d
    have h2 : d ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.2) hd.1.1
    omega

/-- For `2m ≤ B`, the sum over `0 ≤ t ≤ B` of `gfun N w m s (scalRep √m) / 6`, the term taken only
when `m` is a square and `t = 2√m` (`√m = Nat.sqrt m`), is `scalN N w s m`. -/
lemma scal_total_sum (N : ℕ) [NeZero N] (w m s B : ℕ) (hB : 2 * m ≤ B) :
    ∑ t ∈ Finset.range (B + 1), (if t = 2 * Nat.sqrt m ∧ IsSquare m then
        (1 / 6 : ℂ) * gfun N w m s (scalRep (Nat.sqrt m : ℤ)) else 0) = scalN N w s m := by
  unfold scalN
  by_cases hsq : IsSquare m
  · simp only [hsq, and_true, ite_true]
    rw [Finset.sum_ite_eq' (Finset.range (B + 1)) (2 * Nat.sqrt m)]
    have : 2 * Nat.sqrt m ∈ Finset.range (B + 1) := by
      have := Nat.sqrt_le_self m
      simp only [Finset.mem_range]; omega
    rw [ite_eq_left this]
    unfold gfun
    have e1 : (s : ℤ) • scalRep (Nat.sqrt m : ℤ) = ((s * Nat.sqrt m : ℕ) : ℤ) • (1 : Mat2) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [scalRep]
    have e2 : (scalRep (Nat.sqrt m : ℤ)).trace = ((2 * Nat.sqrt m : ℕ) : ℤ) := by
      simp [scalRep, Matrix.trace_fin_two]; ring
    rw [e1, e2]
    ring
  · simp [hsq]

end RamanujanPeterssonGeneral
