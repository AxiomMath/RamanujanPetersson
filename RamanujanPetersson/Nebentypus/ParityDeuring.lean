module

public import RamanujanPetersson.Nebentypus.ParityClassSum
public import RamanujanPetersson.Gamma0.Modular.Deuring.EllN
public import RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux8

/-!
# The signed class numbers and the comparison with curve counts

The signed fixed-point count, written as the rational number
`fixNParityRat N w M = (fixPlus N M + (-1)^w fixPlus N (-M)) / 2` where `fixPlus N M` counts the
primitive `u ∈ (ZMod N)²` with `u · M = u`, is invariant under conjugation mod `N`. This regroups
the signed level-`N` Hurwitz class numbers `HNsParityRat` by conductor and evaluates the signed
Ihara combination `ellNParity N w p n t`. For `N ≥ 3` and a prime `p ∤ N`, the sums of
`symTrace w t pⁿ · ellNParity N w p n t` over the traces `t` with `p ∣ t` and with `p ∤ t` are
compared with the corresponding sums over the Weierstrass curves over `F_{pⁿ}`, up to
`O((pⁿ)^(w/2))`.

## Main definitions

* `centralSignRat w`: the sign `(-1)^w`, in `ℚ`.
* `fixNParityRat N w M`: the signed fixed-point count, in `ℚ`.
* `HNsParityRat N w s t q`: the signed level-`N` Hurwitz class number, in `ℚ`.
* `ellNParityRat N w p n t`, `ellNParity N w p n t`: the signed Ihara combination
  `HNsParity N w 1 t pⁿ - p HNsParity N w p (t/p) p^(n-2)` (the second term only when `p ∣ t` and
  `n ≥ 2`), in `ℚ` and in `ℂ`.

## Main results

* `cast_fixNParityRat`: `fixNParityRat N w M`, cast to `ℂ`, is `fixNParity N w M`.
* `ellNParityRat_eq_sum_ss`: for `p ∣ t`, `n ≥ 2` and `t² < 4pⁿ`, `ellNParityRat N w p n t` is a
  sum of `fixNParityRat N w (ordMat t pⁿ m) towerP p ((4pⁿ - t²)/m²)` over the conductors `m` prime
  to `p`.
* `exists_ss_class_le_parity`: `‖∑_{|t| ≤ 2pⁿ, p ∣ t} symTrace w t pⁿ ellNParity N w p n t‖` is
  `O((pⁿ)^(w/2))`.
* `exists_ss_curve_le_parity`: the corresponding bound for the curves with `p ∣ a_W`.
* `exists_ord_part_le_parity`: over the traces `p ∤ t`, the class sum and the curve sum differ by
  `O((pⁿ)^(w/2))`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Finset
open RamanujanPeterssonGeneral

/-- `centralSignRat w = (-1)^w`, as a rational number. -/
def centralSignRat (w : ℕ) : ℚ := (-1 : ℚ) ^ w

/-- `centralSignRat w * centralSignRat w = 1`. -/
@[simp] theorem centralSignRat_sq (w : ℕ) :
    centralSignRat w * centralSignRat w = 1 := by
  simp [centralSignRat, ← pow_add, ← two_mul]

/-- The signed fixed-point count `(fixPlus N M + centralSignRat w * fixPlus N (-M)) / 2`, as a
rational number. -/
def fixNParityRat (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : ℚ :=
  ((fixPlus N M : ℚ) + centralSignRat w * (fixPlus N (-M) : ℚ)) / 2

private theorem fixNPos_eq_fixPlus (N : ℕ) [NeZero N] (M : Mat2) :
    fixNPos N M = fixPlus N M := by
  unfold fixNPos fixNDir fixPlus
  congr 1

private theorem fixNNeg_eq_fixPlus_neg (N : ℕ) [NeZero N] (M : Mat2) :
    fixNNeg N M = fixPlus N (-M) := by
  unfold fixNNeg fixNDir fixPlus
  congr 1
  apply Finset.filter_congr
  intro v _
  simp only [rowAct_neg_mat, ↓reduceIte]
  constructor
  · rintro ⟨ho, h⟩
    refine ⟨ho, ?_⟩
    calc
      -rowAct N v M = -(-v) := congrArg Neg.neg h
      _ = v := neg_neg v
  · rintro ⟨ho, h⟩
    refine ⟨ho, ?_⟩
    have hn := congrArg Neg.neg h
    simpa using hn

/-- `fixNParityRat N w M`, cast to `ℂ`, is `fixNParity N w M`. -/
theorem cast_fixNParityRat (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) :
    (fixNParityRat N w M : ℂ) = fixNParity N w M := by
  rw [fixNParityRat, fixNParity, fixNPos_eq_fixPlus,
    fixNNeg_eq_fixPlus_neg]
  simp only [centralSignRat, centralScalar]
  push_cast
  rfl

/-- For `N ≥ 3`, `|fixNParityRat N w M| ≤ fixN N M`. -/
theorem abs_fixNParityRat_le_fixN
    (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (M : Mat2) :
    |fixNParityRat N w M| ≤ (fixN N M : ℝ) := by
  have htwo := two_fixN_bdtr N hN M
  have hcast :
      2 * (fixN N M : ℝ) =
        (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
    exact_mod_cast htwo
  have hc : ‖fixNParity N w M‖ ≤ (fixN N M : ℝ) := by
    rw [fixNParity, norm_div]
    have hnum :
        ‖(fixNPos N M : ℂ) +
            centralScalar w * (fixNNeg N M : ℂ)‖ ≤
          (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
      calc
        _ ≤ ‖(fixNPos N M : ℂ)‖ +
              ‖centralScalar w * (fixNNeg N M : ℂ)‖ :=
          norm_add_le _ _
        _ = (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
          rw [norm_mul]
          simp [centralScalar]
    have htwoNorm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [htwoNorm]
    nlinarith
  rw [← cast_fixNParityRat] at hc
  simpa using hc

/-- If `A P = P B` mod `N` for a matrix `P` over `ZMod N` with unit determinant, then
`fixNParityRat N w A = fixNParityRat N w B`. -/
theorem fixNParityRat_eq_Z (N : ℕ) [NeZero N] (w : ℕ)
    (A B : Mat2) (P : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hP : IsUnit P.det)
    (h : matN N A * P = P * matN N B) :
    fixNParityRat N w A = fixNParityRat N w B := by
  unfold fixNParityRat
  have hp := fixPlus_eq_Z N A B P hP h
  have hnmat :
      matN N (-A) * P = P * matN N (-B) := by
    have hn := congrArg Neg.neg h
    rw [matN_neg, matN_neg, Matrix.neg_mul, Matrix.mul_neg]
    exact hn
  have hn := fixPlus_eq_Z N (-A) (-B) P hP hnmat
  rw [hp, hn]

/-- For a form `[a, b, c]` with `4ac - b² = 4q - t² > 0`, the matrix `formMat t a b c` is conjugate
mod `N` to `ordMat t q (formGcd a b c)`, so they have the same `fixNParityRat N w`. -/
theorem fixNParityRat_formMat
    (N : ℕ) [NeZero N] (w : ℕ)
    (t a b c : ℤ) (q : ℕ)
    (hD : 4 * a * c - b ^ 2 = 4 * (q : ℤ) - t ^ 2)
    (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    fixNParityRat N w (formMat t a b c) =
      fixNParityRat N w (ordMat t q (formGcd a b c)) := by
  obtain ⟨P, hP, hconj⟩ :=
    formMat_conj N t a b c q hD hpos
  exact fixNParityRat_eq_Z N w _ _ P hP hconj

/-- Let `f, u > 0` with `u` coprime to `N`, `(u f)² ∣ 4q - t² > 0`, and `(4q - t²) / (u f)²`
congruent to `0` or `3` mod `4`. Then
`fixNParityRat N w (ordMat t q (u f)) = fixNParityRat N w (ordMat t q f)`. -/
theorem fixNParityRat_ordMat_mul
    (N : ℕ) [NeZero N] (w : ℕ)
    (t : ℤ) (q : ℕ) (f u : ℤ)
    (hf : 0 < f) (hu : 0 < u)
    (hcop : IsCoprime u (N : ℤ))
    (hpos : 0 < 4 * (q : ℤ) - t ^ 2)
    (hdvd : (u * f) ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 0 ∨
      ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 3) :
    fixNParityRat N w (ordMat t q (u * f)) =
      fixNParityRat N w (ordMat t q f) := by
  obtain ⟨P, hP, hconj⟩ :=
    ordMat_mul_conj N t q f u hf hu hcop hdvd hmod
  exact (fixNParityRat_eq_Z N w _ _ P hP hconj).symm

/-- The sum, over the reduced forms `x = [a, b, c]` with `4ac - b² = 4q - t²`, of
`hurwitzWeight a b c * fixNParityRat N w (s • matOf t x)`: `HNsParity N w s t q` as a rational
number. -/
def HNsParityRat (N : ℕ) [NeZero N] (w s : ℕ)
    (t : ℤ) (q : ℕ) : ℚ :=
  ∑ x ∈ redForms (4 * q - t ^ 2),
    hurwitzWeight x.1 x.2.1 x.2.2 *
      fixNParityRat N w ((s : ℤ) • matOf t x)

/-- `HNsParityRat N w s t q`, cast to `ℂ`, is `HNsParity N w s t q`. -/
theorem cast_HNsParityRat (N : ℕ) [NeZero N] (w s : ℕ)
    (t : ℤ) (q : ℕ) :
    (HNsParityRat N w s t q : ℂ) = HNsParity N w s t q := by
  unfold HNsParityRat HNsParity
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cast_fixNParityRat]

/-- For `4q - t² > 0`, `HNsParityRat N w 1 t q` is the sum over `f ≥ 1` with `f² ∣ 4q - t²` of
`hurwitzPrim ((4q - t²) / f²) * fixNParityRat N w (ordMat t q f)`: the reduced forms grouped by
their content `f`. -/
theorem HNsParityRat_one_eq_sum
    (N : ℕ) [NeZero N] (w : ℕ) (t : ℤ) (q : ℕ)
    (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    HNsParityRat N w 1 t q =
      ∑ f ∈ Icc (1 : ℤ) (4 * (q : ℤ) - t ^ 2) with
        f ^ 2 ∣ 4 * (q : ℤ) - t ^ 2,
        hurwitzPrim ((4 * (q : ℤ) - t ^ 2) / f ^ 2) *
          fixNParityRat N w (ordMat t q f) := by
  unfold HNsParityRat redForms
  refine sum_reduced_eq_sum_prim_hns _ hpos
    (fun a b c =>
      hurwitzWeight a b c *
        fixNParityRat N w (((1 : ℕ) : ℤ) • formMat t a b c))
    (fun f => fixNParityRat N w (ordMat t q f)) ?_
  intro a b c _ hD
  simp only [Nat.cast_one, one_smul]
  rw [fixNParityRat_formMat N w t a b c q hD hpos]

/-- The signed Ihara combination `HNsParityRat N w 1 t pⁿ - p HNsParityRat N w p (t/p) p^(n-2)`,
the second term only when `p ∣ t` and `n ≥ 2`. -/
def ellNParityRat (N : ℕ) [NeZero N] (w p n : ℕ) (t : ℤ) : ℚ :=
  HNsParityRat N w 1 t (p ^ n) -
    if (p : ℤ) ∣ t ∧ 2 ≤ n then
      (p : ℚ) * HNsParityRat N w p (t / p) (p ^ (n - 2))
    else 0

/-- The signed Ihara combination `HNsParity N w 1 t pⁿ - p HNsParity N w p (t/p) p^(n-2)` in `ℂ`,
the second term only when `p ∣ t` and `n ≥ 2`. -/
def ellNParity (N : ℕ) [NeZero N] (w p n : ℕ) (t : ℤ) : ℂ :=
  HNsParity N w 1 t (p ^ n) -
    if (p : ℤ) ∣ t ∧ 2 ≤ n then
      (p : ℂ) * HNsParity N w p (t / p) (p ^ (n - 2))
    else 0

/-- `ellNParityRat N w p n t`, cast to `ℂ`, is `ellNParity N w p n t`. -/
theorem cast_ellNParityRat
    (N : ℕ) [NeZero N] (w p n : ℕ) (t : ℤ) :
    (ellNParityRat N w p n t : ℂ) = ellNParity N w p n t := by
  unfold ellNParityRat ellNParity
  split_ifs <;> push_cast <;>
    simp only [cast_HNsParityRat]

/-- `ellNParity N w p n t = 0` when `4pⁿ ≤ t²`, that is, outside the Hasse interval. -/
theorem ellNParity_eq_zero_of_le
    (N : ℕ) [NeZero N] (w p n : ℕ) [Fact p.Prime] (t : ℤ)
    (h : 4 * (p : ℤ) ^ n ≤ t ^ 2) :
    ellNParity N w p n t = 0 := by
  unfold ellNParity
  rw [HNsParity_eq_zero N w 1 t (p ^ n) (by
    push_cast
    exact h)]
  split_ifs with hi
  · obtain ⟨hpt, hn⟩ := hi
    obtain ⟨s, rfl⟩ := hpt
    have hp0 : (0 : ℤ) < p := by
      exact_mod_cast (Fact.out : p.Prime).pos
    rw [Int.mul_ediv_cancel_left _ hp0.ne']
    rw [HNsParity_eq_zero]
    · simp
    · push_cast
      have epow : (p : ℤ) ^ n =
          (p : ℤ) ^ 2 * (p : ℤ) ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [epow] at h
      nlinarith [pow_pos hp0 2]
  · simp

/-- `ellNParityRat N w p n t = 0` when `4pⁿ ≤ t²`. -/
theorem ellNParityRat_eq_zero_of_le
    (N : ℕ) [NeZero N] (w p n : ℕ) [Fact p.Prime] (t : ℤ)
    (h : 4 * (p : ℤ) ^ n ≤ t ^ 2) :
    ellNParityRat N w p n t = 0 := by
  apply Rat.cast_injective (α := ℂ)
  rw [cast_ellNParityRat, Rat.cast_zero,
    ellNParity_eq_zero_of_le N w p n t h]

/-- `symTr (w + 2) q t = symTrace w t q`. -/
theorem symTr_add_two_eq_symTrace (w q : ℕ) (t : ℤ) :
    symTr ((w : ℤ) + 2) q t = symTrace w t q := by
  unfold symTr
  have h : (((w : ℤ) + 2 - 2).toNat) = w := by omega
  rw [h]

/-- For a prime `p ∤ N`, there is `C` such that for every `n ≥ 1`, `2 / V` times the sum of
`symTrace w a_W pⁿ * levelPointCount W N` over the `a ∈ F_{pⁿ}⁵` with `Δ ≠ 0` and `p ∣ a_W` has
norm at most `C (pⁿ) ^ (w / 2)`; here `W` is the curve of `a`, `a_W = traceFrob W` and
`V = variableChangeCard (p ^ n)`. No parity condition on `w` is assumed. -/
theorem exists_ss_curve_le_parity
    (N : ℕ) [NeZero N] (w p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖2 * ((∑ a ∈
          (Finset.univ : Finset (Fin 5 → GaloisField p n)) with
          (weierstrassOfCoeffs a).Δ ≠ 0 ∧
            (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
          symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
            (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
          (variableChangeCard (p ^ n) : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  simpa only [symTr_add_two_eq_symTrace, Nat.cast_pow] using
    (exists_ss_curve_le N w p hpN)


/-- For a prime `p ∤ N`, `n ≥ 2`, `p ∣ t` and `4pⁿ - t² > 0`, `HNsParityRat N w p (t/p) p^(n-2)` is
the sum over `f ≥ 1` with `(p f)² ∣ 4pⁿ - t²` of
`hurwitzPrim ((4pⁿ - t²) / (p f)²) * fixNParityRat N w (ordMat t pⁿ f)`. -/
theorem HNsParityRat_p_eq_sum (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ)
    (hn : 2 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    HNsParityRat N w p (t / p) (p ^ (n - 2)) =
      ∑ f ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with ((p : ℤ) * f) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
        hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((p : ℤ) * f) ^ 2) * (fixNParityRat N w (ordMat t (p ^ n) f) : ℚ) := by
  obtain ⟨s, rfl⟩ := hpt
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hts : (p : ℤ) * s / p = s := Int.mul_ediv_cancel_left _ hp0
  rw [hts]
  have hpow : (p : ℤ) ^ n = p ^ 2 * p ^ (n - 2) := by
    rw [← pow_add]; congr 1; omega
  set D' : ℤ := 4 * ((p ^ (n - 2) : ℕ) : ℤ) - s ^ 2 with hD'
  have hDD : 4 * (p : ℤ) ^ n - ((p : ℤ) * s) ^ 2 = p ^ 2 * D' := by
    rw [hD']; push_cast; rw [hpow]; ring
  have hD'pos : 0 < D' := by
    have : 0 < (p : ℤ) ^ 2 * D' := by rw [← hDD]; exact hpos
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by simpa using h
  unfold HNsParityRat
  have key := sum_reduced_eq_sum_prim_hns D' hD'pos
    (fun a b c => hurwitzWeight a b c *
      (fixNParityRat N w (((p : ℕ) : ℤ) • formMat s a b c) : ℚ))
    (fun f => (fixNParityRat N w (ordMat ((p : ℤ) * s) (p ^ n) f) : ℚ)) ?_
  · unfold redForms
    rw [← hD']
    have hmatOf : ∀ x : ℤ × ℤ × ℤ,
        matOf s x = formMat s x.1 x.2.1 x.2.2 := fun _ => rfl
    simp_rw [hmatOf]
    rw [key]
    refine Finset.sum_congr ?_ ?_
    · ext f
      simp only [Finset.mem_filter, Finset.mem_Icc, hDD]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · have hp2 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
          nlinarith [mul_le_mul_of_nonneg_right hp2 hD'pos.le]
        · rw [mul_pow]; exact mul_dvd_mul_left _ h3
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · have : f ^ 2 ≤ D' := by
            rw [mul_pow] at h3
            exact Int.le_of_dvd hD'pos (Int.dvd_of_mul_dvd_mul_left (by positivity) h3)
          nlinarith
        · rw [mul_pow] at h3; exact Int.dvd_of_mul_dvd_mul_left (by positivity) h3
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      have hf' : f ^ 2 ∣ D' := by
        have := hf.2
        rw [hDD, mul_pow] at this
        exact Int.dvd_of_mul_dvd_mul_left (by positivity) this
      obtain ⟨k, hk⟩ := hf'
      rw [hDD, hk, mul_pow, show (p : ℤ) ^ 2 * (f ^ 2 * k) = ((p : ℤ) ^ 2 * f ^ 2) * k by ring,
        Int.mul_ediv_cancel_left _ (mul_pos (pow_pos hp1 2) (pow_pos (by have := hf.1.1; omega : (0 : ℤ) < f) 2)).ne',
        Int.mul_ediv_cancel_left _ (pow_pos (by have := hf.1.1; omega : (0 : ℤ) < f) 2).ne']
  · intro a b c hred hD
    have hbs : (s - b) % 2 = 0 := by
      have h4 : s ^ 2 - b ^ 2 = 4 * ((p ^ (n - 2) : ℕ) : ℤ) - 4 * a * c := by rw [hD'] at hD; linarith
      have : (s - b) * (s + b) % 2 = 0 := by
        have : (s - b) * (s + b) = 2 * (2 * ((p ^ (n - 2) : ℕ) : ℤ) - 2 * a * c) := by nlinarith
        omega
      rcases Int.emod_two_eq_zero_or_one (s - b) with h | h
      · exact h
      · exfalso
        have h2 : (s + b) % 2 = 1 := by omega
        have := Int.mul_emod (s - b) (s + b) 2
        rw [h, h2] at this; omega
    have hmat : ((p : ℕ) : ℤ) • formMat s a b c = formMat ((p : ℤ) * s) (p * a) (p * b) (p * c) := by
      obtain ⟨m, hm⟩ : ∃ m, s - b = 2 * m := ⟨(s - b) / 2, by omega⟩
      have e1 : (p : ℤ) * s - p * b = 2 * (p * m) := by rw [← mul_sub, hm]; ring
      have e2 : s + b = 2 * (s - m) := by omega
      have e3 : (p : ℤ) * s + p * b = 2 * (p * (s - m)) := by rw [← mul_add, e2]; ring
      unfold formMat
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e1, e3, hm, e2, Int.mul_ediv_cancel_left _ (two_ne_zero)]
    have hD2 : 4 * (p * a) * (p * c) - (p * b) ^ 2 = 4 * (p : ℤ) ^ n - ((p : ℤ) * s) ^ 2 := by
      rw [hDD, ← hD]; ring
    have hD2' : 4 * (p * a) * (p * c) - (p * b) ^ 2 = 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := by
      rw [hD2]; push_cast; ring
    have hposn : 0 < 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := by push_cast; exact hpos
    rw [hmat, fixNParityRat_formMat N w _ _ _ _ _ hD2' hposn, formGcd_mul _ _ _ _ hp1]
    have hg := formGcd_pos a b c hred.1
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    generalize formGcd a b c = g at *
    subst ha' hb' hc'
    have hq : (4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) = ((p : ℤ) * g) ^ 2 * (4 * a' * c' - b' ^ 2) := by
      rw [← hD2']; ring
    have hdvd : ((p : ℤ) * g) ^ 2 ∣ 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := ⟨_, hq⟩
    have hdiv : (4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2 =
        4 * a' * c' - b' ^ 2 := by
      rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    have hmod4 : ((4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2) % 4 = 0 ∨
        ((4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2) % 4 = 3 := by
      rw [hdiv, show 4 * a' * c' = 4 * (a' * c') by ring]
      have h1 : b' ^ 2 % 4 = 0 ∨ b' ^ 2 % 4 = 1 := by
        have : b' ^ 2 % 4 = (b' % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
        have h4 : b' % 4 = 0 ∨ b' % 4 = 1 ∨ b' % 4 = 2 ∨ b' % 4 = 3 := by omega
        rcases h4 with h | h | h | h <;> simp [h] at this <;> omega
      omega
    have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
    rw [fixNParityRat_ordMat_mul N w ((p : ℤ) * s) (p ^ n) g p hg hp1 hcop hposn hdvd hmod4]

/-- For a prime `p ∤ N`, `n ≥ 2`, `p ∣ t` and `4pⁿ - t² > 0`, `ellNParityRat N w p n t` is the sum
over `m ≥ 1` with `m² ∣ 4pⁿ - t²` and `p ∤ m` of
`fixNParityRat N w (ordMat t pⁿ m) * towerP p ((4pⁿ - t²) / m²)`. -/
theorem ellNParityRat_eq_sum_ss
    (N : ℕ) [NeZero N] (w p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (n : ℕ) (hn : 2 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t)
    (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    ellNParityRat N w p n t =
      ∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
          m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
        fixNParityRat N w (ordMat t (p ^ n) m) *
          towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpos' : 0 < 4 * ((p ^ n : ℕ) : ℤ) - t ^ 2 := by
    push_cast
    exact hpos
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    (Irreducible.coprime_iff_not_dvd hpZ.irreducible).2
      (by exact_mod_cast hpN)
  unfold ellNParityRat
  rw [ite_eq_left ⟨hpt, hn⟩, HNsParityRat_one_eq_sum N w t (p ^ n) hpos',
    HNsParityRat_p_eq_sum N w p hp hpN n hn t hpt hpos]
  push_cast
  have hsum := sum_sub_eq_sum_towerP p hp
    (4 * (p : ℤ) ^ n - t ^ 2) hpos
    (fun f => fixNParityRat N w (ordMat t (p ^ n) f)) (by
      intro f hf hdvd hmod
      exact fixNParityRat_ordMat_mul N w t (p ^ n) f p hf hp0 hcop hpos'
        (by push_cast; exact hdvd) (by push_cast; exact hmod))
  rw [← hsum]

/-- For `p ∤ t`, `ellNParityRat N w p n t` is `1/2` times the sum over `f ≥ 1` with `f² ∣ 4pⁿ - t²`
of `hurwitzPrim ((4pⁿ - t²) / f²)` times
`fixPlus N (ordMat t pⁿ f) + centralSignRat w * fixPlus N (ordMat (-t) pⁿ f)`. -/
theorem ellNParityRat_eq_half_sum
    (N : ℕ) [NeZero N] (w p n : ℕ) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) :
    ellNParityRat N w p n t = (1 / 2) *
      ∑ f ∈ (Finset.Icc 1
          (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
          (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣
            4 * (p : ℤ) ^ n - t ^ 2),
        hurwitzPrim
            ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          ((fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
            centralSignRat w *
              (fixPlus N
                (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
  unfold ellNParityRat
  rw [ite_eq_right (fun h => ht h.1)]
  simp only [sub_zero]
  by_cases hD : 0 < 4 * (p : ℤ) ^ n - t ^ 2
  · have e : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ n := by
      push_cast
      rfl
    rw [HNsParityRat_one_eq_sum N w t (p ^ n) (by
      rw [e]
      exact hD)]
    rw [e, sum_Icc_int_eq_nat (4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => f ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => hurwitzPrim
          ((4 * (p : ℤ) ^ n - t ^ 2) / f ^ 2) *
        fixNParityRat N w (ordMat t (p ^ n) f)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    simp only [mem_filter, mem_Icc] at hf
    unfold fixNParityRat
    by_cases hm :
        ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) % 4 = 0 ∨
        ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) % 4 = 3
    · rw [fixPlus_neg_ordMat N t (p ^ n) ((f : ℕ) : ℤ)
          (by exact_mod_cast hf.1.1) (by rw [e]; exact hD) hf.2 hm]
      ring
    · rw [hurwitzPrim_eq_zero_of_mod _ (by omega)]
      simp
  · have hzero : HNsParityRat N w 1 t (p ^ n) = 0 := by
      apply Rat.cast_injective (α := ℂ)
      rw [cast_HNsParityRat, Rat.cast_zero,
        HNsParity_eq_zero N w 1 t (p ^ n) (by
          push_cast
          omega)]
    rw [hzero]
    have hz : (4 * (p : ℤ) ^ n - t ^ 2).toNat = 0 := by omega
    rw [hz]
    simp

/-- Let `t = 0` or `t² ∈ {pⁿ, 2pⁿ, 3pⁿ}`. If `|φ m| ≤ B` for every `m` and `|towerP p (c pᵏ)| ≤ C₀`
for `1 ≤ c ≤ 4` and every `k`, then the sum over `m ≥ 1` with `m² ∣ 4pⁿ - t²` and `p ∤ m` of
`φ m * towerP p ((4pⁿ - t²) / m²)` has absolute value at most `2 B C₀`. -/
theorem sum_exc_bound_abs_ss
    (p : ℕ) (hp : p.Prime) (n : ℕ) (t : ℤ)
    (hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
      t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n)
    (φ : ℤ → ℚ) (B C₀ : ℝ) (hφ : ∀ m, |(φ m : ℝ)| ≤ B)
    (hC : ∀ k : ℕ, ∀ c : ℤ, 1 ≤ c → c ≤ 4 →
      |(towerP p (c * (p : ℤ) ^ k) : ℝ)| ≤ C₀) :
    |((∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
        m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
      φ m * towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) : ℚ) : ℝ)|
      ≤ 2 * B * C₀ := by
  obtain ⟨c, hc1, hc4, hcD⟩ := exc_arith_ss p n t hE
  have hB : 0 ≤ B := (abs_nonneg (φ 1 : ℝ)).trans (hφ 1)
  have hC0 : 0 ≤ C₀ :=
    (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  rw [hcD, Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub :
      (Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter
          (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m) ⊆
        ({1, 2} : Finset ℤ) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hm
    have hm2 := (exc_member_ss p hp n c hc1 hc4 m (by omega) h3 h2).1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    _ ≤ ∑ m ∈ (Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter
          (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m),
          B * C₀ := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨h1, -⟩, h2, h3⟩ := hm
      obtain ⟨-, c', hc'1, hc'4, he⟩ :=
        exc_member_ss p hp n c hc1 hc4 m (by omega) h3 h2
      rw [he, Rat.cast_mul, abs_mul]
      exact mul_le_mul (hφ m) (hC n c' hc'1 hc'4) (abs_nonneg _) hB
    _ = (((Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter
          (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m)).card : ℝ) *
          (B * C₀) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (B * C₀) := by
      have hcard :
          (((Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter
            (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧
              ¬ (p : ℤ) ∣ m)).card : ℝ) ≤ 2 := by
        have h1 := Finset.card_le_card hsub
        have h2 : ({1, 2} : Finset ℤ).card ≤ 2 := Finset.card_le_two
        exact_mod_cast h1.trans h2
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hB hC0)
    _ = 2 * B * C₀ := by ring

/-- For `N ≥ 3` and a prime `p ∤ N`, there is `C` with
`∑_{|t| ≤ 2pⁿ, p ∣ t} |ellNParityRat N w p n t| ≤ C` for every `n ≥ 1`. -/
theorem exists_sum_abs_ellNParity_ss_le
    (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
        |(ellNParityRat N w p n t : ℝ)| ≤ C := by
  have hp : p.Prime := Fact.out
  obtain ⟨C₀, hC⟩ := exists_abs_towerP_le p hp
  have hC0 : 0 ≤ C₀ :=
    (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  have hB : 0 ≤ 2 * (N : ℝ) ^ 2 * C₀ := by positivity
  have key : ∀ n : ℕ, 2 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
        |(ellNParityRat N w p n t : ℝ)| ≤
          9 * (2 * (N : ℝ) ^ 2 * C₀) := by
    intro n hn
    set T := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter
      (fun t => (p : ℤ) ∣ t) with hT
    have hpt : ∀ t ∈ T, |(ellNParityRat N w p n t : ℝ)| ≤
        if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
          t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨
          t ^ 2 = 4 * (p : ℤ) ^ n)
        then 2 * (N : ℝ) ^ 2 * C₀ else 0 := by
      intro t ht
      have hpt : (p : ℤ) ∣ t := (Finset.mem_filter.1 ht).2
      by_cases hD : 4 * (p : ℤ) ^ n - t ^ 2 ≤ 0
      · rw [ellNParityRat_eq_zero_of_le N w p n t (by omega)]
        simp only [Rat.cast_zero, abs_zero]
        split_ifs <;> simp [hB]
      · push Not at hD
        by_cases hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
            t ^ 2 = 2 * (p : ℤ) ^ n ∨
            t ^ 2 = 3 * (p : ℤ) ^ n
        · rw [ite_eq_left (by tauto),
            ellNParityRat_eq_sum_ss N w p hp hpN n hn t hpt hD]
          have hbound := sum_exc_bound_abs_ss p hp n t hE
            (fun m => fixNParityRat N w (ordMat t (p ^ n) m))
            ((N : ℝ) ^ 2) C₀ (fun m => by
              rw [← Rat.cast_abs]
              exact (abs_fixNParityRat_le_fixN N hN w
                (ordMat t (p ^ n) m)).trans (by
                  exact_mod_cast fixN_le N (ordMat t (p ^ n) m))) hC
          simpa [mul_assoc] using hbound
        · have hE' : ¬ (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
              t ^ 2 = 2 * (p : ℤ) ^ n ∨
              t ^ 2 = 3 * (p : ℤ) ^ n ∨
              t ^ 2 = 4 * (p : ℤ) ^ n) := by
            rintro (h | h | h | h | h)
            · exact hE (Or.inl h)
            · exact hE (Or.inr (Or.inl h))
            · exact hE (Or.inr (Or.inr (Or.inl h)))
            · exact hE (Or.inr (Or.inr (Or.inr h)))
            · omega
          rw [ite_eq_right hE',
            ellNParityRat_eq_sum_ss N w p hp hpN n hn t hpt hD,
            sum_nonexc_zero_ss p hp n (by omega) t hpt
              (fun h => hE (Or.inl h))
              (fun h => hE (Or.inr (Or.inl h)))
              (fun h => hE (Or.inr (Or.inr (Or.inl h))))
              (fun h => hE (Or.inr (Or.inr (Or.inr h)))) hD]
          simp
    calc
      ∑ t ∈ T, |(ellNParityRat N w p n t : ℝ)| ≤
          ∑ t ∈ T, (if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
            t ^ 2 = 2 * (p : ℤ) ^ n ∨
            t ^ 2 = 3 * (p : ℤ) ^ n ∨
            t ^ 2 = 4 * (p : ℤ) ^ n)
          then 2 * (N : ℝ) ^ 2 * C₀ else 0) :=
        Finset.sum_le_sum hpt
      _ = ((T.filter (fun t => (t = 0 ∨
            t ^ 2 = (p : ℤ) ^ n ∨
            t ^ 2 = 2 * (p : ℤ) ^ n ∨
            t ^ 2 = 3 * (p : ℤ) ^ n ∨
            t ^ 2 = 4 * (p : ℤ) ^ n))).card : ℝ) *
          (2 * (N : ℝ) ^ 2 * C₀) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (2 * (N : ℝ) ^ 2 * C₀) := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact_mod_cast card_exc_ss T ((p : ℤ) ^ n)
  refine ⟨(∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with
      (p : ℤ) ∣ t, |(ellNParityRat N w p 1 t : ℝ)|) +
      9 * (2 * (N : ℝ) ^ 2 * C₀), fun n hn => ?_⟩
  have h0 : 0 ≤ ∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with
      (p : ℤ) ∣ t, |(ellNParityRat N w p 1 t : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases h1 : n = 1
  · subst h1
    linarith [show (0 : ℝ) ≤ 9 * (2 * (N : ℝ) ^ 2 * C₀) by positivity]
  · linarith [key n (by omega)]

/-- For `N ≥ 3` and a prime `p ∤ N`, there is `C` with
`‖∑_{|t| ≤ 2pⁿ, p ∣ t} symTrace w t pⁿ * ellNParity N w p n t‖ ≤ C (pⁿ) ^ (w / 2)` for every
`n ≥ 1`. -/
theorem exists_ss_class_le_parity
    (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
        (symTrace w t (p ^ n) : ℂ) * ellNParity N w p n t‖ ≤
          C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  obtain ⟨C₀, hC₀⟩ :=
    exists_sum_abs_ellNParity_ss_le N hN w p hpN
  refine ⟨((w : ℝ) + 1) * C₀, fun n hn => ?_⟩
  have hB : 0 ≤ ((w : ℝ) + 1) *
      ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by positivity
  calc
    _ ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
          ‖(symTrace w t (p ^ n) : ℂ) *
            ellNParity N w p n t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
          ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) *
            |(ellNParityRat N w p n t : ℝ)| := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← cast_ellNParityRat, norm_mul, Complex.norm_intCast,
        Complex.norm_ratCast]
      by_cases h : 4 * (p : ℤ) ^ n ≤ t ^ 2
      · rw [ellNParityRat_eq_zero_of_le N w p n t h]
        simp
      · have htrace := abs_symTr_le w p n t (by omega)
        rw [symTr_add_two_eq_symTrace] at htrace
        exact mul_le_mul_of_nonneg_right htrace (abs_nonneg _)
    _ = ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) *
          ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
            (p : ℤ) ∣ t,
            |(ellNParityRat N w p n t : ℝ)| :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) * C₀ :=
      mul_le_mul_of_nonneg_left (hC₀ n hn) hB
    _ = _ := by ring


/-- For `N ≥ 3` and a prime `p ∤ N`, there is `C` such that for every `n ≥ 1` the difference
between `∑_{|t| ≤ 2pⁿ, p ∤ t} symTrace w t pⁿ * ellNParity N w p n t` and `2 / V` times the sum of
`symTrace w a_W pⁿ * levelPointCount W N` over the `a ∈ F_{pⁿ}⁵` with `Δ ≠ 0` and `p ∤ a_W` has
norm at most `C (pⁿ) ^ (w / 2)`; here `W` is the curve of `a`, `a_W = traceFrob W` and
`V = variableChangeCard (p ^ n)`. -/
theorem exists_ord_part_le_parity (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_sum_ellCount_sub_le p
  refine ⟨2 * ((w : ℝ) + 1) * (N : ℝ) ^ 2 * C₁, fun n hn => ?_⟩
  set B : ℝ := ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  set Tp : Finset ℤ := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t) with hTp
  set Fs : ℤ → Finset ℕ := fun t => (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
    (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) with hFs
  set g : ℤ → ℤ := fun t => symTrace w t (p ^ n) with hg
  set V : ℕ := variableChangeCard (p ^ n) with hVdef
  have hV : (0 : ℝ) < V := by
    have h2 : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    rw [hVdef]; unfold variableChangeCard
    have : 0 < (p ^ n - 1) * (p ^ n) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    exact_mod_cast this
  have hgneg : ∀ t, (g (-t) : ℚ) = centralSignRat w * (g t : ℚ) := by
    intro t
    apply Rat.cast_injective (α := ℂ)
    push_cast
    simpa [hg, centralSignRat, centralScalar] using
      symTrace_neg_parity w t (p ^ n)
  have hX : ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
        g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) =
      ∑ t ∈ Tp, ∑ f ∈ Fs t, g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ) *
        (ellCount (GaloisField p n) t f : ℤ) := sum_ord_eq_sum_ellCount p n hn N hpN g
  have hP : ∑ t ∈ Tp, (g t : ℚ) * ellNParityRat N w p n t =
      ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
        (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) := by
    have h1 : ∀ t ∈ Tp, (g t : ℚ) * ellNParityRat N w p n t = (1 / 2) *
        (∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
        ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          centralSignRat w *
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
      intro t ht
      simp only [hTp, mem_filter] at ht
      have key : (g t : ℚ) * ellNParityRat N w p n t = (1 / 2) * ∑ f ∈ Fs t,
          ((g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
            (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
          (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
            centralSignRat w *
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
        rw [ellNParityRat_eq_half_sum N w p n t ht.2, mul_left_comm (g t : ℚ),
          Finset.mul_sum (a := (g t : ℚ))]
        congr 1
        refine Finset.sum_congr rfl fun f _ => ?_
        ring
      rw [key, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 : ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          centralSignRat w *
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ) =
        ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) := by
      refine Finset.sum_nbij' (fun t => -t) (fun t => -t) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        simp only [hTp, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun h => ht.2 ?_⟩
        simpa using (dvd_neg.mp h)
      · intro t ht
        simp only [hTp, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun h => ht.2 ?_⟩
        simpa using (dvd_neg.mp h)
      · intro t _; simp
      · intro t _; simp
      · intro t _
        simp only [hFs, neg_sq]
        rw [hgneg t]
        simp [centralSignRat]
        <;> ring_nf
    rw [h2]; ring
  have hR : (∑ t ∈ Tp, (g t : ℚ) * ellNParityRat N w p n t) - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℚ) / (V : ℚ) =
      -2 * ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) *
        ((ellCount (GaloisField p n) t f : ℚ) / (V : ℚ) -
          hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) / 2) := by
    rw [hP, hX]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  have hcx : (∑ t ∈ Tp, (g t : ℂ) * (ellNParity N w p n t : ℂ)) -
      2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) / (V : ℂ) =
      (((∑ t ∈ Tp, (g t : ℚ) * ellNParityRat N w p n t) - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℚ) / (V : ℚ) : ℚ) : ℂ) := by
    push_cast
    simp only [cast_ellNParityRat]
  show ‖(∑ t ∈ Tp, (g t : ℂ) * (ellNParity N w p n t : ℂ)) - _‖ ≤ _
  rw [hcx, Complex.norm_ratCast, hR]
  push_cast
  set S : ℝ := ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℝ) * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℝ) *
        ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) with hS
  have hmem : ∀ t ∈ Tp, ∀ f ∈ Fs t, ¬ (p : ℤ) ∣ t ∧ 0 < 4 * (p : ℤ) ^ n - t ^ 2 ∧ 1 ≤ f ∧
      ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 := by
    intro t ht f hf
    simp only [hTp, hFs, mem_filter, mem_Icc] at ht hf
    exact ⟨ht.2, by omega, hf.1.1, hf.2⟩
  have hxnn : ∀ t ∈ Tp, ∀ f ∈ Fs t, 0 ≤ (ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
      (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2 := by
    intro t ht f hf
    obtain ⟨h1, h2, h3, h4⟩ := hmem t ht f hf
    exact ellCount_div_sub_nonneg p n hn t h1 f h3 h4 h2
  have hS : |S| ≤ B * (N : ℝ) ^ 2 * C₁ := by
    have h1 : |S| ≤ ∑ t ∈ Tp, ∑ f ∈ Fs t, B * (N : ℝ) ^ 2 *
        ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun t ht => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun f hf => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hmem t ht f hf
      have hx := hxnn t ht f hf
      have hg0 := abs_symTr_le w p n t (by omega)
      rw [symTr_add_two_eq_symTrace] at hg0
      have hg : |(g t : ℝ)| ≤ B := by
        simpa only [hg, hBdef, Nat.cast_pow] using hg0
      have hfp : (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast fixPlus_le N _
      rw [abs_mul, abs_mul, abs_of_nonneg hx,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ))))]
      have := mul_le_mul hg hfp (Nat.cast_nonneg _) hB
      exact mul_le_mul_of_nonneg_right this hx
    refine h1.trans ?_
    simp only [← Finset.mul_sum]
    have h2 := hC₁ n hn
    have h3 : ∑ t ∈ Tp, ∑ f ∈ Fs t, ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) ≤ C₁ := h2
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc |-2 * S| = 2 * |S| := by rw [abs_mul]; norm_num
    _ ≤ 2 * (B * (N : ℝ) ^ 2 * C₁) := by linarith
    _ = _ := by rw [hBdef]; ring


end RamanujanPeterssonNebentypus
