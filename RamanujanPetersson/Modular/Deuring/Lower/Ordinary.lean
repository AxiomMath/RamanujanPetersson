module

public import RamanujanPetersson.Modular.Deuring.Exists.Ordinary
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction
public import RamanujanPetersson.Modular.Deuring.Bridge.OrderBasis
public import RamanujanPetersson.Modular.Deuring.ClassGroup.Forms
public import RamanujanPetersson.Modular.Deuring.IsoClass
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndexScale
public import RamanujanPetersson.Modular.Deuring.OutsideHasse

/-!
# The lower bound for `traceCount t` when `p ∤ t`

For a prime `p ≥ 5`, `q = pⁿ` and `t` with `p ∤ t` and `t² < 4q`,
`(q - 1)/2 · H(4q - t²) ≤ traceCount (GaloisField p n) t`. For a complete set `X` of
representatives of the `scaleAB`-orbits (the isomorphism classes) of nonsingular curves
`y² = x³ + ax + b` with trace `t`, and every `f > 0` with `f² ∣ 4q - t²`, at least
`primFormCount ((4q - t²)/f²)` elements `x ∈ X` have `endIndex x = f`.

## Main results

* `exists_complete_reps_traceCount`: a complete set of representatives `X` of the curves with trace
  `t`, with `traceCount F t = (#F - 1) · ∑_{x ∈ X} 1/autCard x`.
* `card_endIndex_eq_ge`: `primFormCount ((4q - t²)/f²) ≤ #{x ∈ X | endIndex x = f}`.
* `traceCount_ge_ordinary`: `(q - 1)/2 · H(4q - t²) ≤ traceCount (GaloisField p n) t`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open Finset

/-- If `N % 4` is neither `0` nor `3`, there is no primitive reduced form `[a, b, c]` with
`4ac - b² = N`: `primFormCount N = 0`. -/
lemma primFormCount_eq_zero_of_mod (N : ℤ) (h : ¬ (N % 4 = 0 ∨ N % 4 = 3)) :
    primFormCount N = 0 := by
  unfold primFormCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b, c⟩ - ⟨-, hd, -⟩
  apply h
  simp only at hd
  have hN : N = 4 * (a * c) - b ^ 2 := by rw [← hd]; ring
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' b
  · subst hk
    have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · subst hk
    have : (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 := by ring
    omega

/-- Over a finite field `F` with `2 ≠ 0` and `3 ≠ 0` there is a finite set `X` of pairs `(a, b)`,
each with `y² = x³ + ax + b` nonsingular of trace `t`, no two in the same `scaleAB`-orbit, and
meeting the orbit of every nonsingular pair of trace `t`; and
`traceCount F t = (#F - 1) · ∑_{x ∈ X} 1 / autCard x`. -/
theorem exists_complete_reps_traceCount {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (t : ℤ) :
    ∃ X : Finset (F × F),
      (∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t) ∧
      (∀ x ∈ X, ∀ y ∈ X, ∀ u : Fˣ, scaleAB u x = y → x = y) ∧
      (∀ y : F × F, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 → traceFrob (shortW y.1 y.2) = t →
        ∃ x ∈ X, ∃ u : Fˣ, scaleAB u x = y) ∧
      (traceCount F t : ℚ) = ((Fintype.card F : ℚ) - 1) * ∑ x ∈ X, 1 / (autCard x : ℚ) := by
  exact exists_reps_traceCount_complete h2 t

/-- Let `p ≥ 5` be prime, `n ≥ 1`, `p ∤ t` and `t² < 4pⁿ`, and let `X` be a set of pairs over
`GaloisField p n` of trace `t`, nonsingular, pairwise in distinct `scaleAB`-orbits and meeting the
orbit of every nonsingular pair of trace `t`. For `f > 0` with `f² ∣ 4pⁿ - t²`,
`primFormCount ((4pⁿ - t²) / f²) ≤ #{x ∈ X | endIndex x = f}`. -/
theorem card_endIndex_eq_ge (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    (X : Finset (GaloisField p n × GaloisField p n))
    (hX : ∀ x ∈ X, 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, ∀ u : (GaloisField p n)ˣ, scaleAB u x = y → x = y)
    (hcomplete : ∀ y : GaloisField p n × GaloisField p n, 4 * y.1 ^ 3 + 27 * y.2 ^ 2 ≠ 0 →
      traceFrob (shortW y.1 y.2) = t → ∃ x ∈ X, ∃ u : (GaloisField p n)ˣ, scaleAB u x = y)
    (f : ℕ) (hf : 0 < f) (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) :
    primFormCount ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) ≤ #{x ∈ X | endIndex x = f} := by
  by_cases hmod : ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) % 4 = 0 ∨
      ((4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2) % 4 = 3
  swap
  · rw [primFormCount_eq_zero_of_mod _ hmod]; exact Nat.zero_le _
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨x₀, hx₀, hxt⟩ := exists_traceFrob_eq_of_ordinary p hp5 n hn t hpt ht
  obtain ⟨y, hy, hyt, hyf⟩ := exists_endIndex_eq p hp5 n hn x₀ hx₀ (by rw [hxt]; exact hpt) f hf
    (by rw [hxt]; exact hdvd) (by rw [hxt]; exact hmod)
  rw [hxt] at hyt
  obtain ⟨z, hzX, u, hu⟩ := hcomplete y hy hyt
  have hz := (hX z hzX).1
  have hzt := (hX z hzX).2
  haveI := shortW_isElliptic h2 z.1 z.2 hz
  have hzf : endIndex z = f := by
    rw [← hyf, ← hu]; exact (endIndex_scaleAB h2 u z hz).symm
  have hpz : ¬ (p : ℤ) ∣ traceFrob (shortW z.1 z.2) := by rw [hzt]; exact hpt
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have htr : traceFrob (shortW z.1 z.2) = (shortW z.1 z.2).frobeniusTrace :=
    traceFrob_eq_frobeniusTrace _
  have hW : (shortW z.1 z.2).IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← htr]; exact hpz
  have hP := card_classGroup_le p hp5 n hn z hz hW X
    (fun y' hy' hty' => hcomplete y' hy' (hty'.trans hzt))
    (fun w hw => ⟨(hX w hw).1, (hX w hw).2.trans hzt.symm⟩) hdist
  rw [hzf] at hP
  obtain ⟨ω, s, m, hbasis, hω, hrel⟩ := exists_basis_endF p hp5 n hn z hz hW
  rw [hzf, hzt] at hrel
  have hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2 := by linarith
  have hN : 0 < 4 * m - s ^ 2 := by
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (f : ℤ)) hneg
    linarith
  have hf0 : (f : ℤ) ≠ 0 := by exact_mod_cast hf.ne'
  have hdiv : (4 * (p : ℤ) ^ n - t ^ 2) / (f : ℤ) ^ 2 = 4 * m - s ^ 2 := by
    rw [← hrel, Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hf0)]
  rw [hdiv]
  calc _ = _ := (card_classGroup_eq_primFormCount (TauCeti.OrdinaryEnd hW) ω s m hbasis hω
        (by linarith)).symm
    _ ≤ _ := hP


/-- For a prime `p ≥ 5`, `n ≥ 1` and `t` with `p ∤ t` and `t² < 4pⁿ`,
`(pⁿ - 1)/2 · hurwitz (4pⁿ - t²) ≤ traceCount (GaloisField p n) t`. -/
theorem traceCount_ge_ordinary (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n) :
    ((p : ℚ) ^ n - 1) / 2 * hurwitz (4 * (p : ℤ) ^ n - t ^ 2) ≤
      (traceCount (GaloisField p n) t : ℚ) := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  obtain ⟨X, hX, hdist, hcomplete, hcount⟩ := exists_complete_reps_traceCount (F := GaloisField p n) h2
    (by
      intro h
      have h3 : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
      have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 h3
      have := Nat.le_of_dvd (by norm_num) this
      omega) t
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have h3 : ((3 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 h3
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hNpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2 := by linarith
  have hx_eq : ∀ x ∈ X, 1 / (autCard x : ℚ) =
      1 / (unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / (endIndex x : ℤ) ^ 2) : ℚ) ∧ 0 < endIndex x ∧
      ((endIndex x : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) := by
    intro x hxX
    obtain ⟨hx1, hx2⟩ := hX x hxX
    have hpt' : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2) := by rw [hx2]; exact hpt
    haveI := isElliptic_shortW h2 x.1 x.2 hx1
    obtain ⟨hpos, hdvd, hcard⟩ := endIndex_spec p hp5 n hn x hx1 hpt'
    rw [hx2] at hdvd hcard
    refine ⟨?_, hpos, hdvd⟩
    rw [autCard_eq_card_units h2 h3 x hx1]
    have : Nat.card (TauCeti.Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)ˣ =
        Nat.card (EndF x)ˣ := rfl
    rw [this, hcard]
  let T : Finset ℤ := (Finset.Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2)).filter
    (fun f => f ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
  have hmaps : ∀ x ∈ X, (endIndex x : ℤ) ∈ T := by
    intro x hxX
    obtain ⟨-, hpos, hdvd⟩ := hx_eq x hxX
    simp only [T, Finset.mem_filter, Finset.mem_Icc]
    have hle : (endIndex x : ℤ) ^ 2 ≤ 4 * (p : ℤ) ^ n - t ^ 2 := Int.le_of_dvd hNpos hdvd
    have h1 : (1 : ℤ) ≤ endIndex x := by exact_mod_cast hpos
    exact ⟨⟨h1, by nlinarith⟩, hdvd⟩
  have hfib := Finset.sum_fiberwise_of_maps_to (s := X) (t := T) (g := fun x => (endIndex x : ℤ))
    hmaps (fun x => 1 / (autCard x : ℚ))
  have hcardp : (Fintype.card (GaloisField p n) : ℚ) = (p : ℚ) ^ n := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p n (by omega)]; push_cast; rfl
  have hq : (0 : ℚ) ≤ (p : ℚ) ^ n - 1 := by
    have : (1 : ℚ) ≤ (p : ℚ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    linarith
  have hsum : hurwitz (4 * (p : ℤ) ^ n - t ^ 2) / 2 ≤ ∑ x ∈ X, 1 / (autCard x : ℚ) := by
    rw [← hfib, hurwitz_eq_sum_prim _ hNpos, Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hj
    obtain ⟨⟨hj1, hjN⟩, hjd⟩ := hj
    have hjpos : 0 < j := hj1
    have hMpos : 0 < (4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2 :=
      Int.ediv_pos_of_pos_of_dvd hNpos (by positivity) hjd
    have hcongr : ∀ x ∈ Finset.filter (fun x => (endIndex x : ℤ) = j) X,
        1 / (autCard x : ℚ) = 1 / (unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ) := by
      intro x hxm
      rw [Finset.mem_filter] at hxm
      rw [(hx_eq x hxm.1).1, hxm.2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hjt : ((j.toNat : ℕ) : ℤ) = j := Int.toNat_of_nonneg hjpos.le
    have hcardge := card_endIndex_eq_ge p hp5 n hn t hpt ht X hX hdist hcomplete j.toNat
      (by omega) (by rw [hjt]; exact hjd)
    rw [hjt] at hcardge
    have hfilt : Finset.filter (fun x => (endIndex x : ℤ) = j) X =
        Finset.filter (fun x => endIndex x = j.toNat) X := by
      refine Finset.filter_congr fun x _ => ?_
      omega
    rw [hfilt, hurwitzPrim_eq _ hMpos]
    have hu : (0 : ℚ) < unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) := by
      unfold unitCount; split_ifs <;> norm_num
    calc 2 * (primFormCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ) /
          unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) / 2
        = (primFormCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ) *
          (1 / (unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ)) := by field_simp
      _ ≤ (#(Finset.filter (fun x => endIndex x = j.toNat) X) : ℚ) *
          (1 / (unitCount ((4 * (p : ℤ) ^ n - t ^ 2) / j ^ 2) : ℚ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcardge) (by positivity)
  rw [hcount, hcardp]
  calc ((p : ℚ) ^ n - 1) / 2 * hurwitz (4 * (p : ℤ) ^ n - t ^ 2)
      = ((p : ℚ) ^ n - 1) * (hurwitz (4 * (p : ℤ) ^ n - t ^ 2) / 2) := by ring
    _ ≤ ((p : ℚ) ^ n - 1) * ∑ x ∈ X, 1 / (autCard x : ℚ) :=
        mul_le_mul_of_nonneg_left hsum hq


end RamanujanPetersson
