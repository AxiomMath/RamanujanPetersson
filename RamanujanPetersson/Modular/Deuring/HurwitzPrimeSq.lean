module

public import RamanujanPetersson.Modular.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import RamanujanPetersson.Modular.Deuring.Hurwitz.Hecke
public import RamanujanPetersson.Modular.Deuring.Hurwitz.Scale

/-!
# The Hecke relation for `H(p² N)` and the vanishing of `hurwitzP` at non-supersingular `p ∣ t`

For an odd prime `p` and `N ≥ 1`, `H(p² N) = (p + 1 - (-N/p)) H(N) - p H(N/p²)`, where `(-N/p)` is
the Legendre symbol (`0` if `p ∣ N`) and the last term is present only if `p² ∣ N`: the classical
Hurwitz class number relation (Cohen, Zagier).

Consequence (Waterhouse's list): for a prime `p ≥ 5` and `q = pⁿ` with `n ≥ 1`, if `p ∣ t`,
`t² ≤ 4q` and `t ∉ {0, ±√q, ±2√q}`, then `hurwitzP p (4q - t²) = 0`.

## Main results

* `hurwitz_prime_sq_mul`: the Hurwitz class number relation for `H(p² N)`.
* `hurwitzP_sq_mul`: `hurwitzP p (p² M) = hurwitzP p M - (-M/p) H(M)` for `M > 0`.
* `hurwitzP_eq_zero_of_dvd`: `hurwitzP p (4pⁿ - t²) = 0` when `p ∣ t`, `t² ≤ 4pⁿ` and
  `t ∉ {0, ±√(pⁿ), ±2√(pⁿ)}`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- The Hurwitz class number relation: for an odd prime `p` and `N > 0`,
`H(p² N) = (p + 1 - (-N/p)) H(N) - p H(N/p²)`, where `(-N/p)` is `jacobiSym (-N) p` and the last
term is present only if `p² ∣ N`. -/
theorem hurwitz_prime_sq_mul (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (N : ℤ) (hN : 0 < N) :
    hurwitz ((p : ℤ) ^ 2 * N) =
      ((p : ℚ) + 1 - jacobiSym (-N) p) * hurwitz N -
        if (p : ℤ) ^ 2 ∣ N then (p : ℚ) * hurwitz (N / (p : ℤ) ^ 2) else 0 := by
  classical
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have hpos : 0 < (p : ℤ) ^ 2 * N := by positivity
  have hH : hurwitz ((p : ℤ) ^ 2 * N) = ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), wt Q :=
    hurwitz_eq_sum_hz _ hpos
  have hHN : hurwitz N = ∑ Q ∈ redForms_hz N, wt Q := hurwitz_eq_sum_hz _ hN
  have split : ∀ f : QForm → ℚ, ∑ Q ∈ redForms_hz ((p : ℤ) ^ 2 * N), f Q =
      ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q), f Q +
        ∑ Q' ∈ redForms_hz N, f (Q'.smul (p : ℤ)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not (redForms_hz ((p : ℤ) ^ 2 * N)) (QForm.Dvd (p : ℤ)),
      add_comm, sum_dvd_smul hP hN]
  have hec := hecke_identity p N hp hN
  rw [split] at hec
  set A := ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q),
    wt Q with hA
  have hcard1 : ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q),
      wt Q * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) = A := by
    rw [hA]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.mem_filter] at hQ
    obtain ⟨hQ, hnd⟩ := hQ
    obtain ⟨-, hd⟩ := (mem_redForms_hz hpos).1 hQ
    obtain ⟨j, hj, huniq⟩ := good_unique p hp hp2 Q hnd (by rw [hd]; exact ⟨N, rfl⟩)
    have : Unique {j : Fin (p + 1) // good p Q j} :=
      ⟨⟨⟨j, hj⟩⟩, fun x => Subtype.ext (huniq x.1 x.2)⟩
    rw [Nat.card_unique]; simp
  have hdiv : ∑ Q' ∈ redForms_hz N, wt (Q'.smul (p : ℤ)) *
      (Nat.card {j : Fin (p + 1) // good p (Q'.smul (p : ℤ)) j} : ℚ) =
      ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + jacobiSym (-N) p : ℤ)) : ℚ) := by
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    obtain ⟨-, hd⟩ := (mem_redForms_hz hN).1 hQ'
    obtain ⟨h1, -⟩ := (mem_redForms_hz hN).1 hQ'
    have := card_good_smul p hp hp2 Q' (by rw [hd]; exact hN)
    rw [wt_smul hP, ← hd]
    congr 1
    rw [← this]; simp
  rw [hcard1, hdiv] at hec
  have hS : ∑ Q' ∈ redForms_hz N, wt (Q'.smul (p : ℤ)) = hurwitz N := by
    rw [hHN]; exact Finset.sum_congr rfl fun Q' _ => wt_smul hP Q'
  have hHsplit : hurwitz ((p : ℤ) ^ 2 * N) = A + hurwitz N := by
    rw [hH, split, ← hS]
  rw [← hHN] at hec
  have hsumN : ∑ Q' ∈ redForms_hz N, wt Q' = hurwitz N := hHN.symm
  by_cases hpN : (p : ℤ) ∣ N
  · have hJ : jacobiSym (-N) p = 0 := by
      rw [jacobiSym.eq_zero_iff]
      refine ⟨hp.ne_zero, fun h1 => ?_⟩
      have h2 : (p : ℤ) ∣ ((-N).gcd (p : ℤ) : ℤ) :=
        Int.dvd_coe_gcd ((dvd_neg).2 hpN) dvd_rfl
      rw [h1] at h2
      have := Int.eq_one_of_dvd_one (by positivity) h2
      have := hp.one_lt
      omega
    have hdsum : ∑ Q' ∈ (redForms_hz N).filter (QForm.Dvd (p : ℤ)), wt Q' =
        if (p : ℤ) ^ 2 ∣ N then hurwitz (N / (p : ℤ) ^ 2) else 0 := by
      split_ifs with h2
      · obtain ⟨D, hD⟩ := h2
        have hD0 : 0 < D := by
          rw [hD] at hN; exact pos_of_mul_pos_right hN hP2.le
        have hND : N / (p : ℤ) ^ 2 = D := by rw [hD]; exact Int.mul_ediv_cancel_left _ hP2.ne'
        have := sum_dvd_smul hP hD0 wt
        rw [← hD] at this
        rw [hND, hurwitz_eq_sum_hz _ hD0, this]
        exact Finset.sum_congr rfl fun Q' _ => wt_smul hP Q'
      · apply Finset.sum_eq_zero
        intro Q' hQ'
        exfalso
        rw [Finset.mem_filter] at hQ'
        obtain ⟨hQ', hdv⟩ := hQ'
        obtain ⟨Q0, hQ0⟩ := QForm.dvd_iff.1 hdv
        obtain ⟨-, hd⟩ := (mem_redForms_hz hN).1 hQ'
        apply h2
        refine ⟨Q0.disc, ?_⟩
        rw [← hd, hQ0, QForm.smul_disc]
    have hexp : ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + jacobiSym (-N) p : ℤ)) : ℚ) =
        hurwitz N + (p : ℚ) * ∑ Q' ∈ (redForms_hz N).filter (QForm.Dvd (p : ℤ)), wt Q' := by
      rw [Finset.sum_filter, Finset.mul_sum, ← hsumN, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun Q' _ => ?_
      rw [ite_eq_left hpN]
      by_cases hd : QForm.Dvd (p : ℤ) Q'
      · simp only [ite_eq_left hd]; push_cast; ring
      · simp only [ite_eq_right hd]; push_cast; ring
    rw [hexp, hdsum] at hec
    rw [hHsplit, hJ, mul_ite, mul_zero] at *
    push_cast
    linarith
  · have hp2N : ¬ (p : ℤ) ^ 2 ∣ N := fun h => hpN (dvd_trans (dvd_pow_self _ two_ne_zero) h)
    rw [ite_eq_right hp2N, hHsplit]
    have : ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + jacobiSym (-N) p : ℤ)) : ℚ) = (1 + (jacobiSym (-N) p : ℚ)) * hurwitz N := by
      rw [← hsumN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q' _ => ?_
      rw [ite_eq_right hpN]; push_cast; ring
    rw [this] at hec
    linarith

/-- For an odd prime `p` and `M > 0`, `hurwitzP p (p² M) = hurwitzP p M - (-M/p) H(M)`, where
`(-M/p)` is `jacobiSym (-M) p`. -/
theorem hurwitzP_sq_mul (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (M : ℤ) (hM : 0 < M) :
    hurwitzP p ((p : ℤ) ^ 2 * M) = hurwitzP p M - jacobiSym (-M) p * hurwitz M := by
  have hP2 : ((p : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.ne_zero)
  have h := hurwitz_prime_sq_mul p hp hp2 M hM
  unfold hurwitzP
  rw [ite_eq_left ⟨M, rfl⟩, Int.mul_ediv_cancel_left _ hP2, h]
  ring

/-- For a prime `p ≥ 5`, `n ≥ 1` and an integer `t` with `p ∣ t`, `t² ≤ 4pⁿ`, `t ≠ 0`, `t² ≠ pⁿ`
and `t² ≠ 4pⁿ`, `hurwitzP p (4pⁿ - t²) = 0`. -/
theorem hurwitzP_eq_zero_of_dvd (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : (p : ℤ) ∣ t) (ht : t ^ 2 ≤ 4 * (p : ℤ) ^ n) (h0 : t ≠ 0)
    (h1 : t ^ 2 ≠ (p : ℤ) ^ n) (h2 : t ^ 2 ≠ 4 * (p : ℤ) ^ n) :
    hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hP : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hP5 : (5 : ℤ) ≤ p := by exact_mod_cast hp5
  induction n using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    obtain ⟨u, rfl⟩ := hpt
    have hu0 : u ≠ 0 := fun h => h0 (by rw [h]; ring)
    have e : ((p : ℤ) * u) ^ 2 = (p : ℤ) ^ 2 * u ^ 2 := by ring
    rcases Nat.lt_or_ge n 3 with hn3 | hn3
    · exfalso
      interval_cases n
      · have : (p : ℤ) * u ^ 2 ≤ 4 := by
          have h := ht
          simp only [pow_one] at h
          nlinarith
        have : 0 < u ^ 2 := by positivity
        nlinarith
      · have hu : u ^ 2 ≤ 4 := by
          have h := ht
          nlinarith
        have hu1 : u ^ 2 ≠ 1 := fun h => h1 (by nlinarith)
        have hu4 : u ^ 2 ≠ 4 := fun h => h2 (by nlinarith)
        have : |u| ≤ 2 := by nlinarith [abs_nonneg u, sq_abs u]
        have hu' := abs_le.1 this
        obtain ⟨hl, hr⟩ := hu'
        interval_cases u <;> simp_all
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : 1 ≤ m := by omega
      set M : ℤ := 4 * (p : ℤ) ^ m - u ^ 2 with hMdef
      have hpm : (p : ℤ) ^ (m + 2) = (p : ℤ) ^ 2 * (p : ℤ) ^ m := by ring
      have hEq : 4 * (p : ℤ) ^ (m + 2) - ((p : ℤ) * u) ^ 2 = (p : ℤ) ^ 2 * M := by
        rw [hMdef, hpm, e]; ring
      have hP2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
      have hMpos : 0 < M := by
        have hle : u ^ 2 ≤ 4 * (p : ℤ) ^ m := by
          rw [hpm, e] at ht; nlinarith
        have hne : u ^ 2 ≠ 4 * (p : ℤ) ^ m := fun h => h2 (by rw [hpm, e, h]; ring)
        omega
      rw [hEq, hurwitzP_sq_mul p hp hp2 M hMpos]
      by_cases hpu : (p : ℤ) ∣ u
      · have hpM : (p : ℤ) ∣ M := by
          rw [hMdef]
          exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
            (dvd_pow hpu (by norm_num))
        have hJ : jacobiSym (-M) p = 0 := by
          rw [jacobiSym.eq_zero_iff]
          refine ⟨hp.ne_zero, fun h1 => ?_⟩
          have h2 : (p : ℤ) ∣ ((-M).gcd (p : ℤ) : ℤ) :=
            Int.dvd_coe_gcd ((dvd_neg).2 hpM) dvd_rfl
          rw [h1] at h2
          have := Int.eq_one_of_dvd_one (by positivity) h2
          omega
        have hih := ih m (by omega) hm u hpu (by
            rw [hpm, e] at ht; nlinarith) hu0
          (fun h => h1 (by rw [hpm, e, h]))
          (fun h => h2 (by rw [hpm, e, h]; ring))
        rw [hJ]; simp [hih, hMdef]
      · have hpM : ¬ (p : ℤ) ∣ M := by
          intro h
          apply hpu
          have : (p : ℤ) ∣ u ^ 2 := by
            have h3 : (p : ℤ) ∣ 4 * (p : ℤ) ^ m :=
              dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
            have := dvd_sub h3 h
            simpa [hMdef] using this
          exact Int.Prime.dvd_pow' hp this
        have hnd2 : ¬ (p : ℤ) ^ 2 ∣ M := fun h => hpM (dvd_trans (dvd_pow_self _ two_ne_zero) h)
        have hJ : jacobiSym (-M) p = 1 := by
          have hcop : u.gcd (p : ℤ) = 1 := by
            have := (Int.isCoprime_iff_gcd_eq_one (m := u) (n := (p : ℤ))).1 ?_
            · exact this
            · have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
              exact (Prime.coprime_iff_not_dvd hpp).2 hpu |>.symm
          have hmod : (-M) % (p : ℤ) = (u ^ 2) % (p : ℤ) := by
            apply (Int.modEq_iff_dvd.2 _)
            have : u ^ 2 - -M = 4 * (p : ℤ) ^ m := by rw [hMdef]; ring
            rw [this]
            exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
          rw [jacobiSym.mod_left' hmod]
          exact jacobiSym.sq_one' hcop
        have hP : hurwitzP p M = hurwitz M := by
          unfold hurwitzP; rw [ite_eq_right hnd2]; simp
        rw [hJ, hP]; simp

end RamanujanPetersson
