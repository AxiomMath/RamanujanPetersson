module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.TowerPrimAux

/-!
# The Hecke relation at `p = 2`

`H(4N) = (3 - (-N/2)) H(N) - 2 [4 ∣ N] H(N/4)` for `N > 0` with `N ≡ 0, 3 (mod 4)`, where `(-N/2)`
is the Kronecker symbol; for odd `p` the relation is `RamanujanPetersson.hurwitz_prime_sq_mul`. For
a form `Q = (a, b, c)`, the index-`2` sublattice `V_j` (`cosetRep 2 j`) is good for `Q`
(`good 2 Q j`) when `4` divides every coefficient of `Q ∘ V_j`. A form of discriminant `4N` with
`N ≡ 0, 3 (mod 4)` whose coefficients are not all even has exactly one good `V_j`, and the number
of good `V_j` for `2 Q` is `1 + (-disc Q/2)` for odd `disc Q`, `1` for even `disc Q` when the
coefficients of `Q` are not all even, and `3` when they are.

## Main results

* `good_unique_two`: a form of discriminant `4N`, `N ≡ 0, 3 (mod 4)`, whose coefficients are not
  all even has exactly one good index-`2` sublattice.
* `card_good_smul_two`: the number of good index-`2` sublattices for `2 Q`.
* `heckeRel_two`: the Hecke relation `HeckeRel 2`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- If `a c - b'² = N` with `N ≡ 0` or `3 mod 4` and `a`, `c` are not both even, then exactly one
of `c`, `a + 2b' + c` and `a` is divisible by `4`. -/
theorem two_arith (a b' c N : ℤ) (h : a * c - b' ^ 2 = N) (hN : N % 4 = 0 ∨ N % 4 = 3)
    (hnd : ¬ (2 ∣ a ∧ 2 ∣ c)) :
    (4 ∣ c ∧ ¬ 4 ∣ (a + 2 * b' + c) ∧ ¬ 4 ∣ a) ∨ (¬ 4 ∣ c ∧ 4 ∣ (a + 2 * b' + c) ∧ ¬ 4 ∣ a) ∨
      (¬ 4 ∣ c ∧ ¬ 4 ∣ (a + 2 * b' + c) ∧ 4 ∣ a) := by
  have hm : N % 4 = ((a % 4) * (c % 4) - (b' % 4) * (b' % 4)) % 4 := by
    rw [← h, pow_two]
    exact (((Int.mod_modEq a 4).symm.mul (Int.mod_modEq c 4).symm).sub
      ((Int.mod_modEq b' 4).symm.mul (Int.mod_modEq b' 4).symm))
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hc : c % 4 = 0 ∨ c % 4 = 1 ∨ c % 4 = 2 ∨ c % 4 = 3 := by omega
  have hb : b' % 4 = 0 ∨ b' % 4 = 1 ∨ b' % 4 = 2 ∨ b' % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hc with hc | hc | hc | hc <;>
    rcases hb with hb | hb | hb | hb <;> rw [ha, hc, hb] at hm <;> omega

/-- If `4ac - b² = 4N`, then `b = 2b'` for some `b'` with `a c - b'² = N`. -/
theorem eq_two_mul_of_disc (a b c N : ℤ) (h : 4 * a * c - b ^ 2 = 4 * N) :
    ∃ b', b = 2 * b' ∧ a * c - b' ^ 2 = N := by
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · obtain ⟨k, hk⟩ : ∃ k, b = 2 * k := ⟨b / 2, by omega⟩
    exact ⟨k, hk, by rw [hk] at h; linarith⟩
  · exfalso
    obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
    rw [hk] at h
    have : 4 * (a * c - k ^ 2 - k - N) = 1 := by linarith
    omega

/-- For `Q = (a, b, c)`, `V_0 = [[2, 0], [0, 1]]` is good for `Q` iff `2 ∣ b` and `4 ∣ c`. -/
theorem good_two_zero (Q : QForm) :
    good 2 Q ⟨0, by norm_num⟩ ↔ (2 : ℤ) ∣ Q.2.1 ∧ (4 : ℤ) ∣ Q.2.2 := by
  unfold good
  rw [dvd_comp_cosetRep_of_lt_iff Q (by norm_num) (by simp)]
  simp [QForm.eval]

/-- For `Q = (a, b, c)`, `V_1 = [[2, 1], [0, 1]]` is good for `Q` iff `2 ∣ 2a + b` and
`4 ∣ a + b + c`. -/
theorem good_two_one (Q : QForm) :
    good 2 Q ⟨1, by norm_num⟩ ↔ (2 : ℤ) ∣ 2 * Q.1 + Q.2.1 ∧ (4 : ℤ) ∣ Q.1 + Q.2.1 + Q.2.2 := by
  unfold good
  rw [dvd_comp_cosetRep_of_lt_iff Q (by norm_num) (by simp)]
  simp [QForm.eval]

/-- For `Q = (a, b, c)`, `V_2 = [[1, 0], [0, 2]]` is good for `Q` iff `4 ∣ a` and `2 ∣ b`. -/
theorem good_two_two (Q : QForm) :
    good 2 Q (Fin.last 2) ↔ (4 : ℤ) ∣ Q.1 ∧ (2 : ℤ) ∣ Q.2.1 := by
  unfold good
  rw [dvd_comp_cosetRep_last_iff Q (by norm_num)]
  norm_num

/-- If `Q` has discriminant `4N` with `N ≡ 0` or `3 mod 4` and its coefficients are not all even,
exactly one `j` satisfies `good 2 Q j`. -/
theorem good_unique_two (Q : QForm) (hQ : ¬ QForm.Dvd 2 Q) (N : ℤ) (hN : N % 4 = 0 ∨ N % 4 = 3)
    (hd : Q.disc = 4 * N) : ∃! j, good 2 Q j := by
  obtain ⟨a, b, c⟩ := Q
  simp only [QForm.disc] at hd
  obtain ⟨b', rfl, hb'⟩ := eq_two_mul_of_disc a b c N hd
  simp only [QForm.Dvd] at hQ
  have hnd : ¬ (2 ∣ a ∧ 2 ∣ c) := fun h => hQ ⟨h.1, ⟨b', rfl⟩, h.2⟩
  have key := two_arith a b' c N hb' hN hnd
  have g0 := good_two_zero (a, 2 * b', c)
  have g1 := good_two_one (a, 2 * b', c)
  have g2 := good_two_two (a, 2 * b', c)
  simp only at g0 g1 g2
  have e0 : (2 : ℤ) ∣ 2 * b' := ⟨b', rfl⟩
  have e1 : (2 : ℤ) ∣ 2 * a + 2 * b' := ⟨a + b', by ring⟩
  have e1' : a + 2 * b' + c = a + 2 * b' + c := rfl
  rcases key with ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩ | ⟨k0, k1, k2⟩
  · refine ⟨⟨0, by norm_num⟩, g0.2 ⟨e0, k0⟩, ?_⟩
    intro j hj
    fin_cases j
    · rfl
    · exfalso; exact k1 (by have := (g1.1 hj).2; omega)
    · exfalso; exact k2 (g2.1 hj).1
  · refine ⟨⟨1, by norm_num⟩, g1.2 ⟨e1, by omega⟩, ?_⟩
    intro j hj
    fin_cases j
    · exfalso; exact k0 (g0.1 hj).2
    · rfl
    · exfalso; exact k2 (g2.1 hj).1
  · refine ⟨Fin.last 2, g2.2 ⟨k2, e0⟩, ?_⟩
    intro j hj
    fin_cases j
    · exfalso; exact k0 (g0.1 hj).2
    · exfalso; exact k1 (by have := (g1.1 hj).2; omega)
    · rfl


/-- For `Q = (a, b, c)`, `V_0` is good for `2 Q` iff `2 ∣ c`. -/
theorem good_smul_two_zero (Q : QForm) :
    good 2 (Q.smul 2) ⟨0, by norm_num⟩ ↔ (2 : ℤ) ∣ Q.2.2 := by
  have h := good_smul_of_lt_iff (p := 2) (by norm_num) Q (j := ⟨0, by norm_num⟩) (by simp)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  simp [QForm.eval]

/-- For `Q = (a, b, c)`, `V_1` is good for `2 Q` iff `2 ∣ a + b + c`. -/
theorem good_smul_two_one (Q : QForm) :
    good 2 (Q.smul 2) ⟨1, by norm_num⟩ ↔ (2 : ℤ) ∣ Q.1 + Q.2.1 + Q.2.2 := by
  have h := good_smul_of_lt_iff (p := 2) (by norm_num) Q (j := ⟨1, by norm_num⟩) (by simp)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  simp [QForm.eval]

/-- For `Q = (a, b, c)`, `V_2` is good for `2 Q` iff `2 ∣ a`. -/
theorem good_smul_two_two (Q : QForm) :
    good 2 (Q.smul 2) (Fin.last 2) ↔ (2 : ℤ) ∣ Q.1 := by
  have h := good_smul_last_iff (p := 2) (by norm_num) Q
  simp only [Nat.cast_ofNat] at h
  rw [h]

/-- The square of an odd integer is `≡ 1 mod 8`. -/
theorem sq_mod_eight (b : ℤ) (hb : b % 2 = 1) : b ^ 2 % 8 = 1 := by
  have : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
  rcases this with h | h | h | h <;> simp [pow_two, Int.mul_emod, h]

/-- The number of `j` with `good 2 (Q.smul 2) j` is `3` if `2` divides every coefficient of `Q`,
`1` if `2 ∣ Q.disc` otherwise, and `1 + kronSym (-Q.disc) 2` if `Q.disc` is odd. -/
theorem card_good_smul_two (Q : QForm) :
    (Nat.card {j : Fin (2 + 1) // good 2 (Q.smul 2) j} : ℤ) =
      if (2 : ℤ) ∣ Q.disc then (if QForm.Dvd 2 Q then (2 : ℤ) + 1 else 1)
      else 1 + kronSym (-Q.disc) 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_three]
  have h0 := good_smul_two_zero Q
  have h1 := good_smul_two_one Q
  have h2 := good_smul_two_two Q
  obtain ⟨a, b, c⟩ := Q
  simp only at h0 h1 h2
  have e0 : (0 : Fin 3) = ⟨0, by norm_num⟩ := rfl
  have e1 : (1 : Fin 3) = ⟨1, by norm_num⟩ := rfl
  have e2 : (2 : Fin 3) = Fin.last 2 := rfl
  rw [e0, e1, e2]
  simp only [h0, h1, h2, QForm.disc, QForm.Dvd]
  have hd : 4 * a * c - b ^ 2 = 4 * (a * c) - b ^ 2 := by ring
  simp only [hd]
  rcases Int.emod_two_eq_zero_or_one b with hb | hb
  · have hb2 : (2 : ℤ) ∣ b ^ 2 := by
      obtain ⟨k, rfl⟩ : (2 : ℤ) ∣ b := by omega
      exact ⟨2 * k ^ 2, by ring⟩
    have hdv : (2 : ℤ) ∣ 4 * (a * c) - b ^ 2 := dvd_sub ⟨2 * (a * c), by ring⟩ hb2
    rw [ite_eq_left hdv]
    split_ifs <;> omega
  · have hb8 := sq_mod_eight b hb
    have hac : (a * c) % 2 = (a % 2) * (c % 2) % 2 := Int.mul_emod _ _ _
    have hdv : ¬ (2 : ℤ) ∣ 4 * (a * c) - b ^ 2 := by omega
    rw [ite_eq_right hdv]
    simp only [kronSym, ite_true]
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hc with hc | hc <;> rw [ha, hc] at hac <;>
      split_ifs <;> omega

/-- For `p = 2`: if `Q.disc = p² N` with `N ≡ 0` or `3 mod 4` and `p` does not divide every
coefficient of `Q`, exactly one `j` satisfies `good p Q j`. -/
theorem good_unique_two' (p : ℕ) (hp2 : p = 2) (Q : QForm) (hQ : ¬ QForm.Dvd (p : ℤ) Q) (N : ℤ)
    (hmod : N % 4 = 0 ∨ N % 4 = 3) (hd : Q.disc = (p : ℤ) ^ 2 * N) : ∃! j, good p Q j := by
  subst hp2
  exact good_unique_two Q (by simpa using hQ) N hmod (by simpa [mul_comm] using hd)

/-- For `p = 2`, the number of `j` with `good p (Q.smul p) j` is `p + 1` if `p` divides every
coefficient of `Q`, `1` if `p ∣ Q.disc` otherwise, and `1 + kronSym (-Q.disc) p` if
`p ∤ Q.disc`. -/
theorem card_good_smul_two' (p : ℕ) (hp2 : p = 2) (Q : QForm) :
    (Nat.card {j : Fin (p + 1) // good p (Q.smul p) j} : ℤ) =
      if (p : ℤ) ∣ Q.disc then (if QForm.Dvd p Q then (p : ℤ) + 1 else 1)
      else 1 + kronSym (-Q.disc) p := by
  subst hp2
  simpa using card_good_smul_two Q

/-- The Hecke relation at `p = 2`: for `N > 0` with `N ≡ 0` or `3 mod 4`,
`H(p² N) = (p + 1 - kronSym (-N) p) H(N) - p H(N / p²)`, the last term only when `p² ∣ N`, where
`H = hurwitz`. -/
theorem hecke_two_aux (p : ℕ) (hp : p.Prime) (hp2 : p = 2) (N : ℤ) (hN : 0 < N)
    (hmod : N % 4 = 0 ∨ N % 4 = 3) :
    hurwitz ((p : ℤ) ^ 2 * N) =
      ((p : ℚ) + 1 - kronSym (-N) p) * hurwitz N -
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
  set A := ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q), wt Q with hA
  have hcard1 : ∑ Q ∈ (redForms_hz ((p : ℤ) ^ 2 * N)).filter (fun Q => ¬ QForm.Dvd (p : ℤ) Q),
      wt Q * (Nat.card {j : Fin (p + 1) // good p Q j} : ℚ) = A := by
    rw [hA]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [Finset.mem_filter] at hQ
    obtain ⟨hQ, hnd⟩ := hQ
    obtain ⟨-, hd⟩ := (mem_redForms_hz hpos).1 hQ
    obtain ⟨j, hj, huniq⟩ := good_unique_two' p hp2 Q hnd N hmod (by rw [hd])
    haveI : Unique {j : Fin (p + 1) // good p Q j} :=
      ⟨⟨⟨j, hj⟩⟩, fun x => Subtype.ext (huniq x.1 x.2)⟩
    rw [Nat.card_unique]; simp
  have hdiv : ∑ Q' ∈ redForms_hz N, wt (Q'.smul (p : ℤ)) *
      (Nat.card {j : Fin (p + 1) // good p (Q'.smul (p : ℤ)) j} : ℚ) =
      ∑ Q' ∈ redForms_hz N, wt Q' *
        (((if (p : ℤ) ∣ N then (if QForm.Dvd (p : ℤ) Q' then (p : ℤ) + 1 else 1)
          else 1 + kronSym (-N) p : ℤ)) : ℚ) := by
    refine Finset.sum_congr rfl fun Q' hQ' => ?_
    obtain ⟨-, hd⟩ := (mem_redForms_hz hN).1 hQ'
    obtain ⟨h1, -⟩ := (mem_redForms_hz hN).1 hQ'
    have := card_good_smul_two' p hp2 Q'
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
  · have hJ : kronSym (-N) p = 0 := kronSym_eq_zero_of_dvd p hp N hpN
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
          else 1 + kronSym (-N) p : ℤ)) : ℚ) =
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
          else 1 + kronSym (-N) p : ℤ)) : ℚ) = (1 + (kronSym (-N) p : ℚ)) * hurwitz N := by
      rw [← hsumN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q' _ => ?_
      rw [ite_eq_right hpN]; push_cast; ring
    rw [this] at hec
    linarith


/-- The Hecke relation `HeckeRel 2`. -/
theorem heckeRel_two : HeckeRel 2 := fun N hN hmod => hecke_two_aux 2 Nat.prime_two rfl N hN hmod

end RamanujanPeterssonGeneral
