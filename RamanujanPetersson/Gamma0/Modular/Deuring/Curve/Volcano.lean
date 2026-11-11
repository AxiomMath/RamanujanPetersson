module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Quotient
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Ops

/-!
# Every order between `ℤ[π]` and `O_K` occurs

Let `W` be an elliptic curve over `F_q`, `q = pⁿ`, with trace `t` prime to `p`, and `f > 0` with
`f² ∣ 4q - t²` and `(4q - t²)/f² ≡ 0, 3 (mod 4)`. Then some elliptic curve over `F_q` with trace
`t` has `[End : ℤ[π]] = f`. The conductor of `ℤ[π]` is prime to `p`, so only `ℓ`-isogenies with
`ℓ ≠ p` are needed: descending along the volcano of `ℓ`-isogenies reaches a curve with
`[End : ℤ[π]] = 1`, and ascending from it reaches index `f`. This holds for every prime `p`.

## Main results

* `exists_endIndexW_eq`: a curve with the trace of `W` and index `f`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset WeierstrassCurve

/-- For an elliptic curve `W` over `F_{pⁿ}`, `n ≥ 1`, with `p ∤ t = traceFrob W`, and `f > 0` with
`f² ∣ 4pⁿ - t²` and `(4pⁿ - t²) / f² ≡ 0` or `3 mod 4`, there is an elliptic curve `W'` over
`F_{pⁿ}` with `traceFrob W' = t` and `endIndexW W' = f`. -/
theorem exists_endIndexW_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (W : WeierstrassCurve (GaloisField p n)) [W.IsElliptic] (hpt : ¬ (p : ℤ) ∣ traceFrob W)
    (f : ℕ) (hf : 0 < f) (hdvd : (f : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - traceFrob W ^ 2)
    (hdisc : ((4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (f : ℤ) ^ 2) % 4 = 0 ∨
      ((4 * (p : ℤ) ^ n - traceFrob W ^ 2) / (f : ℤ) ^ 2) % 4 = 3) :
    ∃ W' : WeierstrassCurve (GaloisField p n), W'.IsElliptic ∧ traceFrob W' = traceFrob W ∧
      endIndexW W' = f := by
  classical
  set t := traceFrob W with ht
  haveI : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hcard : Nat.card (GaloisField p n) = p ^ n := GaloisField.card p n (by omega)
  have hord : ∀ W' : WeierstrassCurve (GaloisField p n), W'.IsElliptic → traceFrob W' = t →
      W'.IsOrdinary p := by
    intro W' hW' hty
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace, hty]
    exact hpt
  have hNp : ∀ ℓ : ℕ, ℓ.Prime → ∀ g : ℕ, ℓ ∣ g → (g : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 → ℓ ≠ p := by
    rintro ℓ hℓ g hg hgN rfl
    have h1 : (ℓ : ℤ) ∣ 4 * (ℓ : ℤ) ^ n - t ^ 2 :=
      (Dvd.dvd.pow (Int.natCast_dvd_natCast.2 hg) two_ne_zero).trans hgN
    have h3 : (ℓ : ℤ) ∣ 4 * (ℓ : ℤ) ^ n := Dvd.dvd.mul_left (dvd_pow_self _ (by omega)) _
    have h4 : (ℓ : ℤ) ∣ t ^ 2 := by simpa using dvd_sub h3 h1
    exact hpt (Prime.dvd_of_dvd_pow (Nat.prime_iff_prime_int.1 hℓ) h4)
  have hdown : ∀ m : ℕ, ∀ V : WeierstrassCurve (GaloisField p n), V.IsElliptic →
      traceFrob V = t → endIndexW V = m →
      ∃ Z : WeierstrassCurve (GaloisField p n), Z.IsElliptic ∧ traceFrob Z = t ∧ endIndexW Z = 1 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro V hV hty hm
      have hVO := hord V hV hty
      obtain ⟨hpos, hdv, -⟩ := endIndexW_spec p n hn V (by rw [hty]; exact hpt)
      rw [hty] at hdv
      by_cases hm1 : m = 1
      · exact ⟨V, hV, hty, by rw [hm, hm1]⟩
      obtain ⟨ℓ, hℓ, hℓm⟩ := Nat.exists_prime_and_dvd hm1
      have hℓp : ℓ ≠ p := hNp ℓ hℓ m hℓm (by rw [← hm]; exact hdv)
      obtain ⟨Z, hZ, htz, hzi⟩ := exists_step_downW hn V hVO ℓ hℓ hℓp (by rw [hm]; exact hℓm)
      have hlt : endIndexW Z < m := by
        have : ℓ * endIndexW Z = m := by rw [hzi, hm]
        have hz0 : 0 < endIndexW Z := by
          rcases Nat.eq_zero_or_pos (endIndexW Z) with h0 | h0
          · rw [h0, mul_zero] at this; omega
          · exact h0
        nlinarith [hℓ.two_le]
      exact ih _ hlt Z hZ (htz.trans hty) rfl
  have hup : ∀ g : ℕ, 0 < g → (g : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 →
      IsDiscMod ((4 * (p : ℤ) ^ n - t ^ 2) / (g : ℤ) ^ 2) →
      ∀ V : WeierstrassCurve (GaloisField p n), V.IsElliptic →
      traceFrob V = t → endIndexW V = 1 →
      ∃ Z : WeierstrassCurve (GaloisField p n), Z.IsElliptic ∧ traceFrob Z = t ∧ endIndexW Z = g := by
    intro g
    induction g using Nat.strong_induction_on with
    | _ g ih =>
      intro hgpos hgd hgD V hV hty hy1
      by_cases hg1 : g = 1
      · exact ⟨V, hV, hty, by rw [hy1, hg1]⟩
      obtain ⟨ℓ, hℓ, hℓg⟩ := Nat.exists_prime_and_dvd hg1
      obtain ⟨h, rfl⟩ := hℓg
      have hgd0 := hgd
      have hgD0 := hgD
      have hℓp : ℓ ≠ p := hNp ℓ hℓ (ℓ * h) (dvd_mul_right _ _) hgd
      have hh0 : 0 < h := Nat.pos_of_ne_zero (by rintro rfl; simp at hgpos)
      obtain ⟨k, hk⟩ := hgd
      have hk' : (4 * (p : ℤ) ^ n - t ^ 2) = (h : ℤ) ^ 2 * ((ℓ : ℤ) ^ 2 * k) := by
        rw [hk]; push_cast; ring
      have hℓ0 : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      have hh0' : (h : ℤ) ≠ 0 := by exact_mod_cast hh0.ne'
      have hq1 : (4 * (p : ℤ) ^ n - t ^ 2) / ((ℓ * h : ℕ) : ℤ) ^ 2 = k := by
        rw [hk]; push_cast
        exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 (mul_ne_zero hℓ0 hh0'))
      have hq2 : (4 * (p : ℤ) ^ n - t ^ 2) / (h : ℤ) ^ 2 = (ℓ : ℤ) ^ 2 * k := by
        rw [hk']; exact Int.mul_ediv_cancel_left _ (pow_ne_zero 2 hh0')
      have hhD : IsDiscMod ((4 * (p : ℤ) ^ n - t ^ 2) / (h : ℤ) ^ 2) := by
        rw [hq2, mul_comm]
        rw [hk, ← hk] at hgD0
        rw [hq1] at hgD
        exact isDiscMod_mul_sq _ hgD
      obtain ⟨Z, hZ, htz, hzi⟩ := ih h (by nlinarith [hℓ.two_le]) hh0 ⟨_, hk'⟩ hhD V hV hty hy1
      have hZO := hord Z hZ htz
      obtain ⟨U, hU, htw, hwi⟩ := exists_step_upW hn Z hZO ℓ hℓ hℓp (by
        unfold UpCondW
        rw [hzi, htz, hcard]
        push_cast
        exact ⟨hgd0, hgD0⟩)
      exact ⟨U, hU, htw.trans htz, by rw [hwi, hzi]⟩
  obtain ⟨Z, hZ, htz, hz1⟩ := hdown _ W inferInstance rfl rfl
  exact hup f hf hdvd hdisc Z hZ htz hz1

end RamanujanPeterssonGeneral
