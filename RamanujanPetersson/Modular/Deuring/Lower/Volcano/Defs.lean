module

public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.Bridge.OrderBasis

/-!
# The congruence condition `IsDiscMod` and the discriminant of `End_F(E_x)`

`IsDiscMod M` says `M ≡ 0` or `3 (mod 4)`. For an ordinary nonsingular `x` over `GaloisField p n`,
`(4q - t²)/(endIndex x)²` satisfies it: it is the negative of the discriminant of the order
`End_F(E_x)`.

## Main definitions

* `IsDiscMod`: the condition `M ≡ 0` or `3 (mod 4)`.

## Main results

* `isDiscMod_mul_sq`: `IsDiscMod M` implies `IsDiscMod (M s²)`.
* `isDiscMod_endIndex`: `IsDiscMod ((4q - t²)/(endIndex x)²)` for ordinary `x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny

/-- `M ≡ 0` or `3 (mod 4)`: the condition for `-M` to be the discriminant of a binary quadratic
form. -/
def IsDiscMod (M : ℤ) : Prop := M % 4 = 0 ∨ M % 4 = 3

/-- If `IsDiscMod M`, then `IsDiscMod (M * s ^ 2)`. -/
theorem isDiscMod_mul_sq {M : ℤ} (s : ℤ) (h : IsDiscMod M) : IsDiscMod (M * s ^ 2) := by
  unfold IsDiscMod at *
  rcases Int.emod_two_eq_zero_or_one s with h0 | h1
  · obtain ⟨k, hk⟩ : (2 : ℤ) ∣ s := Int.dvd_of_emod_eq_zero h0
    subst hk; left; ring_nf; omega
  · obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
    subst hk
    have : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    rw [this]
    have h2 : M * (4 * (k * k + k) + 1) = 4 * (M * (k * k + k)) + M := by ring
    rw [h2]
    generalize M * (k * k + k) = m
    omega

/-- For a prime `p ≥ 5`, `n ≥ 1` and nonsingular `x` over `GaloisField p n` with `p ∤ t`, where
`t = traceFrob (shortW x.1 x.2)`, the quotient `(4pⁿ - t²) / (endIndex x)²` is `≡ 0` or
`3 (mod 4)`; it is the negative of the discriminant of the order `End_F(E_x)`. -/
theorem isDiscMod_endIndex (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (x : GaloisField p n × GaloisField p n) [(shortW x.1 x.2).IsElliptic]
    (hx : 4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0) (hpt : ¬ (p : ℤ) ∣ traceFrob (shortW x.1 x.2)) :
    IsDiscMod ((4 * (p : ℤ) ^ n - traceFrob (shortW x.1 x.2) ^ 2) / (endIndex x : ℤ) ^ 2) := by
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : GaloisField p n) = 0 := by exact_mod_cast h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 h2
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have : ExpChar (GaloisField p n) p := ExpChar.prime Fact.out
  have hW : (shortW x.1 x.2).IsOrdinary p := by
    rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hpt
  obtain ⟨hpos, -, -⟩ := endIndex_spec p hp5 n hn x hx hpt
  obtain ⟨ω, s, m, -, -, h⟩ := exists_basis_endF p hp5 n hn x hx hW
  have hf : ((endIndex x : ℤ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hpos.ne')
  rw [← h, Int.mul_ediv_cancel_left _ hf]
  unfold IsDiscMod
  have hs : s ^ 2 % 4 = 0 ∨ s ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one s with h0 | h1
    · left
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ s := Int.dvd_of_emod_eq_zero h0
      subst hk; ring_nf; omega
    · right
      obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
      subst hk; ring_nf; omega
  omega

end RamanujanPetersson
