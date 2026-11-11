module

public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex

/-!
# Primitive forms of discriminant `-N` exist only for `N ≡ 0, 3 (mod 4)`

If `N ≢ 0, 3 (mod 4)`, no primitive reduced form `[a, b, c]` has `4ac - b² = N`.

## Main results

* `primFormCount_eq_zero_of_not_disc`: `primFormCount N = 0` unless `N % 4 = 0` or `N % 4 = 3`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- If `N % 4` is neither `0` nor `3`, then `primFormCount N = 0`: no primitive reduced form
`[a, b, c]` has `4ac - b² = N`. -/
theorem primFormCount_eq_zero_of_not_disc (N : ℤ) (h : ¬ (N % 4 = 0 ∨ N % 4 = 3)) :
    primFormCount N = 0 := by
  unfold primFormCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨a, b, c⟩ _ ⟨-, hN, -⟩
  apply h
  simp only at hN
  have hb : b ^ 2 % 4 = 0 ∨ b ^ 2 % 4 = 1 := by
    rcases Int.emod_two_eq_zero_or_one b with h0 | h1
    · left
      obtain ⟨k, hk⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero h0
      subst hk; ring_nf; omega
    · right
      obtain ⟨k, hk⟩ : ∃ k, b = 2 * k + 1 := ⟨b / 2, by omega⟩
      subst hk; ring_nf; omega
  have h4 : 4 * a * c = 4 * (a * c) := by ring
  generalize a * c = m at h4
  generalize b ^ 2 = s at hb hN
  omega

end RamanujanPetersson
