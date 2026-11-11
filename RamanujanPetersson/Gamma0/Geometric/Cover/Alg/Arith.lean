module

public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.Defs

/-!
# Arithmetic of multiples of a point of prime order `N₀`

## Main results

* `nsmul_eq_zero_iff_of_addOrderOf`: `k • Q = 0 ↔ N₀ ∣ k` for `Q` of order `N₀`.
* `two_nsmul_nsmul_ne_zero`: `2 • (k • Q) ≠ 0` for `Q` of odd prime order `N₀` and `N₀ ∤ k`.
* `mul_invMod_nsmul`: `(ℓ * invMod ℓ N₀) • T = T` when `N₀ • T = 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

variable {A : Type*} [AddCommGroup A]

/-- If `Q` has order `N₀`, then `k • Q = 0 ↔ N₀ ∣ k`. -/
theorem nsmul_eq_zero_iff_of_addOrderOf {Q : A} {N₀ : ℕ} (hord : addOrderOf Q = N₀) (k : ℕ) :
    k • Q = 0 ↔ N₀ ∣ k := by
  rw [← hord]; exact addOrderOf_dvd_iff_nsmul_eq_zero.symm

/-- If `Q` has prime order `N₀ ≠ 2` and `N₀ ∤ k`, then `2 • (k • Q) ≠ 0`. -/
theorem two_nsmul_nsmul_ne_zero {Q : A} {N₀ : ℕ} (hN₀ : N₀.Prime) (h2 : N₀ ≠ 2)
    (hord : addOrderOf Q = N₀) {k : ℕ} (hk : ¬ N₀ ∣ k) : 2 • (k • Q) ≠ 0 := by
  rw [← mul_nsmul', Ne, nsmul_eq_zero_iff_of_addOrderOf hord]
  intro hd
  rcases (Nat.Prime.dvd_mul hN₀).mp hd with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hN₀ Nat.prime_two).mp h)
  · exact hk h

/-- For distinct primes `ℓ` and `N₀` and `N₀ • T = 0`, `(ℓ * invMod ℓ N₀) • T = T`. -/
theorem mul_invMod_nsmul {N₀ ℓ : ℕ} (hN₀ : N₀.Prime) (hℓ : ℓ.Prime) (hne : ℓ ≠ N₀) (T : A)
    (hT : N₀ • T = 0) : (ℓ * invMod ℓ N₀) • T = T := by
  haveI : Fact N₀.Prime := ⟨hN₀⟩
  have hℓ0 : (ℓ : ZMod N₀) ≠ 0 := by
    intro h
    exact hne ((Nat.prime_dvd_prime_iff_eq hN₀ hℓ).mp ((ZMod.natCast_eq_zero_iff _ _).mp h)).symm
  have h1 : ((ℓ * invMod ℓ N₀ : ℕ) : ZMod N₀) = 1 := by
    unfold invMod
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ hℓ0
  have h2 : (ℓ * invMod ℓ N₀) % N₀ = 1 := by
    have := congrArg ZMod.val h1
    rwa [ZMod.val_natCast, ZMod.val_one] at this
  conv_lhs => rw [← Nat.div_add_mod (ℓ * invMod ℓ N₀) N₀, h2, add_nsmul, mul_nsmul, hT, smul_zero,
    zero_add, one_nsmul]

end RamanujanPeterssonGeneral
