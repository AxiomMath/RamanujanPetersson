module

public import Mathlib

/-!
# Algebra for ascending `ℓ`-isogenies

If `4m - s² = ℓ² D` with `D ≡ 0, 3 (mod 4)`, then `X² - s X + m` has a root `r` modulo `ℓ²` with
`ℓ ∣ s - 2r`. Two finite abelian groups `X`, `Y` of order `ℓ⁴`, killed by `ℓ²` and each generated
by one element over `ℤ[γ]`, where `γ² = ℓ c γ - ℓ² d`, admit no `γ`-equivariant homomorphisms
`Φ : X → Y`, `Ψ : Y → X` with `Ψ Φ = ℓ` and both kernels nonzero.

## Main results

* `Up.exists_root_of_disc`: the root `r` of `X² - s X + m` modulo `ℓ²`.
* `Up.disc_of_upcond`: `4m - s² = ℓ² D` with `D ≡ 0, 3 (mod 4)`, from the same condition on
  `e² (4m - s²)` and `ℓ e`.
* `Up.coord_unique`: if `a P + b γ P = 0`, then `ℓ² ∣ a` and `ℓ² ∣ b`.
* `Up.up_contradiction`: the non-existence of `Φ` and `Ψ`.
-/

@[expose] public section

namespace RamanujanPetersson.Up

/-- If `ℓ` is prime and `4m - s² = ℓ² D` with `D ≡ 0` or `3 (mod 4)`, there is `r` with
`ℓ ∣ s - 2r` and `ℓ² ∣ r² - s r + m`. -/
theorem exists_root_of_disc (ℓ : ℕ) (hℓ : ℓ.Prime) (s m D : ℤ)
    (hD : 4 * m - s ^ 2 = (ℓ : ℤ) ^ 2 * D) (hmod : D % 4 = 0 ∨ D % 4 = 3) :
    ∃ r : ℤ, (ℓ : ℤ) ∣ s - 2 * r ∧ (ℓ : ℤ) ^ 2 ∣ r ^ 2 - s * r + m := by
  by_cases h2 : ℓ = 2
  · subst h2
    have hs : (2 : ℤ) ∣ s := by
      have : (s ^ 2) % 2 = 0 := by push_cast at hD; omega
      rcases Int.emod_two_eq_zero_or_one s with h | h
      · exact Int.dvd_of_emod_eq_zero h
      · exfalso
        obtain ⟨k, hk⟩ : ∃ k, s = 2 * k + 1 := ⟨s / 2, by omega⟩
        subst hk
        ring_nf at this; omega
    obtain ⟨s', rfl⟩ := hs
    push_cast at hD
    have hD' : m - s' ^ 2 = D := by nlinarith
    rcases hmod with h | h
    · refine ⟨s', ⟨0, by push_cast; ring⟩, ?_⟩
      have : s' ^ 2 - 2 * s' * s' + m = D := by nlinarith
      push_cast
      rw [show s' ^ 2 - 2 * s' * s' + m = D by nlinarith]
      omega
    · refine ⟨s' + 1, ⟨-1, by ring⟩, ?_⟩
      push_cast
      have : (s' + 1) ^ 2 - 2 * s' * (s' + 1) + m = D + 1 := by nlinarith
      rw [this]
      omega
  · have hcop : IsCoprime (2 : ℤ) (ℓ : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have := (Nat.coprime_primes Nat.prime_two hℓ).2 (Ne.symm h2)
      exact_mod_cast this
    have hcop2 : IsCoprime (2 : ℤ) ((ℓ : ℤ) ^ 2) := hcop.pow_right
    obtain ⟨u, v, huv⟩ := hcop2
    refine ⟨s * u, ?_, ?_⟩
    · refine ⟨s * v * (ℓ : ℤ), ?_⟩
      have : s - 2 * (s * u) = s * (ℓ : ℤ) ^ 2 * v := by linear_combination (-s) * huv
      rw [this]; ring
    · have h4 : (4 : ℤ) * ((s * u) ^ 2 - s * (s * u) + m) =
          (2 * (s * u) - s) ^ 2 + (4 * m - s ^ 2) := by ring
      have e1 : 2 * (s * u) - s = -(s * (ℓ : ℤ) ^ 2 * v) := by linear_combination s * huv
      have hdvd : (ℓ : ℤ) ^ 2 ∣ 4 * ((s * u) ^ 2 - s * (s * u) + m) := by
        rw [h4, hD, e1]
        exact ⟨(s * v) ^ 2 * (ℓ : ℤ) ^ 2 + D, by ring⟩
      have hc4 : IsCoprime ((ℓ : ℤ) ^ 2) 4 := by
        have : IsCoprime (ℓ : ℤ) 2 := hcop.symm
        have := this.pow_left (m := 2)
        simpa using this.mul_right this
      exact hc4.dvd_of_dvd_mul_left hdvd

/-- If `ℓ, e > 0`, `e² (4m - s²) = T`, `(ℓ e)² ∣ T` and `T / (ℓ e)² ≡ 0` or `3 (mod 4)`, then
`4m - s² = ℓ² D` for some `D ≡ 0` or `3 (mod 4)`. -/
theorem disc_of_upcond (ℓ e : ℕ) (hℓ : 0 < ℓ) (he : 0 < e) (s m T : ℤ)
    (hdisc : (e : ℤ) ^ 2 * (4 * m - s ^ 2) = T) (h1 : ((ℓ * e : ℕ) : ℤ) ^ 2 ∣ T)
    (h2 : (T / ((ℓ * e : ℕ) : ℤ) ^ 2) % 4 = 0 ∨ (T / ((ℓ * e : ℕ) : ℤ) ^ 2) % 4 = 3) :
    ∃ D : ℤ, 4 * m - s ^ 2 = (ℓ : ℤ) ^ 2 * D ∧ (D % 4 = 0 ∨ D % 4 = 3) := by
  have he0 : ((e : ℤ) ^ 2) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ := h1
  refine ⟨k, ?_, ?_⟩
  · have : (e : ℤ) ^ 2 * (4 * m - s ^ 2) = (e : ℤ) ^ 2 * ((ℓ : ℤ) ^ 2 * k) := by
      rw [hdisc, hk]; push_cast; ring
    exact mul_left_cancel₀ he0 this
  · have hq : T / ((ℓ * e : ℕ) : ℤ) ^ 2 = k := by
      rw [hk]
      have hne : ((ℓ * e : ℕ) : ℤ) ^ 2 ≠ 0 := by
        have : (ℓ * e : ℕ) ≠ 0 := (Nat.mul_pos hℓ he).ne'
        positivity
      exact Int.mul_ediv_cancel_left _ hne
    rwa [hq] at h2

/-- If `X` is a finite abelian group of order `ℓ⁴` killed by `ℓ²` and every element of `X` is
`a P + b γ P` with `a b : ℤ`, then `a P + b γ P = 0` implies `ℓ² ∣ a` and `ℓ² ∣ b`. -/
theorem coord_unique {X : Type*} [AddCommGroup X] [Finite X] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (hcard : Nat.card X = ℓ ^ 4) (hkill : ∀ z : X, ((ℓ : ℤ) ^ 2) • z = 0)
    (γ : X →+ X) (P : X) (hcyc : ∀ z : X, ∃ a b : ℤ, z = a • P + b • γ P)
    (a b : ℤ) (h : a • P + b • γ P = 0) : (ℓ : ℤ) ^ 2 ∣ a ∧ (ℓ : ℤ) ^ 2 ∣ b := by
  classical
  let := Fintype.ofFinite X
  set n : ℕ := ℓ ^ 2 with hn
  have hn0 : 0 < n := by positivity
  let f : Fin n × Fin n → X := fun ij => (ij.1 : ℤ) • P + (ij.2 : ℤ) • γ P
  have hred : ∀ (k : ℤ) (z : X), k • z = (k % (n : ℤ)) • z := by
    intro k z
    conv_lhs => rw [← Int.emod_add_mul_ediv k n]
    rw [add_smul, mul_comm, mul_smul]
    have : ((n : ℤ)) • z = 0 := by rw [hn]; push_cast; exact hkill z
    rw [this]; simp
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨a, b, rfl⟩ := hcyc z
    refine ⟨(⟨(a % n).toNat, ?_⟩, ⟨(b % n).toNat, ?_⟩), ?_⟩
    · have := Int.emod_lt_of_pos a (show (0 : ℤ) < n by exact_mod_cast hn0)
      have h0 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
      omega
    · have := Int.emod_lt_of_pos b (show (0 : ℤ) < n by exact_mod_cast hn0)
      have h0 := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
      omega
    · simp only [f]
      have h0a := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
      have h0b := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
      rw [Int.toNat_of_nonneg h0a, Int.toNat_of_nonneg h0b, ← hred, ← hred]
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨hsurj, ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [← Nat.card_eq_fintype_card, hcard, hn]; ring
  have hinj := hbij.1
  have h0 : f (⟨(a % n).toNat, by
        have := Int.emod_lt_of_pos a (show (0 : ℤ) < n by exact_mod_cast hn0)
        have h0 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
        omega⟩, ⟨(b % n).toNat, by
        have := Int.emod_lt_of_pos b (show (0 : ℤ) < n by exact_mod_cast hn0)
        have h0 := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
        omega⟩) = f (⟨0, hn0⟩, ⟨0, hn0⟩) := by
    simp only [f]
    have h0a := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
    have h0b := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
    rw [Int.toNat_of_nonneg h0a, Int.toNat_of_nonneg h0b, ← hred, ← hred, h]
    simp
  have := hinj h0
  simp only [Prod.mk.injEq, Fin.mk.injEq] at this
  obtain ⟨ha, hb⟩ := this
  have ha' : a % (n : ℤ) = 0 := by
    have h0a := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
    omega
  have hb' : b % (n : ℤ) = 0 := by
    have h0b := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn0.ne')
    omega
  refine ⟨?_, ?_⟩
  · have := Int.dvd_of_emod_eq_zero ha'; rw [hn] at this; exact_mod_cast this
  · have := Int.dvd_of_emod_eq_zero hb'; rw [hn] at this; exact_mod_cast this

/-- If `γ² = ℓ c γ - ℓ² d`, then
`a (u Q + v γ Q) + b γ (u Q + v γ Q) = (a u - ℓ² d b v) Q + (a v + b u + ℓ c b v) γ Q`. -/
theorem apply_comb {X : Type*} [AddCommGroup X] (ℓ : ℕ) (c d : ℤ) (γ : X →+ X)
    (hγ : ∀ z, γ (γ z) = ((ℓ : ℤ) * c) • γ z - ((ℓ : ℤ) ^ 2 * d) • z) (Q : X) (a b u v : ℤ) :
    a • (u • Q + v • γ Q) + b • γ (u • Q + v • γ Q) =
      (a * u - (ℓ : ℤ) ^ 2 * d * b * v) • Q + (a * v + b * u + (ℓ : ℤ) * c * b * v) • γ Q := by
  rw [map_add, map_zsmul, map_zsmul, hγ]
  module

/-- In an abelian group killed by `ℓ²`, `a R + b w = 0` whenever `ℓ² ∣ a` and `ℓ² ∣ b`. -/
theorem smul_comb_zero {T : Type*} [AddCommGroup T] (ℓ : ℕ)
    (hk : ∀ z : T, ((ℓ : ℤ) ^ 2) • z = 0) (R w : T) (a b : ℤ) (ha : (ℓ : ℤ) ^ 2 ∣ a)
    (hb : (ℓ : ℤ) ^ 2 ∣ b) : a • R + b • w = 0 := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [mul_comm, mul_smul, mul_smul ((ℓ : ℤ) ^ 2) b' w, hk, hk]; simp

/-- If `ℓ` is prime and `ℓ ∤ u`, then `ℓ²` and `u` are coprime. -/
theorem isCoprime_sq_of_not_dvd (ℓ : ℕ) (hℓ : ℓ.Prime) (u : ℤ) (h : ¬ (ℓ : ℤ) ∣ u) :
    IsCoprime ((ℓ : ℤ) ^ 2) u := by
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.1 hℓ
  exact ((hp.irreducible.coprime_iff_not_dvd).2 h).pow_left

/-- If `ℓ` is prime, `ℓ ∤ u`, `ℓ² ∣ a u - ℓ² d b v` and `ℓ² ∣ a v + b u + ℓ c b v`, then `ℓ² ∣ a`
and `ℓ² ∣ b`. -/
theorem dvd_of_coord {ℓ : ℕ} (hℓ : ℓ.Prime) (u v a b c d : ℤ) (hnd : ¬ (ℓ : ℤ) ∣ u)
    (h1 : (ℓ : ℤ) ^ 2 ∣ a * u - (ℓ : ℤ) ^ 2 * d * b * v)
    (h2 : (ℓ : ℤ) ^ 2 ∣ a * v + b * u + (ℓ : ℤ) * c * b * v) :
    (ℓ : ℤ) ^ 2 ∣ a ∧ (ℓ : ℤ) ^ 2 ∣ b := by
  have hcop1 := isCoprime_sq_of_not_dvd ℓ hℓ u hnd
  have ha : (ℓ : ℤ) ^ 2 ∣ a := by
    have e : a * u = (a * u - (ℓ : ℤ) ^ 2 * d * b * v) + (ℓ : ℤ) ^ 2 * (d * b * v) := by ring
    have : (ℓ : ℤ) ^ 2 ∣ a * u := by rw [e]; exact dvd_add h1 (dvd_mul_right _ _)
    exact hcop1.dvd_of_dvd_mul_right this
  refine ⟨ha, ?_⟩
  have hnd' : ¬ (ℓ : ℤ) ∣ u + (ℓ : ℤ) * c * v := by
    intro h
    apply hnd
    have e : u = (u + (ℓ : ℤ) * c * v) - (ℓ : ℤ) * (c * v) := by ring
    rw [e]; exact dvd_sub h (dvd_mul_right _ _)
  have hcop2 := isCoprime_sq_of_not_dvd ℓ hℓ _ hnd'
  have : (ℓ : ℤ) ^ 2 ∣ b * (u + (ℓ : ℤ) * c * v) := by
    obtain ⟨a', rfl⟩ := ha
    have e : b * (u + (ℓ : ℤ) * c * v) =
        ((ℓ : ℤ) ^ 2 * a' * v + b * u + (ℓ : ℤ) * c * b * v) - (ℓ : ℤ) ^ 2 * (a' * v) := by ring
    rw [e]; exact dvd_sub h2 (dvd_mul_right _ _)
  exact hcop2.dvd_of_dvd_mul_right this

/-- Let `ℓ` be prime and `X`, `Y` finite abelian groups of order `ℓ⁴`, killed by `ℓ²`, with
endomorphisms `γx`, `γy` satisfying `γ² = ℓ c γ - ℓ² d`, each group generated by one element over
`ℤ[γ]`. There are no `γ`-equivariant homomorphisms `Φ : X → Y`, `Ψ : Y → X` with `Ψ ∘ Φ = ℓ` and
both kernels nonzero. -/
theorem up_contradiction {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite X] [Finite Y]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (c d : ℤ)
    (hcX : Nat.card X = ℓ ^ 4) (hcY : Nat.card Y = ℓ ^ 4)
    (hkX : ∀ z : X, ((ℓ : ℤ) ^ 2) • z = 0) (hkY : ∀ z : Y, ((ℓ : ℤ) ^ 2) • z = 0)
    (γx : X →+ X) (γy : Y →+ Y)
    (hγx : ∀ z, γx (γx z) = ((ℓ : ℤ) * c) • γx z - ((ℓ : ℤ) ^ 2 * d) • z)
    (hγy : ∀ z, γy (γy z) = ((ℓ : ℤ) * c) • γy z - ((ℓ : ℤ) ^ 2 * d) • z)
    (P : X) (Q : Y) (hP : ∀ z : X, ∃ a b : ℤ, z = a • P + b • γx P)
    (hQ : ∀ z : Y, ∃ a b : ℤ, z = a • Q + b • γy Q)
    (Φ : X →+ Y) (Ψ : Y →+ X) (hΦ : ∀ z, Φ (γx z) = γy (Φ z)) (hΨ : ∀ z, Ψ (γy z) = γx (Ψ z))
    (hΨΦ : ∀ z, Ψ (Φ z) = (ℓ : ℤ) • z)
    (hg : ∃ g, g ≠ 0 ∧ Φ g = 0) (hh : ∃ h, h ≠ 0 ∧ Ψ h = 0) : False := by
  have hℓ0 : 0 < ℓ := hℓ.pos
  obtain ⟨u0, v0, hu⟩ := hQ (Φ P)
  obtain ⟨u1, v1, hv⟩ := hP (Ψ Q)
  have hΦcomb : ∀ a b : ℤ, Φ (a • P + b • γx P) =
      (a * u0 - (ℓ : ℤ) ^ 2 * d * b * v0) • Q +
        (a * v0 + b * u0 + (ℓ : ℤ) * c * b * v0) • γy Q := by
    intro a b
    rw [map_add, map_zsmul, map_zsmul, hΦ, hu]
    exact apply_comb ℓ c d γy hγy Q a b u0 v0
  have hΨcomb : ∀ a b : ℤ, Ψ (a • Q + b • γy Q) =
      (a * u1 - (ℓ : ℤ) ^ 2 * d * b * v1) • P +
        (a * v1 + b * u1 + (ℓ : ℤ) * c * b * v1) • γx P := by
    intro a b
    rw [map_add, map_zsmul, map_zsmul, hΨ, hv]
    exact apply_comb ℓ c d γx hγx P a b u1 v1
  have hu0 : (ℓ : ℤ) ∣ u0 := by
    by_contra hnd
    obtain ⟨g, hg0, hΦg⟩ := hg
    obtain ⟨a, b, rfl⟩ := hP g
    rw [hΦcomb] at hΦg
    obtain ⟨h1, h2⟩ := coord_unique ℓ hℓ0 hcY hkY γy Q hQ _ _ hΦg
    obtain ⟨ha, hb⟩ := dvd_of_coord hℓ u0 v0 a b c d hnd h1 h2
    exact hg0 (smul_comb_zero ℓ hkX P _ a b ha hb)
  have hu1 : (ℓ : ℤ) ∣ u1 := by
    by_contra hnd
    obtain ⟨h, hh0, hΨh⟩ := hh
    obtain ⟨a, b, rfl⟩ := hQ h
    rw [hΨcomb] at hΨh
    obtain ⟨h1, h2⟩ := coord_unique ℓ hℓ0 hcX hkX γx P hP _ _ hΨh
    obtain ⟨ha, hb⟩ := dvd_of_coord hℓ u1 v1 a b c d hnd h1 h2
    exact hh0 (smul_comb_zero ℓ hkY Q _ a b ha hb)
  have hmain : Ψ (Φ P) = (ℓ : ℤ) • P := hΨΦ P
  rw [hu, hΨcomb] at hmain
  have hzero : (u0 * u1 - (ℓ : ℤ) ^ 2 * d * v0 * v1 - ℓ) • P +
      (u0 * v1 + v0 * u1 + (ℓ : ℤ) * c * v0 * v1) • γx P = 0 := by
    rw [sub_smul]
    have : (u0 * u1 - (ℓ : ℤ) ^ 2 * d * v0 * v1) • P +
        (u0 * v1 + v0 * u1 + (ℓ : ℤ) * c * v0 * v1) • γx P = (ℓ : ℤ) • P := hmain
    rw [← this]; abel
  obtain ⟨h1, -⟩ := coord_unique ℓ hℓ0 hcX hkX γx P hP _ _ hzero
  obtain ⟨k0, hk0⟩ := hu0
  obtain ⟨k1, hk1⟩ := hu1
  have hdv : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) := by
    have h2 : (ℓ : ℤ) ^ 2 ∣ u0 * u1 := ⟨k0 * k1, by rw [hk0, hk1]; ring⟩
    have h3 : (ℓ : ℤ) ^ 2 ∣ (ℓ : ℤ) ^ 2 * d * v0 * v1 := ⟨d * v0 * v1, by ring⟩
    have h4 := dvd_sub (dvd_sub h2 h3) h1
    have e : (u0 * u1 - (ℓ : ℤ) ^ 2 * d * v0 * v1) - (u0 * u1 - (ℓ : ℤ) ^ 2 * d * v0 * v1 - ℓ)
        = (ℓ : ℤ) := by ring
    rw [e] at h4; exact h4
  have hle := Int.le_of_dvd (by exact_mod_cast hℓ0) hdv
  have : (2 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  nlinarith

end RamanujanPetersson.Up
