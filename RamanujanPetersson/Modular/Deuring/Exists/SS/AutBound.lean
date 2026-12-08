module

public import RamanujanPetersson.Modular.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Units of an endomorphism ring containing a trace-zero `π` with `π² = -pⁿ` (`n` odd) are `±1`

Let `z` be a degree-one endomorphism, `τ` its trace, `x = 2z - τ` (so `x̂ = -x`, `x² = τ² - 4`),
and `θ = π x`. Then `θ̂ = x π = θ`, so `2θ` is an integer `t`, and `t² = 4 θ² = 4 pⁿ (4 - τ²)`.

## Main results

* `no_sq_pow_eq`: `b² pⁿ = k c²` has no solution with `b ≠ 0`, `k ∈ {1, 3}`, `n` odd.
* `eq_one_or_neg_one_of_degree_eq_one`: every degree-one endomorphism is `±1`.
-/

@[expose] public section

namespace RamanujanPetersson

open TauCeti.Isogeny

/-- `b² pⁿ = k c²` with `b ≠ 0`, `k ∈ {1, 3}`, `p ≥ 5` prime is impossible for `n` odd. -/
theorem no_sq_pow_eq (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : Odd n)
    (b c : ℤ) (k : ℕ) (hk : k = 1 ∨ k = 3) (hb : b ≠ 0)
    (h : b ^ 2 * (p : ℤ) ^ n = k * c ^ 2) : False := by
  have hc : c ≠ 0 := by
    rintro rfl
    have h0 : b ^ 2 * (p : ℤ) ^ n = 0 := by simpa using h
    exact (mul_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))) h0
  have h' : b.natAbs ^ 2 * p ^ n = k * c.natAbs ^ 2 := by
    have := congrArg Int.natAbs h
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  have hb' : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
  have hc' : c.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hc
  have hk0 : k ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  have hkp : multiplicity p k = 0 := by
    apply multiplicity_eq_zero_of_not_dvd
    rcases hk with rfl | rfl
    · simpa using hp.out.one_lt.ne'
    · intro hd; have := Nat.le_of_dvd (by norm_num) hd; omega
  have := congrArg (multiplicity p) h'
  rw [Nat.multiplicity_mul (pow_ne_zero _ hb') (pow_ne_zero _ hp.out.ne_zero),
    Nat.multiplicity_mul hk0 (pow_ne_zero _ hc'), Nat.multiplicity_pow b.natAbs 2,
    Nat.multiplicity_pow c.natAbs 2, Nat.multiplicity_prime_pow, hkp] at this
  obtain ⟨j, hj⟩ := hn
  omega

variable {F : Type*} [Field F] [Finite F] {A : WeierstrassCurve.Affine F} [A.IsElliptic]

omit [Finite F] in
/-- A degree-one endomorphism is `±1` when a central trace-zero `π` has `π² = -pⁿ`, `n` odd: if
`π ∈ End(A)` commutes with every endomorphism, `π̂ = -π` and `π² = -pⁿ` (`p ≥ 5` prime), then every
`z` with `deg z = 1` is `1` or `-1`. -/
theorem eq_one_or_neg_one_of_degree_eq_one (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : Odd n) (π : Hom A A) (hcomm : ∀ w : Hom A A, π * w = w * π) (hπ : π.dual = -π)
    (hππ : π * π = -(((p : ℤ) ^ n : ℤ) : Hom A A)) (z : Hom A A) (hz : z.degree = 1) :
    z = 1 ∨ z = -1 := by
  have key : ∀ a b : ℤ, a • (1 : Hom A A) = b • (1 : Hom A A) → a = b := fun a b h => by
    simpa [Int.smul_one_eq_cast] using h
  set τ : ℤ := QuadraticMap.polar (fun h : Hom A A ↦ (h.degree : ℤ)) z 1 with hτ
  have hz2 : z * z = τ • z - (1 : ℤ) • (1 : Hom A A) := by
    have := Hom.mul_self_eq_polar_smul_sub_degree z
    rw [hz, Nat.cast_one] at this
    exact this
  set x : Hom A A := 2 • z - τ • 1 with hx
  have hxd : x.dual = -x := Hom.dual_two_nsmul_sub_polar_smul_one z
  have hxx : x * x = -((x.degree : ℤ) • (1 : Hom A A)) :=
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg hxd
  have hxx' : x * x = (τ ^ 2 - 4) • (1 : Hom A A) := by
    simp only [hx, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, hz2]
    module
  have hdeg : (x.degree : ℤ) = 4 - τ ^ 2 := by
    have := key (-(x.degree : ℤ)) (τ ^ 2 - 4) (by rw [neg_smul, ← hxx, hxx'])
    omega
  have hx' : x = (2 : Hom A A) * z - (τ : Hom A A) := by
    simp [hx, two_mul, two_smul]
  have hxπ : x * π = π * x := (hcomm x).symm
  have hθd : (π * x).dual = π * x := by
    have h1 : (π * x).dual = x.dual * π.dual := Hom.dual_comp π x
    rw [h1, hxd, hπ, neg_mul_neg, hxπ]
  set tθ : ℤ := QuadraticMap.polar (fun h : Hom A A ↦ (h.degree : ℤ)) (π * x) 1 with htθ
  have h2θ : (2 : Hom A A) * (π * x) = (tθ : Hom A A) := by
    have h := Hom.dual_eq_polar_smul_one_sub (π * x)
    rw [hθd, Int.smul_one_eq_cast] at h
    rw [two_mul]
    rw [eq_sub_iff_add_eq] at h
    exact h
  have hθθ : (π * x) * (π * x) = π * π * (x * x) := by
    calc (π * x) * (π * x) = π * (x * π) * x := by simp only [mul_assoc]
      _ = π * (π * x) * x := by rw [hxπ]
      _ = π * π * (x * x) := by simp only [mul_assoc]
  have hmain : (tθ : Hom A A) * tθ = ((4 * ((p : ℤ) ^ n) * (x.degree : ℤ) : ℤ) : Hom A A) := by
    rw [← h2θ]
    calc (2 : Hom A A) * (π * x) * (2 * (π * x)) = 4 * ((π * x) * (π * x)) := by
          noncomm_ring
      _ = _ := by
          rw [hθθ, hππ, hxx, Int.smul_one_eq_cast]
          push_cast; noncomm_ring
  have ht : tθ * tθ = 4 * ((p : ℤ) ^ n) * (x.degree : ℤ) := by
    have := hmain
    rw [← Int.cast_mul] at this
    exact_mod_cast this
  have hd0 : (0 : ℤ) ≤ x.degree := by positivity
  rcases (Nat.eq_zero_or_pos x.degree) with h0 | hpos
  · have hx0 : x = 0 := (Hom.degree_eq_zero_iff x).mp h0
    have hτ2 : τ ^ 2 = 4 := by
      rw [h0] at hdeg
      simpa using hdeg.symm ▸ (by omega : (4 : ℤ) - τ ^ 2 = 0) |> fun h => by nlinarith
    have hτ : τ = 2 ∨ τ = -2 := by
      have : (τ - 2) * (τ + 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h | h
      · left; omega
      · right; omega
    rw [hx'] at hx0
    have h2ne : (2 : Hom A A) ≠ 0 := two_ne_zero
    rcases hτ with hτe | hτe
    · rw [hτe] at hx0
      left
      have : (2 : Hom A A) * (z - 1) = 0 := by
        have : (2 : Hom A A) * z - ((2 : ℤ) : Hom A A) = 0 := hx0
        push_cast at this
        rw [mul_sub, mul_one]; exact this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2ne
      · exact sub_eq_zero.mp h
    · rw [hτe] at hx0
      right
      have : (2 : Hom A A) * (z + 1) = 0 := by
        have : (2 : Hom A A) * z - ((-2 : ℤ) : Hom A A) = 0 := hx0
        push_cast at this
        rw [mul_add, mul_one]; rw [sub_neg_eq_add] at this; exact this
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2ne
      · exact eq_neg_of_add_eq_zero_left h
  · exfalso
    have hτ4 : τ ^ 2 < 4 := by omega
    have hτ1 : -1 ≤ τ ∧ τ ≤ 1 := by constructor <;> nlinarith
    have hq' : (p : ℤ) ^ n = (p : ℤ) ^ n := rfl
    obtain ⟨hl, hu⟩ := hτ1
    have hcases : τ = -1 ∨ τ = 0 ∨ τ = 1 := by omega
    rcases hcases with h | h | h
    · have hd : (x.degree : ℤ) = 3 := by rw [hdeg, h]; norm_num
      rw [hd] at ht
      exact no_sq_pow_eq p hp5 n hn 6 tθ 3 (Or.inr rfl) (by norm_num) (by push_cast; nlinarith)
    · have hd : (x.degree : ℤ) = 4 := by rw [hdeg, h]; norm_num
      rw [hd] at ht
      exact no_sq_pow_eq p hp5 n hn 4 tθ 1 (Or.inl rfl) (by norm_num) (by push_cast; nlinarith)
    · have hd : (x.degree : ℤ) = 3 := by rw [hdeg, h]; norm_num
      rw [hd] at ht
      exact no_sq_pow_eq p hp5 n hn 6 tθ 3 (Or.inr rfl) (by norm_num) (by push_cast; nlinarith)

end RamanujanPetersson
