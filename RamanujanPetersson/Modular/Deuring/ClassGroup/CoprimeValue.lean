module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.PFComp
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# A primitive form represents integers prime to any given `m` (Cox Lemma 2.25)

A primitive form `ax² + bxy + cy²` (`gcd(a, b, c) = 1`) takes, at some coprime pair `(x, y)`, a
value prime to a given `m > 0` (Cox, *Primes of the form x² + ny²*, Lemma 2.25).

## Main results

* `local_value`: modulo a prime `ℓ`, a primitive form has a nonzero value at some `x, y ∈ {0, 1}`.
* `exists_coprime_value`: a primitive form properly represents an integer prime to `m`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- For a primitive form `[a, b, c]` and a prime `ℓ`, some `x, y ∈ {0, 1}` have
`ℓ ∤ ax² + bxy + cy²` (one of `(1, 0), (0, 1), (1, 1)` works). -/
theorem local_value {a b c : ℤ} (hp : Int.gcd (Int.gcd a b) c = 1) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ x y : ℕ, x ≤ 1 ∧ y ≤ 1 ∧ ¬ (ℓ : ℤ) ∣ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon 1 0 (by norm_num) (by norm_num)
  have h2 := hcon 0 1 (by norm_num) (by norm_num)
  have h3 := hcon 1 1 (by norm_num) (by norm_num)
  simp only [Nat.cast_one, Nat.cast_zero] at h1 h2 h3
  have ha : (ℓ : ℤ) ∣ a := by simpa using h1
  have hc : (ℓ : ℤ) ∣ c := by simpa using h2
  have hs : (ℓ : ℤ) ∣ a + b + c := by simpa [pow_two, mul_one, one_mul] using h3
  have hb : (ℓ : ℤ) ∣ b := by
    have : b = (a + b + c) - a - c := by ring
    rw [this]; exact dvd_sub (dvd_sub hs ha) hc
  have := (prim_iff.1 hp) ℓ ha hb hc
  have h1' : (ℓ : ℤ) ∣ 1 := this
  have := Int.eq_one_of_dvd_one (by positivity) h1'
  have : ℓ = 1 := by exact_mod_cast this
  exact hℓ.ne_one this

/-- A primitive form `[a, b, c]` properly represents an integer prime to `m > 0`: there are
`x, y ∈ ℤ` with `gcd(x, y) = 1` and `ax² + bxy + cy²` prime to `m`. -/
theorem exists_coprime_value {a b c : ℤ} (hp : Int.gcd (Int.gcd a b) c = 1) (m : ℕ) (hm : 0 < m) :
    ∃ x y : ℤ, Int.gcd x y = 1 ∧ Nat.Coprime (a * x ^ 2 + b * x * y + c * y ^ 2).natAbs m := by
  classical
  by_cases hm1 : m = 1
  · exact ⟨1, 0, by simp, by simp [hm1]⟩
  choose! X Y hX hY hF using (fun ℓ (hℓ : ℓ.Prime) => local_value hp ℓ hℓ)
  set S := m.primeFactors with hS
  have hne : ∀ i ∈ S, (id i) ≠ 0 := fun i hi => (Nat.prime_of_mem_primeFactors hi).ne_zero
  have hpair : (↑S : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) := fun i hi j hj hij =>
    (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hi) (Nat.prime_of_mem_primeFactors hj)).2 hij
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset X id S hne hpair
  obtain ⟨y, hy⟩ := Nat.chineseRemainderOfFinset Y id S hne hpair
  have hval : ∀ ℓ ∈ S, ¬ (ℓ : ℤ) ∣ a * (x : ℤ) ^ 2 + b * x * y + c * (y : ℤ) ^ 2 := by
    intro ℓ hℓ hdvd
    have hprime := Nat.prime_of_mem_primeFactors hℓ
    have h1 : (x : ℤ) ≡ (X ℓ : ℤ) [ZMOD ℓ] := Int.natCast_modEq_iff.2 (hx ℓ hℓ)
    have h2 : (y : ℤ) ≡ (Y ℓ : ℤ) [ZMOD ℓ] := Int.natCast_modEq_iff.2 (hy ℓ hℓ)
    have h3 : a * (x : ℤ) ^ 2 + b * x * y + c * (y : ℤ) ^ 2 ≡
        a * (X ℓ : ℤ) ^ 2 + b * (X ℓ) * (Y ℓ) + c * (Y ℓ : ℤ) ^ 2 [ZMOD ℓ] :=
      Int.ModEq.add (Int.ModEq.add ((h1.pow 2).mul_left a) ((h1.mul_left b).mul h2))
        ((h2.pow 2).mul_left c)
    exact hF ℓ hprime ((Int.modEq_zero_iff_dvd).1
      (h3.symm.trans ((Int.modEq_zero_iff_dvd).2 hdvd)))
  have hcop : Nat.Coprime (a * (x : ℤ) ^ 2 + b * x * y + c * (y : ℤ) ^ 2).natAbs m := by
    refine (Nat.coprime_of_dvd (fun k hk hkm hkf => ?_)).symm
    exact hval k (Nat.mem_primeFactors.2 ⟨hk, hkm, hm.ne'⟩) (Int.natCast_dvd.2 hkf)
  have hxy : 0 < Int.gcd (x : ℤ) y := by
    rcases Nat.eq_zero_or_pos (Int.gcd (x : ℤ) y) with h | h
    · exfalso
      have hx0 : (x : ℤ) = 0 ∧ (y : ℤ) = 0 := Int.gcd_eq_zero_iff.1 h
      rw [hx0.1, hx0.2] at hcop
      exact hm1 (by simpa using hcop)
    · exact h
  obtain ⟨g, x', y', hg, hgcd, hxe, hye⟩ := Int.exists_gcd_one' hxy
  refine ⟨x', y', hgcd, ?_⟩
  have hdvd : (a * x' ^ 2 + b * x' * y' + c * y' ^ 2).natAbs ∣
      (a * (x : ℤ) ^ 2 + b * x * y + c * (y : ℤ) ^ 2).natAbs := by
    rw [hxe, hye]
    refine Int.natAbs_dvd_natAbs.2 ⟨(g : ℤ) ^ 2, by ring⟩
  exact Nat.Coprime.coprime_dvd_left hdvd hcop

end RamanujanPetersson
