module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# An isogeny of degree prime to the characteristic is separable

Over a field of characteristic `p`, an isogeny of elliptic curves whose degree is prime to `p` has
inseparable degree `1`.

## Main results

* `charP_of_expChar`: a field of characteristic exponent a prime `p` has characteristic `p`.
* `inseparableDegree_eq_one_of_coprime`: an isogeny of degree prime to `p` has inseparable degree
  `1`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny

/-- A field `F` whose characteristic exponent is a prime `p` has characteristic `p`. -/
theorem charP_of_expChar {F : Type*} [Field F] {p : ℕ} [Fact p.Prime] [ExpChar F p] :
    CharP F p := by
  rcases ‹ExpChar F p› with _ | ⟨_, _⟩
  · exact absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one
  · assumption

/-- An isogeny `φ : W₁ → W₂` over a field of characteristic `p` whose degree is prime to `p` has
inseparable degree `1`. -/
theorem inseparableDegree_eq_one_of_coprime {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {W₁ W₂ : WeierstrassCurve.Affine K} (φ : Isogeny W₁ W₂)
    (h : Nat.Coprime φ.degree p) : φ.inseparableDegree = 1 := by
  have : CharP W₁.FunctionField p := charP_of_injective_algebraMap
    (algebraMap K W₁.FunctionField).injective p
  set S := φ.fieldPullback.fieldRange
  have : CharP S p := (RingHom.charP_iff (algebraMap S W₁.FunctionField)
    (algebraMap S W₁.FunctionField).injective p).2 inferInstance
  have : ExpChar S p := ExpChar.prime Fact.out
  have hd : φ.separableDegree * φ.inseparableDegree = φ.degree :=
    φ.separableDegree_mul_inseparableDegree
  have hdvd : φ.inseparableDegree ∣ φ.degree := Dvd.intro_left _ hd
  obtain ⟨n, hn⟩ := IsPurelyInseparable.finrank_eq_pow (separableClosure S W₁.FunctionField)
    W₁.FunctionField p
  have : φ.inseparableDegree = p ^ n := by
    rw [inseparableDegree_def]
    exact hn
  rw [this] at hdvd ⊢
  have hc : Nat.Coprime (p ^ n) φ.degree := (Nat.Coprime.pow_left n h.symm)
  have := Nat.Coprime.eq_one_of_dvd hc hdvd
  rw [this]

end RamanujanPetersson
