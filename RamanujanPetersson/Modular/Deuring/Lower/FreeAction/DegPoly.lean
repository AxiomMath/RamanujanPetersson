module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# Translating an endomorphism by an integer to make its degree prime to `p`

For an endomorphism `f` of an elliptic curve and `m ∈ ℤ`, the degree of `f + m` is the monic
quadratic polynomial `deg f + m ⟨f, 1⟩ + m²` in `m`, where `⟨f, 1⟩ = deg (f + 1) - deg f - 1`.

## Main results

* `exists_degree_translate`: for a prime `p ≥ 5` and `c ∈ ℤ` with `p ∤ c`, one of `f`, `f + c`,
  `f + 2c` has degree prime to `p`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F]

/-- For a prime `p ≥ 5` and `c ∈ ℤ` with `p ∤ c`, one of `f`, `f + c`, `f + 2c` has degree prime to
`p`: some `k ≤ 2` has `p ∤ deg (f + k c)`. -/
theorem exists_degree_translate {W : WeierstrassCurve.Affine F} [W.IsElliptic] {p : ℕ}
    [Fact p.Prime] (hp5 : 5 ≤ p) (f : Hom W W) (c : ℤ) (hc : ¬ (p : ℤ) ∣ c) :
    ∃ k : ℕ, k ≤ 2 ∧
      ¬ (p : ℤ) ∣ ((f + ((k : ℤ) * c) • (1 : Hom W W)).degree : ℤ) := by
  have key : ∀ m : ℤ, ((f + m • (1 : Hom W W)).degree : ℤ) =
      (f.degree : ℤ) + m * QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 + m * m := by
    intro m
    have h1 := QuadraticMap.map_add (Hom.degreeForm W W) f (m • (1 : Hom W W))
    have h2 := QuadraticMap.map_smul (Hom.degreeForm W W) m (1 : Hom W W)
    have h3 : QuadraticMap.polar (Hom.degreeForm W W) f (m • (1 : Hom W W)) =
        m * QuadraticMap.polar (Hom.degreeForm W W) f 1 := by
      rw [QuadraticMap.polar_smul_right]; rfl
    simp only [Hom.degreeForm_apply] at h1 h2 h3
    have h1deg : ((1 : Hom W W).degree : ℤ) = 1 := by rw [Hom.one_def, Hom.degree_id]; rfl
    have hfun : ⇑(Hom.degreeForm W W) = fun h : Hom W W ↦ (h.degree : ℤ) :=
      funext fun h => Hom.degreeForm_apply h
    rw [hfun] at h1 h3
    rw [h1, h3, h2, h1deg]
    simp only [smul_eq_mul]
    ring
  by_contra hcon
  push Not at hcon
  have a0 := hcon 0 (by norm_num)
  have a1 := hcon 1 (by norm_num)
  have a2 := hcon 2 (by norm_num)
  simp only [key] at a0 a1 a2
  generalize (f.degree : ℤ) = d at a0 a1 a2
  generalize QuadraticMap.polar (fun h : Hom W W ↦ (h.degree : ℤ)) f 1 = t at a0 a1 a2
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have e : (p : ℤ) ∣ 2 * (c * c) := by
    have : 2 * (c * c) = (d + ((2:ℕ):ℤ) * c * t + (((2:ℕ):ℤ) * c) * (((2:ℕ):ℤ) * c)) -
        2 * (d + ((1:ℕ):ℤ) * c * t + (((1:ℕ):ℤ) * c) * (((1:ℕ):ℤ) * c)) +
        (d + ((0:ℕ):ℤ) * c * t + (((0:ℕ):ℤ) * c) * (((0:ℕ):ℤ) * c)) := by
      push_cast; ring
    rw [this]
    exact dvd_add (dvd_sub a2 (dvd_mul_of_dvd_right a1 2)) a0
  rcases hp.dvd_or_dvd e with h2 | h2
  · have := Int.le_of_dvd (by norm_num) h2
    omega
  · rcases hp.dvd_or_dvd h2 with h | h <;> exact hc h

end RamanujanPetersson
