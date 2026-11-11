module

public import RamanujanPetersson.Modular.Deuring.Bridge.QuadBasis

/-!
# `R ⊇ ℤ[φ]` of index `1` or `2`, `φ² = -p`

Let `R` be a commutative domain of characteristic `0`, free of rank `2` over `ℤ`, with `π² = -pⁿ`
(`n` odd) and `φ² = -p`. Then `R = ℤ[φ]`, or `p ≡ 3 mod 4`, `2ω = ±φ + 1` and `R = ℤ[ω]`,
`ω² = ω - (p+1)/4`; the index `c = [R : ℤ[π]]` satisfies `c² · 4p = 4 pⁿ`, resp. `c² · p = 4 pⁿ`.

## Main results

* `disc_of_sq_eq`: `(a + fω)² = -P` gives `2a = -fs` and `f² (4m - s²) = 4P`.
* `endBasis_dichotomy`: `R = ℤ[φ]`, or `p ≡ 3 mod 4` and `R = ℤ[(1 ± φ)/2]`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Module.Finite ℤ R]

omit [IsDomain R] [CharZero R] [Module.Finite ℤ R] in
/-- If `(x, y) ↦ x + yω` is a bijection `ℤ × ℤ → R`, `ω² = sω - m`, `f ≠ 0` and `(a + fω)² = -P`,
then `2a = -fs` and `f² (4m - s²) = 4P`. -/
lemma disc_of_sq_eq {ω : R} (hb : Function.Bijective (coordMap ω)) {s m : ℤ}
    (hω : ω ^ 2 = s * ω - m) {a f : ℤ} {P : ℤ} (hf : f ≠ 0)
    (hφ : ((a : R) + f * ω) ^ 2 = -(P : R)) :
    2 * a = -(f * s) ∧ f ^ 2 * (4 * m - s ^ 2) = 4 * P := by
  have hcoord : coordMap ω (a ^ 2 - f ^ 2 * m, 2 * a * f + f ^ 2 * s) = coordMap ω (-P, 0) := by
    simp only [coordMap]
    push_cast
    linear_combination hφ - (f : R) ^ 2 * hω
  have hpair := hb.1 hcoord
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨e1, e2⟩ := hpair
  have h2 : 2 * a = -(f * s) := by
    have : f * (2 * a + f * s) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hf
    · linarith
  refine ⟨h2, ?_⟩
  have : 4 * a ^ 2 = f ^ 2 * s ^ 2 := by
    calc 4 * a ^ 2 = (2 * a) ^ 2 := by ring
      _ = f ^ 2 * s ^ 2 := by rw [h2]; ring
  linear_combination (-4) * e1 + this

/-- Let `R` be a commutative domain of characteristic `0` and rank `2` over `ℤ`, `p ≥ 5` prime, `n`
odd, and `π² = -pⁿ`, `φ² = -p` in `R`. With `c = [R : ℤ[π]]`, either `R = ℤ ⊕ ℤφ` and
`c² · 4p = 4pⁿ`, or `p ≡ 3 mod 4` and `R = ℤ ⊕ ℤω` with `ω² = ω - (p + 1)/4`, `2ω = ±φ + 1` and
`c² · p = 4pⁿ`. -/
theorem endBasis_dichotomy (hrank : Module.finrank ℤ R = 2) (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
    (n : ℕ) (_hn : Odd n) (π φ : R) (hπ : π ^ 2 = -((p ^ n : ℕ) : R)) (hφ : φ ^ 2 = -(p : R)) :
    ∃ c : ℕ,
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index = c ∧
      ((( ∀ z : R, ∃! uv : ℤ × ℤ, z = ((uv.1 : ℤ) : R) + ((uv.2 : ℤ) : R) * φ) ∧
          (c : ℤ) ^ 2 * (4 * p) = 4 * (p : ℤ) ^ n) ∨
       (p % 4 = 3 ∧
        ∃ ω : R, (∀ z : R, ∃! uv : ℤ × ℤ, z = ((uv.1 : ℤ) : R) + ((uv.2 : ℤ) : R) * ω) ∧
          ω ^ 2 = ((1 : ℤ) : R) * ω - (((p + 1) / 4 : ℤ) : R) ∧
          (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 2 * ω = (ε : R) * φ + 1) ∧
          (c : ℤ) ^ 2 * p = 4 * (p : ℤ) ^ n)) := by
  have hp0 : 0 < p ^ n := pow_pos hp.pos n
  have hq0 : (0 : ℤ) < ((p ^ n : ℕ) : ℤ) := by exact_mod_cast hp0
  obtain ⟨a, c, s, m, ω₁, hb, hω, hπ', hc, hdq, hN, hidx⟩ :=
    quad_data (R := R) hrank π 0 ((p ^ n : ℕ) : ℤ)
      (by rw [hπ]; push_cast; ring) (by nlinarith)
  obtain ⟨⟨a', f⟩, hφ'⟩ := hb.2 φ
  have hφeq : φ = (a' : R) + (f : R) * ω₁ := by rw [← hφ']; rfl
  have hf : f ≠ 0 := by
    rintro rfl
    have h1 : φ = a' := by simpa using hφeq
    rw [h1] at hφ
    have : ((a' ^ 2 + p : ℤ) : R) = 0 := by push_cast; linear_combination hφ
    have h2 : a' ^ 2 + p = 0 := by exact_mod_cast this
    nlinarith [sq_nonneg a', hp.pos]
  obtain ⟨h2a, hfD⟩ := disc_of_sq_eq hb hω hf (P := p) (a := a') (by rw [← hφeq, hφ]; simp)
  have hcD : (c : ℤ) ^ 2 * (4 * m - s ^ 2) = 4 * (p : ℤ) ^ n := by
    have := hdq; push_cast at this; linarith
  have hcc : ((c.natAbs : ℕ) : ℤ) ^ 2 = c ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
  refine ⟨c.natAbs, hidx, ?_⟩
  have hg : f.natAbs = 1 ∨ f.natAbs = 2 := by
    have hdvd : f.natAbs ^ 2 ∣ 4 * p := by
      have : ((f.natAbs ^ 2 : ℕ) : ℤ) ∣ ((4 * p : ℕ) : ℤ) := by
        refine ⟨4 * m - s ^ 2, ?_⟩
        push_cast
        rw [sq_abs]; linarith
      exact_mod_cast this
    have hpg : ¬ p ∣ f.natAbs := by
      rintro ⟨k, hk⟩
      rw [hk] at hdvd
      obtain ⟨t, ht⟩ := hdvd
      have h4 : 4 = p * (k ^ 2 * t) := by
        have : p * 4 = p * (p * (k ^ 2 * t)) := by rw [mul_comm p 4, ht]; ring
        have := Nat.eq_of_mul_eq_mul_left hp.pos this
        omega
      have hpd : p ∣ 4 := ⟨_, h4⟩
      have := Nat.le_of_dvd (by norm_num) hpd
      omega
    have hcop : Nat.Coprime (f.natAbs ^ 2) p :=
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpg).symm.pow_left 2
    have h4 : f.natAbs ^ 2 ∣ 4 := hcop.dvd_of_dvd_mul_right hdvd
    have hle := Nat.le_of_dvd (by norm_num) h4
    have hpos : 0 < f.natAbs := Int.natAbs_pos.2 hf
    have : f.natAbs ≤ 2 := by nlinarith
    interval_cases hh : f.natAbs
    · left; rfl
    · right; rfl
  rcases hg with hg | hg
  · have hf1 : f = 1 ∨ f = -1 := by omega
    have hf2 : f ^ 2 = 1 := by rcases hf1 with rfl | rfl <;> norm_num
    have hD : 4 * m - s ^ 2 = 4 * p := by nlinarith
    left
    refine ⟨?_, ?_⟩
    · intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 z
      have hf2R : (f : R) ^ 2 = 1 := by exact_mod_cast hf2
      refine ⟨(x - y * f * a', y * f), ?_, ?_⟩
      · rw [hφeq]; simp only [coordMap]; push_cast
        linear_combination (-(y : R) * ω₁) * hf2R
      · rintro ⟨u', v'⟩ h
        have h' : coordMap ω₁ (x, y) = coordMap ω₁ (u' + v' * a', v' * f) := by
          simp only [coordMap] at h ⊢
          rw [h, hφeq]; push_cast; ring
        have h'' := hb.1 h'
        simp only [Prod.mk.injEq] at h'' ⊢
        obtain ⟨e1, e2⟩ := h''
        have hv : v' = y * f := by
          calc v' = v' * f ^ 2 := by rw [hf2, mul_one]
            _ = y * f := by rw [e2]; ring
        refine ⟨?_, hv⟩
        rw [hv] at e1; nlinarith
    · rw [hcc]; nlinarith
  · have hf1 : f = 2 ∨ f = -2 := by omega
    have hf2 : f ^ 2 = 4 := by rcases hf1 with rfl | rfl <;> norm_num
    have hD : 4 * m - s ^ 2 = p := by nlinarith
    have hpodd : (p : ℤ) % 2 = 1 := by
      have := hp.eq_one_or_self_of_dvd 2
      have hodd : ¬ 2 ∣ p := fun h => by
        have := this h; omega
      omega
    obtain ⟨u, hu⟩ : Odd s := by
      rcases Int.even_or_odd s with ⟨w, hw⟩ | h
      · exfalso
        have : (p : ℤ) = 4 * (m - w ^ 2) := by rw [← hD, hw]; ring
        omega
      · exact h
    have hpN : (p : ℤ) = 4 * (m - u ^ 2 - u) - 1 := by rw [← hD, hu]; ring
    have hp4 : p % 4 = 3 := by omega
    have hdiv : ((p : ℤ) + 1) / 4 = m - u ^ 2 - u := by omega
    right
    refine ⟨hp4, ω₁ - u, ?_, ?_, ?_, ?_⟩
    · intro z
      obtain ⟨⟨x, y⟩, rfl⟩ := hb.2 z
      refine ⟨(x + y * u, y), ?_, ?_⟩
      · simp only [coordMap]; push_cast; ring
      · rintro ⟨u', v'⟩ h
        have h' : coordMap ω₁ (x, y) = coordMap ω₁ (u' - v' * u, v') := by
          simp only [coordMap] at h ⊢
          rw [h]; push_cast; ring
        have h'' := hb.1 h'
        simp only [Prod.mk.injEq] at h'' ⊢
        obtain ⟨e1, e2⟩ := h''
        refine ⟨?_, e2.symm⟩
        rw [e1, e2]; ring
    · rw [hdiv]
      subst hu
      push_cast
      push_cast at hω
      linear_combination hω
    · rcases hf1 with rfl | rfl
      · refine ⟨1, Or.inl rfl, ?_⟩
        rw [hφeq]
        have : a' = -s := by omega
        subst this
        subst hu
        push_cast
        ring
      · refine ⟨-1, Or.inr rfl, ?_⟩
        rw [hφeq]
        have : a' = s := by omega
        subst this
        subst hu
        push_cast
        ring
    · rw [hcc]; nlinarith

end RamanujanPetersson
