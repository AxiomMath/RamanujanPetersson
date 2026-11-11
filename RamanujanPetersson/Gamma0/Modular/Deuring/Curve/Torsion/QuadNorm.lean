module

public import RamanujanPetersson.Modular.Deuring.Bridge.QuadBasis

/-!
# Normalised quadratic data of a rank-two order

Let `R` be a domain of characteristic zero, free of rank two over `ℤ`, and `π ∈ R` with
`π² = tπ - q` and `t² < 4q`. Then `R` has a `ℤ`-basis `1, ω` with `ω² = sω - m` and `s ∈ {0, -1}`,
and `π = a + cω` with `c = [R : ℤ[π]] > 0`, `t = 2a + cs` and `q = a² + csa + c²m`.

## Main results

* `quad_norm_tors`: the normalised basis and coefficients.
-/

@[expose] public section

namespace RamanujanPetersson

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Module.Finite ℤ R]

private theorem quad_rel_tors (hrank : Module.finrank ℤ R = 2) (π : R) (t q : ℤ)
    (hπ : π ^ 2 = t * π - q) (hdisc : t ^ 2 < 4 * q) :
    ∃ (a c s m : ℤ) (ω : R), (∀ z : R, ∃ x y : ℤ, z = x + y * ω) ∧ ω ^ 2 = s * ω - m ∧
      π = a + c * ω ∧ c ≠ 0 ∧ t = 2 * a + c * s ∧ q = a ^ 2 + c * s * a + c ^ 2 * m ∧
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index = c.natAbs := by
  obtain ⟨a, c, s, m, ω, hb, hω, hπ', hc, -, -, hidx⟩ := quad_data hrank π t q hπ hdisc
  have hcoord : coordMap ω (a ^ 2 - c ^ 2 * m, 2 * a * c + c ^ 2 * s) =
      coordMap ω (t * a - q, t * c) := by
    simp only [coordMap]
    push_cast
    have : π ^ 2 = t * π - q := hπ
    rw [hπ'] at this
    linear_combination this - (c : R) ^ 2 * hω
  have hpair := hb.1 hcoord
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨e1, e2⟩ := hpair
  have ht : t = 2 * a + c * s := by
    have : c * (2 * a + c * s) = c * t := by linarith
    exact (mul_left_cancel₀ hc this).symm
  have hq : q = a ^ 2 + c * s * a + c ^ 2 * m := by
    rw [ht] at e1; nlinarith
  refine ⟨a, c, s, m, ω, fun z => ?_, hω, hπ', hc, ht, hq, hidx⟩
  obtain ⟨⟨x, y⟩, h⟩ := hb.2 z
  exact ⟨x, y, h.symm⟩

/-- For a domain `R` of characteristic zero and rank two over `ℤ`, and `π ∈ R` with `π² = tπ - q`
and `t² < 4q`, there are `a, s, m : ℤ`, `c : ℕ` and `ω ∈ R` with `R = ℤ + ℤω`, `ω² = sω - m`,
`π = a + cω`, `0 < c`, `s ∈ {0, -1}`, `t = 2a + cs`, `q = a² + csa + c²m`, and `[R : ℤ[π]] = c`. -/
theorem quad_norm_tors (hrank : Module.finrank ℤ R = 2) (π : R) (t q : ℤ)
    (hπ : π ^ 2 = t * π - q) (hdisc : t ^ 2 < 4 * q) :
    ∃ (a s m : ℤ) (c : ℕ) (ω : R), (∀ z : R, ∃ x y : ℤ, z = x + y * ω) ∧ ω ^ 2 = s * ω - m ∧
      π = a + c * ω ∧ 0 < c ∧ (s = 0 ∨ s = -1) ∧ t = 2 * a + c * s ∧
      q = a ^ 2 + c * s * a + c ^ 2 * m ∧
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index = c := by
  obtain ⟨a, c, s, m, ω, hspan, hω, hπ', hc, ht, hq, hidx⟩ := quad_rel_tors hrank π t q hπ hdisc
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = c.natAbs := ⟨_, rfl⟩
  have hcn : c = n ∨ c = -n := by omega
  have hcpos : 0 < n := by rw [hn]; exact Int.natAbs_pos.2 hc
  rw [← hn] at hidx
  obtain ⟨a1, s1, m1, ω1, hspan1, hω1, hπ1, ht1, hq1⟩ :
      ∃ (a1 s1 m1 : ℤ) (ω1 : R), (∀ z : R, ∃ x y : ℤ, z = x + y * ω1) ∧
        ω1 ^ 2 = s1 * ω1 - m1 ∧ π = a1 + (n : ℤ) * ω1 ∧
        t = 2 * a1 + n * s1 ∧ q = a1 ^ 2 + n * s1 * a1 + n ^ 2 * m1 := by
    rcases hcn with rfl | rfl
    · exact ⟨a, s, m, ω, hspan, hω, hπ', ht, hq⟩
    · refine ⟨a, -s, m, -ω, fun z => ?_, ?_, ?_, ?_, ?_⟩
      · obtain ⟨x, y, hz⟩ := hspan z
        exact ⟨x, -y, by rw [hz]; push_cast; ring⟩
      · push_cast; linear_combination hω
      · rw [hπ']; push_cast; ring
      · rw [ht]; ring
      · rw [hq]; ring
  generalize n = c' at hcpos hidx hπ1 ht1 hq1
  clear hπ' ht hq hω hspan hc hcn hn
  set k : ℤ := (s1 + 1) / 2 with hk
  have hs2 : s1 - 2 * k = 0 ∨ s1 - 2 * k = -1 := by omega
  refine ⟨a1 + c' * k, s1 - 2 * k, m1 - s1 * k + k ^ 2, c', ω1 - k, fun z => ?_, ?_, ?_,
    hcpos, hs2, ?_, ?_, hidx⟩
  · obtain ⟨x, y, hz⟩ := hspan1 z
    exact ⟨x + y * k, y, by rw [hz]; push_cast; ring⟩
  · push_cast; linear_combination hω1
  · rw [hπ1]; push_cast; ring
  · rw [ht1]; ring
  · rw [hq1]; ring

end RamanujanPetersson
