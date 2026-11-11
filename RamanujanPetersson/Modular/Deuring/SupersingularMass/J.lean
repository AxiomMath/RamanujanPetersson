module

public import RamanujanPetersson.Modular.Deuring.Bridge.Basic

/-!
# The `j`-invariant of a short curve

`j(y² = x³ + ax + b) = 6912 a³ / (4a³ + 27b²)`; in characteristic other than `2` and `3`,
`j = 0 ↔ a = 0`, `j = 1728 ↔ b = 0`, and two nonsingular curves have the same `j` if and only if
`a³ b'² = a'³ b²`.

## Main definitions

* `jShort`: the `j`-invariant `6912 a³ / (4a³ + 27b²)` of `y² = x³ + a x + b`.

## Main results

* `shortW_j`: the `j`-invariant of `shortW a b` is `jShort a b`.
* `jShort_eq_zero_iff`: `jShort a b = 0 ↔ a = 0`.
* `jShort_eq_1728_iff`: `jShort a b = 1728 ↔ b = 0`.
* `jShort_eq_iff`: `jShort a b = jShort a' b' ↔ a³ b'² = a'³ b²`.
* `jShort_scale`: `jShort (u⁴ a) (u⁶ b) = jShort a b` for `u ≠ 0`.
-/

@[expose] public section

namespace RamanujanPetersson.SS3

variable {K : Type*} [Field K]

/-- The `j`-invariant `6912 a³ / (4a³ + 27b²)` of `y² = x³ + a x + b`. -/
def jShort (a b : K) : K := 6912 * a ^ 3 / (4 * a ^ 3 + 27 * b ^ 2)

/-- The `j`-invariant of the elliptic curve `y² = x³ + a x + b` is `jShort a b`. -/
theorem shortW_j (a b : K) [(shortW a b).IsElliptic] :
    (shortW a b).j = jShort a b := by
  unfold jShort
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc4 : (shortW a b).c₄ = -48 * a := by
    simp only [shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  have hne : (shortW a b).Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit (W := shortW a b)).ne_zero
  have hD : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 := by
    intro h; apply hne; rw [hΔ, h, mul_zero]
  have h16 : (-16 : K) ≠ 0 := by
    intro h; apply hne; rw [hΔ, h, zero_mul]
  have h16' : (16 : K) ≠ 0 := fun h => h16 (by linear_combination -h)
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', hΔ, hc4]
  field_simp
  ring

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)

include h2 h3

private lemma numerals : (6912 : K) ≠ 0 ∧ (1728 : K) ≠ 0 ∧ (27 : K) ≠ 0 := by
  have e1 : (6912 : K) = 2 ^ 8 * 3 ^ 3 := by norm_num
  have e2 : (1728 : K) = 2 ^ 6 * 3 ^ 3 := by norm_num
  have e3 : (27 : K) = 3 ^ 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  · rw [e2]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  · rw [e3]; exact pow_ne_zero _ h3

/-- In characteristic other than `2` and `3`, if `4a³ + 27b² ≠ 0` then `jShort a b = 0 ↔ a = 0`. -/
theorem jShort_eq_zero_iff (a b : K) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    jShort a b = 0 ↔ a = 0 := by
  obtain ⟨n1, -, -⟩ := numerals h2 h3
  rw [jShort, div_eq_zero_iff]
  simp [n1, h]

/-- In characteristic other than `2` and `3`, if `4a³ + 27b² ≠ 0` then
`jShort a b = 1728 ↔ b = 0`. -/
theorem jShort_eq_1728_iff (a b : K) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    jShort a b = 1728 ↔ b = 0 := by
  obtain ⟨-, n2, n3⟩ := numerals h2 h3
  rw [jShort, div_eq_iff h]
  constructor
  · intro e
    have : 1728 * 27 * b ^ 2 = 0 := by linear_combination -e
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero n2 n3)
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  · rintro rfl; ring

/-- In characteristic other than `2` and `3`, if `4a³ + 27b² ≠ 0` and `4a'³ + 27b'² ≠ 0` then
`jShort a b = jShort a' b' ↔ a³ b'² = a'³ b²`. -/
theorem jShort_eq_iff (a b a' b' : K) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (h' : 4 * a' ^ 3 + 27 * b' ^ 2 ≠ 0) :
    jShort a b = jShort a' b' ↔ a ^ 3 * b' ^ 2 = a' ^ 3 * b ^ 2 := by
  obtain ⟨n1, -, n3⟩ := numerals h2 h3
  rw [jShort, jShort, div_eq_div_iff h h']
  constructor
  · intro e
    have : 6912 * 27 * (a ^ 3 * b' ^ 2 - a' ^ 3 * b ^ 2) = 0 := by linear_combination e
    have := (mul_eq_zero.1 this).resolve_left (mul_ne_zero n1 n3)
    linear_combination this
  · intro e
    linear_combination 6912 * 27 * e

omit h2 h3 in
/-- `jShort (u⁴ a) (u⁶ b) = jShort a b` for `u ≠ 0`. -/
theorem jShort_scale (a b u : K) (hu : u ≠ 0) : jShort (u ^ 4 * a) (u ^ 6 * b) = jShort a b := by
  unfold jShort
  have e : 6912 * (u ^ 4 * a) ^ 3 = u ^ 12 * (6912 * a ^ 3) := by ring
  have e' : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by
    ring
  rw [e, e', mul_div_mul_left _ _ (pow_ne_zero 12 hu)]

omit h2 h3 in
/-- A ring homomorphism of fields `f` maps `jShort a b` to `jShort (f a) (f b)`. -/
theorem jShort_map {L : Type*} [Field L] (f : K →+* L) (a b : K) :
    f (jShort a b) = jShort (f a) (f b) := by
  simp [jShort, map_div₀, map_add, map_mul, map_pow, map_ofNat]

omit h2 h3 in
/-- If `4 ≠ 0` and `a ≠ 0`, then `jShort a 0 = 1728`. -/
theorem jShort_b_zero (h4 : (4 : K) ≠ 0) (a : K) (ha : a ≠ 0) : jShort a 0 = 1728 := by
  unfold jShort
  rw [div_eq_iff (by simpa using mul_ne_zero h4 (pow_ne_zero 3 ha))]
  ring

end RamanujanPetersson.SS3
