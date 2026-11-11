module

public import RamanujanPetersson.Modular.Basic
public import RamanujanPetersson.EllipticCurve.QuadraticTwistTrace

/-!
# The trace of Frobenius modulo `p`

`a_E ≡ A_q (mod p)` where `A_q` is the coefficient of `x^{q-1}` in `(x³ + ax + b)^{(q-1)/2}`
(Washington, *Elliptic curves*, Thm 4.14 / Silverman V.4.1(a) proof): `a_E = -∑_x χ(f(x))`,
`χ(u) = u^{(q-1)/2}` in `F`, and `∑_{x ∈ F} x^k = -1` if `0 < k`, `(q-1) ∣ k`, else `0`;
`deg f^{(q-1)/2} = 3(q-1)/2 < 2(q-1)`. So `p ∣ a_E` iff `A_q = 0` (supersingular).

## Main results

* `Ell.sum_pow_field`: `∑_{x ∈ F} x^k = -1` if `q - 1 ∣ k` and `0` otherwise (`k ≠ 0`).
* `Ell.traceFrob_cast_eq_coeff`: `a_E ≡ A_q (mod p)`.
-/

@[expose] public section

namespace RamanujanPetersson.Ell

open Polynomial

/-- Over a field with `2 ≠ 0`, the curve `y² = x³ + ax + b` is elliptic when `4a³ + 27b² ≠ 0`. -/
lemma isElliptic_shortW' {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (a b : F)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) : (shortW a b).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (shortW a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have h16 : (16 : F) ≠ 0 := by
    have : (16 : F) = 2 ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h2
  rw [hΔ]
  exact mul_ne_zero (neg_ne_zero.mpr h16) h

/-- For `k ≠ 0`, `∑_{x ∈ F} x^k` is `-1` if `#F - 1 ∣ k` and `0` otherwise. -/
lemma sum_pow_field {F : Type*} [Field F] [Fintype F] (k : ℕ) (hk : k ≠ 0) :
    ∑ x : F, x ^ k = if Fintype.card F - 1 ∣ k then -1 else 0 := by
  classical
  let φ : Fˣ ↪ F := ⟨fun x ↦ x, Units.val_injective⟩
  have : Finset.univ.map φ = Finset.univ \ {0} := by
    ext x
    simpa only [Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and,
      Finset.mem_sdiff, Finset.mem_singleton, φ] using! isUnit_iff_ne_zero
  calc ∑ x : F, x ^ k = ∑ x ∈ Finset.univ \ {(0 : F)}, x ^ k := by
        rw [← Finset.sum_sdiff ({0} : Finset F).subset_univ, Finset.sum_singleton, zero_pow hk,
          add_zero]
    _ = ∑ x : Fˣ, (x ^ k : F) := by simp [φ, ← this, Finset.univ.sum_map φ]
    _ = _ := FiniteField.sum_pow_units F k

/-- `a_E` modulo `p` is the Hasse coefficient `A_q`: for `q = #F` odd and `4a³ + 27b² ≠ 0`, the
trace of Frobenius of `y² = x³ + ax + b`, cast to `F`, is the coefficient of `x^{q-1}` in
`(x³ + ax + b)^{(q-1)/2}`. -/
theorem traceFrob_cast_eq_coeff {F : Type*} [Field F] [Fintype F]
    (hq : Odd (Fintype.card F)) (a b : F) (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    ((traceFrob (shortW a b) : ℤ) : F) =
      ((X ^ 3 + C a * X + C b) ^ ((Fintype.card F - 1) / 2)).coeff (Fintype.card F - 1) := by
  classical
  have hF : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_iff_char_two.mp h; have := Nat.odd_iff.mp hq; omega
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have := isElliptic_shortW' h2 a b h
  rw [traceFrob_eq_neg_sum hF (shortW a b) rfl rfl]
  set q := Fintype.card F with hqdef
  obtain ⟨n, hn⟩ := hq
  have hq3 : 3 ≤ q := by
    have : 1 < q := Fintype.one_lt_card
    omega
  set m := (q - 1) / 2 with hm
  have hmq : q / 2 = m := by omega
  have hmn : m = n := by omega
  set f : F[X] := X ^ 3 + C a * X + C b with hf
  push_cast
  have hchi : ∀ x : F, ((quadraticChar F (x ^ 3 + (shortW a b).a₂ * x ^ 2 +
      (shortW a b).a₄ * x + (shortW a b).a₆) : ℤ) : F) = (f ^ m).eval x := by
    intro x
    rw [quadraticChar_eq_pow_of_char_ne_two' hF, hmq]
    simp [hf, shortW]
  simp only [hchi]
  have hdeg : (f ^ m).natDegree ≤ 3 * m := by
    refine (natDegree_pow_le).trans ?_
    have : f.natDegree ≤ 3 := by
      rw [hf]; compute_degree
    nlinarith
  have hcard : (Fintype.card F : F) = 0 := FiniteField.cast_card_eq_zero F
  have key : ∑ x : F, (f ^ m).eval x = - (f ^ m).coeff (q - 1) := by
    simp_rw [eval_eq_sum_range' (n := 3 * m + 1) (Nat.lt_succ_of_le hdeg)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem (q - 1)]
    · rw [sum_pow_field (q - 1) (by omega), ite_eq_left (dvd_refl _)]
      ring
    · simp only [Finset.mem_range]; omega
    · intro k hk hne
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simp [hcard]
      · rw [sum_pow_field k hpos.ne', ite_eq_right, mul_zero]
        intro hdvd
        simp only [Finset.mem_range] at hk
        obtain ⟨c, hc⟩ := hdvd
        rcases c with _ | _ | c
        · omega
        · omega
        · have h1 : 2 * (q - 1) ≤ k := by rw [hc]; nlinarith
          omega
  rw [key, neg_neg]

end RamanujanPetersson.Ell
