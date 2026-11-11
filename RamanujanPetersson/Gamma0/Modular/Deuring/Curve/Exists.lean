module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsCM
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsCharP
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.ExistsTwo.Relation

/-!
# Existence of an ordinary curve with given trace

Deuring's theorem for ordinary traces, in every characteristic: for a prime `p`, `q = pⁿ` and an
integer `t` with `p ∤ t` and `t² < 4q`, there is an elliptic curve over `F_q` with trace of
Frobenius `t`. A curve with complex multiplication by `ℤ[π]`, `π² - tπ + q = 0`, is reduced at a
prime above `p` together with an endomorphism `γ` of degree prime to `p`; Deuring's argument in
characteristic `p` (`exists_traceFrob_eqW_of_root`) then gives a model over `F_q` whose Frobenius
endomorphism is a root of `X² - tX + q`. For odd `p` one takes `γ = π + c` with `p ∤ c² + tc + q`.
For `p = 2` every `π + c` has even degree, so one takes `γ = 1 + 2π`, of odd degree `1 + 2t + 4q`;
then `α = γ̄ - 1` is inseparable and kills `Ē[2]`, hence `α = 2π̄`.

## Main results

* `exists_traceFrob_eqW_odd`: the case `p ≠ 2`.
* `exists_traceFrob_eqW_two`: the case `p = 2`.
* `exists_traceFrob_eqW`: every prime `p`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset WeierstrassCurve

/-- For an odd prime `p`, `n ≥ 1` and `t` with `p ∤ t` and `t² < 4pⁿ`, there is an elliptic curve
`W` over `F_{pⁿ}` with `traceFrob W = t`. -/
theorem exists_traceFrob_eqW_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n) :
    ∃ W : WeierstrassCurve (GaloisField p n), W.IsElliptic ∧ traceFrob W = t := by
  have hp3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hpn : (p : ℤ) ∣ (p : ℤ) ^ n := dvd_pow_self _ (by omega)
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ¬ (p : ℤ) ∣ c ^ 2 + t * c + (p : ℤ) ^ n := by
    by_cases h1 : (p : ℤ) ∣ 1 ^ 2 + t * 1 + (p : ℤ) ^ n
    · refine ⟨2, fun h2 => ?_⟩
      have a1 : (p : ℤ) ∣ 1 + t :=
        (dvd_add_left hpn).1 (by simpa using h1 : (p : ℤ) ∣ (1 + t) + (p : ℤ) ^ n)
      have a2 : (p : ℤ) ∣ 4 + 2 * t :=
        (dvd_add_left hpn).1 (by simpa [add_assoc, mul_comm] using h2 :
          (p : ℤ) ∣ (4 + 2 * t) + (p : ℤ) ^ n)
      have a3 : (p : ℤ) ∣ 2 := by
        have e : (2 : ℤ) = (4 + 2 * t) - 2 * (1 + t) := by ring
        rw [e]; exact dvd_sub a2 (dvd_mul_of_dvd_right a1 2)
      have := Int.le_of_dvd (by norm_num) a3
      omega
    · exact ⟨1, h1⟩
  obtain ⟨κ, _, _, _, _, W, _, γ, hγ⟩ := exists_reduction_cmW p t (p ^ n) (by exact_mod_cast ht)
    c 1 (by simpa [mul_comm, add_comm, add_left_comm] using
      (by exact_mod_cast hc : ¬ (p : ℤ) ∣ c ^ 2 + t * c + ((p ^ n : ℕ) : ℤ)))
  refine exists_traceFrob_eqW_of_root p n hn t hpt ht W (γ - c • (1 : TauCeti.Isogeny.Hom
    W.toAffine W.toAffine)) ?_
  have h2 := hγ
  push_cast at h2
  rw [← h2]
  simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, add_smul, one_smul, mul_one]
  module

/-- For `n ≥ 1` and odd `t` with `t² < 4 · 2ⁿ`, there is an elliptic curve `W` over `F_{2ⁿ}` with
`traceFrob W = t`. -/
theorem exists_traceFrob_eqW_two (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (2 : ℤ) ∣ t)
    (ht : t ^ 2 < 4 * (2 : ℤ) ^ n) :
    ∃ W : WeierstrassCurve (GaloisField 2 n), W.IsElliptic ∧ traceFrob W = t := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : ¬ ((2 : ℕ) : ℤ) ∣ 1 ^ 2 + 1 * 2 * t + 2 ^ 2 * (((2 ^ n : ℕ)) : ℤ) := by
    push_cast; omega
  obtain ⟨κ, _, _, _, _, W, _, γ, hγ⟩ := exists_reduction_cmW 2 t (2 ^ n)
    (by push_cast; exact ht) 1 2 hm
  set α : TauCeti.Isogeny.Hom W.toAffine W.toAffine := γ - 1 with hαdef
  have hαα : α * α = γ * γ - (2 : ℤ) • γ + (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
    rw [hαdef, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one]
    module
  have hrel : α * α = (2 * t) • α - (4 * (2 : ℤ) ^ n) •
      (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) := by
    rw [hαα, hαdef]
    push_cast at hγ
    linear_combination (norm := module) hγ
  have hdeg := ExistsTwo.degree_eq_ex2 W.toAffine α t (2 ^ n) ht hrel
  have hins := ExistsTwo.pullbackDifferential_eq_zero_of_invariant_ex2 W.toAffine α
    (ExistsTwo.pullbackDifferential_invariant_eq_zero_ex2 W.toAffine α t _ hrel)
  have hker : ∀ P : W.toAffine.Point, 2 • P = 0 → α.pointMap P = 0 := fun P hP =>
    ExistsTwo.pointMap_eq_zero_of_two_nsmul_eq_zero_ex2' W α t _ hrel P hP
  have h4 : 4 ∣ α.degree := by
    have : α.degree = 4 * 2 ^ n := by exact_mod_cast hdeg
    exact ⟨2 ^ n, this⟩
  obtain ⟨β, hβ⟩ := exists_eq_two_mul_of_insep W α hins hker h4
  have hββ : β * β - t • β + ((2 : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
    have h0 : (4 : ℤ) • (β * β - t • β + ((2 : ℤ) ^ n) •
        (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine)) = 0 := by
      have hβ' : α = (2 : ℤ) • β := by rw [hβ, ← natCast_zsmul]; rfl
      have := hrel
      rw [hβ', smul_mul_smul_comm, smul_smul] at this
      linear_combination (norm := module) this
    rw [zsmul_eq_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by exact_mod_cast (four_ne_zero : (4 : ℤ) ≠ 0))
  exact exists_traceFrob_eqW_of_root 2 n hn t hpt ht W β hββ

/-- **Deuring.** For a prime `p`, `n ≥ 1` and `t` with `p ∤ t` and `t² < 4pⁿ`, there is an elliptic
curve `W` over `F_{pⁿ}` with `traceFrob W = t`. -/
theorem exists_traceFrob_eqW (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
    (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n) :
    ∃ W : WeierstrassCurve (GaloisField p n), W.IsElliptic ∧ traceFrob W = t := by
  by_cases hp2 : p = 2
  · subst hp2; exact exists_traceFrob_eqW_two n hn t hpt ht
  · exact exists_traceFrob_eqW_odd p hp2 n hn t hpt ht

end RamanujanPeterssonGeneral
