module

public import RamanujanPetersson.Modular.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Separability
public import RamanujanPetersson.Modular.Deuring.Exists.InseparableRoot.Main
public import RamanujanPetersson.Modular.Deuring.Exists.FrobeniusDescent.Main

/-!
# A curve over `F_q` with trace `t` from an endomorphism in characteristic `p` (Deuring)

Let `κ` be algebraically closed of characteristic `p ≥ 5`, and `Ē/κ` elliptic with an endomorphism
`γ` satisfying `γ² - (t + 2c) γ + (c² + t c + q) = 0`, where `q = pⁿ`, `p ∤ t`, `t² < 4q`. Then
`π̄ = γ - c` satisfies `π̄² - t π̄ + q = 0`, and one of `π̄`, `t - π̄` is purely inseparable. A
purely inseparable root of `X² - tX + q` factors through the `q`-power Frobenius, so `j(Ē) ∈ F_q`,
and a twist of a short model of `Ē` over `F_q` has Frobenius `π̄`, hence trace `t`.

## Main results

* `exists_separableDegree_eq_one_root`: a purely inseparable root of `X² - tX + q` in `End(Ē)`.
* `exists_traceFrob_eq_of_separableDegree_eq_one`: a purely inseparable root of `X² - tX + q` gives
  a short curve over `F_q` with trace `t`.
* `exists_traceFrob_eq_of_endomorphism`: an endomorphism `γ` as above gives a short curve over
  `F_q` with trace `t`.
-/

@[expose] public section

namespace RamanujanPetersson

open TauCeti.Isogeny in
/-- Let `κ` be algebraically closed of characteristic `p ≥ 5`, `q = pⁿ`, `p ∤ t` and `t² < 4q`. If
an endomorphism `γ` of `W/κ` satisfies `γ² - (t + 2c) γ + (c² + tc + q) = 0`, there is an isogeny
`φ : W → W` of separable degree `1` with `φ² - tφ + q = 0`. -/
theorem exists_separableDegree_eq_one_root (p : ℕ) [Fact p.Prime] (_hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (c : ℤ)
    (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hγ : γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (p : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom
      W.toAffine W.toAffine) = 0) :
    ∃ φ : TauCeti.Isogeny W.toAffine W.toAffine, φ.separableDegree = 1 ∧
      Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0 := by
  have : Fact (p.Prime) := inferInstance
  refine exists_sepDeg_one_aux p n hn t hpt ht W (γ - c • (1 : Hom W.toAffine W.toAffine)) ?_
  rw [← hγ]
  simp only [mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, add_smul]
  module

open TauCeti.Isogeny in
/-- Let `κ` be algebraically closed of characteristic `p ≥ 5`, `q = pⁿ` and `t² < 4q`. If an
isogeny `φ : W → W` of separable degree `1` satisfies `φ² - tφ + q = 0`, then some nonsingular
`y² = x³ + ax + b` over `GaloisField p n` has trace `t`. -/
theorem exists_traceFrob_eq_of_separableDegree_eq_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (n : ℕ) (hn : 1 ≤ n) (t : ℤ) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (φ : TauCeti.Isogeny W.toAffine W.toAffine)
    (hφ : φ.separableDegree = 1)
    (hrel : Hom.ofIsogeny φ * Hom.ofIsogeny φ - t • Hom.ofIsogeny φ +
        ((p : ℤ) ^ n) • (1 : Hom W.toAffine W.toAffine) = 0) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  exact PB.exists_traceFrob_eq p hp5 n hn t ht W φ hφ hrel

/-- Deuring's argument in characteristic `p`: let `κ` be algebraically closed of characteristic
`p ≥ 5`, `q = pⁿ`, `p ∤ t` and `t² < 4q`. If an elliptic curve over `κ` has an endomorphism `γ`
with `γ² - (t + 2c) γ + (c² + tc + q) = 0`, then some nonsingular `y² = x³ + ax + b` over
`GaloisField p n` has trace `t`. -/
theorem exists_traceFrob_eq_of_endomorphism (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ)
    (hn : 1 ≤ n) (t : ℤ) (hpt : ¬ (p : ℤ) ∣ t) (ht : t ^ 2 < 4 * (p : ℤ) ^ n)
    {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p]
    (W : WeierstrassCurve κ) [W.IsElliptic] (c : ℤ)
    (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine)
    (hγ : γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (p : ℤ) ^ n) • (1 : TauCeti.Isogeny.Hom
      W.toAffine W.toAffine) = 0) :
    ∃ x : GaloisField p n × GaloisField p n,
      4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 ∧ traceFrob (shortW x.1 x.2) = t := by
  obtain ⟨φ, hφ, hrel⟩ := exists_separableDegree_eq_one_root p hp5 n hn t hpt ht W c γ hγ
  exact exists_traceFrob_eq_of_separableDegree_eq_one p hp5 n hn t ht W φ hφ hrel

end RamanujanPetersson
