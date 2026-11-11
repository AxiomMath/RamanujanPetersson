module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Bridge
public import RamanujanPetersson.Modular.Deuring.Exists.CharZero
public import TauCeti.AlgebraicGeometry.EllipticCurve.DeuringNormalForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.Legendre
public import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic

/-!
# A CM curve reduced at a prime above `p`, in every residue characteristic

An elliptic curve over an algebraically closed field `K` whose `j`-invariant lies in a valuation
subring `B` has a model over `B` with good reduction: the Deuring normal form `y² + αxy + y = x³`,
with `Δ = α³ - 27` a unit, when `3` is a unit in `B`, and otherwise the Legendre form
`y² = x(x - 1)(x - λ)`, with `Δ = 16 λ²(λ - 1)²` a unit, since then `2` is a unit and `λ`, `λ⁻¹`
and `(1 - λ)⁻¹` are integral. The curve with complex multiplication by `ℤ[π]`, `π² - tπ + q = 0`,
has integral `j`-invariant; reducing it at a prime above `p` gives a curve over an algebraically
closed field of characteristic `p` with an endomorphism `γ`, the reduction of `a + bπ`, satisfying
`γ² - (2a + bt) γ + (a² + abt + b²q) = 0`.

## Main results

* `exists_goodModelW`: a model with good reduction over a valuation subring containing `j`.
* `exists_reduction_cmW`: the reduced CM curve with the endomorphism `γ`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson WeierstrassCurve TauCeti

/-- An equation `C • E_L = W'` over a finite extension `L` of an algebraically closed field `K`
descends to `K` along a ring homomorphism `σ : L →+* K`. -/
private theorem exists_smul_eq_mapW {K : Type*} [Field K] [IsAlgClosed K] (E : WeierstrassCurve K)
    {L : Type*} [Field L] [Algebra K L] [FiniteDimensional K L] (C : VariableChange L)
    (W' : WeierstrassCurve L) (h : C • E.baseChange L = W') :
    ∃ (σ : L →+* K) (C' : VariableChange K), C' • E = W'.map σ := by
  let σ : L →ₐ[K] K := IsAlgClosed.lift
  refine ⟨σ.toRingHom, C.map σ.toRingHom, ?_⟩
  have h1 := map_variableChange (W := E.baseChange L) (C := C) (φ := σ.toRingHom)
  rw [h] at h1
  rw [← h1]
  have : (E.baseChange L).map σ.toRingHom = E := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    have : σ.toRingHom.comp (algebraMap K L) = RingHom.id K := by ext x; simp
    rw [this, WeierstrassCurve.map_id]
  rw [this]

private theorem isIntegral_deuringW {K : Type*} [Field K] (B : ValuationSubring K) {c : B} {a : K}
    (h : a ^ 3 * (a ^ 3 - 24) ^ 3 = algebraMap B K c * (a ^ 3 - 27)) : IsIntegral B a := by
  open Polynomial in
  refine ⟨X ^ 3 * (X ^ 3 - 24) ^ 3 - C c * (X ^ 3 - 27), ?_, ?_⟩
  · monicity!
  · simp only [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C, eval₂_ofNat]
    rw [h, sub_self]

private theorem isIntegral_legendreW {K : Type*} [Field K] (B : ValuationSubring K) {c : B} {x : K}
    (h : (x ^ 2 + x + 1) ^ 3 = algebraMap B K c * (x ^ 2 * (x + 1) ^ 2)) : IsIntegral B x := by
  open Polynomial in
  refine ⟨(X ^ 2 + X + 1) ^ 3 - C c * (X ^ 2 * (X + 1) ^ 2), ?_, ?_⟩
  · monicity!
  · simp only [eval₂_sub, eval₂_pow, eval₂_add, eval₂_mul, eval₂_X, eval₂_C, eval₂_one]
    rw [h, sub_self]

private theorem residue_Δ_ne_zeroW {K : Type*} [Field K] (B : ValuationSubring K)
    (E₁ : WeierstrassCurve B) (h : IsUnit E₁.Δ) : (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  rw [WeierstrassCurve.map_Δ]
  exact (h.map _).ne_zero

private theorem goodModel_deuringW {K : Type*} [Field K] [IsAlgClosed K] (B : ValuationSubring K)
    (h3 : IsUnit (3 : B)) (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j ∈ B) :
    ∃ (E₁ : WeierstrassCurve B) (C : WeierstrassCurve.VariableChange K),
      C • E = E₁.map B.subtype ∧ (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  have h3K : (3 : K) ≠ 0 := by
    have := (h3.map B.subtype).ne_zero
    rwa [map_ofNat] at this
  obtain ⟨L, _, _, _, _, C, a, hC⟩ := exists_variableChange_smul_baseChange_eq_deuringNormalForm E h3K
  obtain ⟨σ, C', hC'⟩ := exists_smul_eq_mapW E C _ hC
  rw [map_deuringNormalForm] at hC'
  set a' := σ a with ha'
  haveI : (deuringNormalForm a').IsElliptic := by rw [← hC']; infer_instance
  have hjeq : (deuringNormalForm a').j = E.j := by convert variableChange_j E C' using 2; exact hC'.symm
  have hΔ : a' ^ 3 - 27 ≠ 0 := ((isElliptic_deuringNormalForm_iff a').mp ‹_›).ne_zero
  obtain ⟨c, hc⟩ : ∃ c : B, (c : K) = E.j := ⟨⟨_, hj⟩, rfl⟩
  have key : a' ^ 3 * (a' ^ 3 - 24) ^ 3 = algebraMap B K c * (a' ^ 3 - 27) := by
    have : algebraMap B K c = E.j := hc
    rw [this, ← hjeq, deuringNormalForm_j, div_mul_cancel₀ _ hΔ]
  obtain ⟨α, hα⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_deuringW B key)
  have hdvd : (α ^ 3 - 27) * (c - (α ^ 9 - 45 * α ^ 6 + 513 * α ^ 3 + 27)) = 3 ^ 6 :=
    IsFractionRing.injective B K (by
      simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, hα]
      linear_combination (-1 : K) * key)
  have hunit : IsUnit (α ^ 3 - 27) := isUnit_of_mul_isUnit_left (hdvd ▸ h3.pow 6)
  have hmap : (deuringNormalForm α).map B.subtype = deuringNormalForm a' := by
    rw [map_deuringNormalForm]; exact congrArg _ hα
  refine ⟨deuringNormalForm α, C', by rw [hC', ← hmap], ?_⟩
  exact residue_Δ_ne_zeroW B _ (by rw [deuringNormalForm_Δ]; exact hunit)

private theorem goodModel_legendreW {K : Type*} [Field K] [IsAlgClosed K] (B : ValuationSubring K)
    (h2 : IsUnit (2 : B)) (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j ∈ B) :
    ∃ (E₁ : WeierstrassCurve B) (C : WeierstrassCurve.VariableChange K),
      C • E = E₁.map B.subtype ∧ (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  have h2K : (2 : K) ≠ 0 := by
    have := (h2.map B.subtype).ne_zero
    rwa [map_ofNat] at this
  obtain ⟨L, _, _, _, _, C, b₀, hC⟩ := exists_variableChange_smul_baseChange_eq_freyCurve_one E h2K
  obtain ⟨σ, C', hC'⟩ := exists_smul_eq_mapW E C _ hC
  rw [map_freyCurve, map_one] at hC'
  set b := σ b₀ with hb
  haveI hell : (freyCurve 1 b).IsElliptic := by rw [← hC']; infer_instance
  have hjeq : (freyCurve 1 b).j = E.j := by convert variableChange_j E C' using 2; exact hC'.symm
  obtain ⟨-, -, hbu, hb1u⟩ := (isElliptic_freyCurve_iff 1 b).mp hell
  have hb0 : b ≠ 0 := hbu.ne_zero
  have hb1 : 1 + b ≠ 0 := hb1u.ne_zero
  obtain ⟨J, hJ⟩ : ∃ c : B, (c : K) = E.j := ⟨⟨_, hj⟩, rfl⟩
  have h256 : IsUnit (256 : B) := by
    rw [show (256 : B) = 2 ^ 8 by norm_num]
    exact h2.pow 8
  set c : B := J * ↑h256.unit⁻¹
  have hc : algebraMap B K c * 256 = algebraMap B K J := by
    rw [← map_ofNat (algebraMap B K) 256, ← map_mul, mul_assoc, h256.val_inv_mul, mul_one]
  have key : (b ^ 2 + b + 1) ^ 3 = algebraMap B K c * (b ^ 2 * (b + 1) ^ 2) := by
    have hden : (1 : K) ^ 2 * b ^ 2 * (1 + b) ^ 2 ≠ 0 := by
      rw [one_pow, one_mul]
      exact mul_ne_zero (pow_ne_zero 2 hb0) (pow_ne_zero 2 hb1)
    have hJ' : algebraMap B K J = (freyCurve 1 b).j := by rw [hjeq]; exact hJ
    rw [freyCurve_j, ← hc, eq_div_iff hden] at hJ'
    have h256K : (256 : K) ≠ 0 := by
      rw [show (256 : K) = 2 ^ 8 by norm_num]
      exact pow_ne_zero 8 h2K
    exact mul_left_cancel₀ h256K (by linear_combination -hJ')
  obtain ⟨β, hβ⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_legendreW B key)
  obtain ⟨ς, hς⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_legendreW B (x := b⁻¹) (c := c) (by field_simp; linear_combination key))
  obtain ⟨ρ, hρ⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (isIntegral_legendreW B (x := -(1 + b)⁻¹) (c := c) (by field_simp; linear_combination key))
  have hinj := IsFractionRing.injective B K
  have hβu : IsUnit β := .of_mul_eq_one ς (hinj (by
    rw [map_mul, hβ, hς, mul_inv_cancel₀ hb0, map_one]))
  have hβ1 : IsUnit (1 + β) := .of_mul_eq_one (-ρ) (hinj (by
    rw [map_mul, map_add, map_neg, map_one, hβ, hρ, neg_neg, mul_inv_cancel₀ hb1]))
  have hmap : (freyCurve 1 β).map B.subtype = freyCurve 1 b := by
    rw [map_freyCurve, map_one]; exact congrArg _ hβ
  refine ⟨freyCurve 1 β, C', by rw [hC', ← hmap], ?_⟩
  refine residue_Δ_ne_zeroW B _ ?_
  rw [freyCurve_Δ]
  have : IsUnit (16 : B) := by
    rw [show (16 : B) = 2 ^ 4 by norm_num]; exact h2.pow 4
  simp only [one_pow, one_mul, mul_one]
  exact (this.mul (hβu.pow 2)).mul (hβ1.pow 2)

/-- An elliptic curve `E` over an algebraically closed field `K` whose `j`-invariant lies in the
valuation subring `B` is isomorphic, by a variable change `C`, to the base change of a Weierstrass
curve `E₁` over `B` whose reduction modulo the maximal ideal of `B` has nonzero discriminant. -/
theorem exists_goodModelW {K : Type*} [Field K] [IsAlgClosed K] (B : ValuationSubring K)
    (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j ∈ B) :
    ∃ (E₁ : WeierstrassCurve B) (C : WeierstrassCurve.VariableChange K),
      C • E = E₁.map B.subtype ∧ (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  by_cases h3 : IsUnit (3 : B)
  · exact goodModel_deuringW B h3 E hj
  · refine goodModel_legendreW B ?_ E hj
    by_contra h2
    have h2' : (2 : B) ∈ IsLocalRing.maximalIdeal B := (IsLocalRing.mem_maximalIdeal _).2 h2
    have h3' : (3 : B) ∈ IsLocalRing.maximalIdeal B := (IsLocalRing.mem_maximalIdeal _).2 h3
    have h1 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
      have e : (1 : B) = 3 - 2 := by norm_num
      rw [e]; exact Ideal.sub_mem _ h3' h2'
    exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 h1)

open RamanujanPetersson.CM in
/-- Multiplication by `γ = a + bπ` on `E_L(ℂ)`, `L = ℤπ + ℤ`, is a rational endomorphism satisfying
`γ² - (2a + bt) γ + (a² + abt + b²q) = 0` on points. -/
private theorem exists_rationalHom_cm_abW {t : ℤ} {q : ℕ} (ht : t ^ 2 < 4 * (q : ℤ)) (a b : ℤ) :
    ∃ β : (cmLattice ht).weierstrassCurve.toAffine.Point →+
        (cmLattice ht).weierstrassCurve.toAffine.Point,
      WeierstrassCurve.Affine.IsRationalHom β ∧
        ∀ P, β (β P) - (2 * a + b * t) • β P + (a ^ 2 + a * b * t + b ^ 2 * (q : ℤ)) • P = 0 := by
  set L := cmLattice ht
  obtain ⟨β, hβ, hβz⟩ := L.exists_isRationalHom_mul (α := (a : ℂ) + b * cmPi t q)
    (mul_mem_cmLattice ht a b)
  refine ⟨β, hβ, fun P => ?_⟩
  obtain ⟨z, rfl⟩ := L.weierstrassPoint_surjective P
  have hsq := cmPi_sq ht
  have key : ((a : ℂ) + b * cmPi t q) * (((a : ℂ) + b * cmPi t q) * z) -
      ((2 * a + b * t : ℤ) : ℂ) * (((a : ℂ) + b * cmPi t q) * z) +
      ((a ^ 2 + a * b * t + b ^ 2 * (q : ℤ) : ℤ) : ℂ) * z = 0 := by
    push_cast; linear_combination (b : ℂ) ^ 2 * z * hsq
  have hz : ∀ (n : ℤ) (w : ℂ), n • L.weierstrassPoint w = L.weierstrassPoint ((n : ℂ) * w) := by
    intro n w
    rw [← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply, ← map_zsmul, zsmul_eq_mul]
  rw [hβz, hβz, hz, hz, ← L.weierstrassPointHom_apply, ← L.weierstrassPointHom_apply,
    ← L.weierstrassPointHom_apply, ← map_sub, ← map_add, key, map_zero]

open RamanujanPetersson.CM in
/-- For a prime `p`, `t² < 4q` and integers `a`, `b` with `p ∤ a² + abt + b²q`, there are an
algebraically closed field `κ` of characteristic `p`, an elliptic curve `W` over `κ` and an
endomorphism `γ` of `W` with `γ * γ - (2a + bt) • γ + (a² + abt + b²q) • 1 = 0`. -/
theorem exists_reduction_cmW (p : ℕ) [Fact p.Prime] (t : ℤ) (q : ℕ)
    (ht : t ^ 2 < 4 * (q : ℤ)) (a b : ℤ) (hm : ¬ (p : ℤ) ∣ a ^ 2 + a * b * t + b ^ 2 * q) :
    ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : CharP κ p) (_ : DecidableEq κ)
      (W : WeierstrassCurve κ) (_ : W.IsElliptic) (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine),
      γ * γ - (2 * a + b * t) • γ + (a ^ 2 + a * b * t + b ^ 2 * (q : ℤ)) •
        (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
  classical
  set E := (cmLattice ht).weierstrassCurve
  obtain ⟨β, hβ, hrel⟩ := exists_rationalHom_cm_abW ht a b
  have hjE : IsIntegral ℤ E.j := isIntegral_j_cmLattice ht
  obtain ⟨B, hjB, hchar⟩ := exists_valuationSubring_mem_charP p E.j hjE
  set v := B.valuation
  have hvB : v.valuationSubring = B := B.valuationSubring_valuation
  rw [← hvB] at hjB hchar
  have hκ : IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) :=
    ValuationSubring.isAlgClosed_residueField' _
  obtain ⟨E₁, C, hC, hΔ⟩ := exists_goodModelW v.valuationSubring E hjB
  obtain ⟨W, hW, ν, hν, hνrel⟩ := exists_reduced_rationalHom v E E₁ C hC hΔ hβ _ _ hrel
  obtain ⟨f, hf⟩ := exists_hom_pointMap_eq_of_isRationalHom W hν
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, hκ, hchar, inferInstance,
    W, hW, f, ?_⟩
  exact hom_relation_of_pointMap f _ _ (fun P => by simpa only [hf] using hνrel P)

end RamanujanPeterssonGeneral
