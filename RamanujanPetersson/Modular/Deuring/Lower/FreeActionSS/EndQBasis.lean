module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.EndQBasis

/-!
# The quadratic-order structure on `End_F(E)` for `a_E² < 4q`

For an elliptic curve `E_x = shortW x.1 x.2` over a finite field `F` with `a_{E_x}² < 4q`,
`q = #F`, the commutative ring `O = End_F(E_x)` (`SSEnd x hW`) has a `QBasis`: a `ℤ`-basis `1, ω`
with `ω² = sω - m`, `s, m ∈ ℤ`.

## Main results

* `FSS.nonempty_qBasis_ssEnd`: `SSEnd x hW` has a `QBasis`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace FSS

open TauCeti TauCeti.Isogeny

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [DecidableEq F] in
/-- For an elliptic curve `E_x` over a finite field `F` with `a_{E_x}² < 4q`, `q = #F`, the ring
`O = End_F(E_x)` (`SSEnd x hW`) has a `QBasis`: a `ℤ`-basis `1, ω` with `ω² = sω - m` for some
`s, m ∈ ℤ`. -/
theorem nonempty_qBasis_ssEnd (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) : Nonempty (QBasis (SSEnd x hW)) := by
  classical
  have ht' : (shortW x.1 x.2).frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ) := hW
  obtain ⟨ω, hω⟩ := exists_basis_one_omega (shortW x.1 x.2) ht'
  set φ := SSEnd.ringEquiv x hW with hφ
  refine ⟨⟨φ.symm ω,
    QuadraticMap.polar
      (fun h : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine ↦ (h.degree : ℤ)) ω 1,
    (ω.degree : ℤ), ?_, ?_⟩⟩
  · intro z
    obtain ⟨uv, h, huniq⟩ := hω (φ z)
    refine ⟨uv, φ.injective ?_, fun uv' h' => huniq uv' ?_⟩
    · simpa [map_add, map_mul, map_intCast] using h
    · simpa [map_add, map_mul, map_intCast] using congrArg φ h'
  · apply φ.injective
    have h := Hom.mul_self_eq_polar_smul_sub_degree ω
    have e1 : (QuadraticMap.polar
          (fun h : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine ↦ (h.degree : ℤ))
          ω 1 : ℤ) • ω =
        ((QuadraticMap.polar
          (fun h : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine ↦ (h.degree : ℤ))
          ω 1 : ℤ) : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) * ω :=
      zsmul_eq_mul _ _
    have e2 : ((ω.degree : ℤ)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) =
        ((ω.degree : ℤ) : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) := zsmul_one _
    rw [e1, e2] at h
    simpa [map_sub, map_mul, map_pow, map_intCast, pow_two] using h

end FSS

end RamanujanPetersson
