module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import RamanujanPetersson.Modular.Deuring.Exists.CM.JIntegral
public import RamanujanPetersson.Modular.Deuring.Exists.CM.ComplexEnd
public import RamanujanPetersson.Modular.Deuring.Exists.CM.Valuation
public import RamanujanPetersson.Modular.Deuring.Exists.CM.GoodModel
public import RamanujanPetersson.Modular.Deuring.Exists.CM.Reduction
public import RamanujanPetersson.Modular.Deuring.Exists.CM.Bridge
public import RamanujanPetersson.Modular.Deuring.Exists.CM.HomRelation

/-!
# A CM curve reduced at a prime above `p`

For a prime `p ≥ 5`, `t, c ∈ ℤ` and `q > 0` with `t² < 4q` and `p ∤ m`, `m = c² + tc + q`, there is
an algebraically closed field `κ` of characteristic `p` and an elliptic curve over `κ` with an
endomorphism `γ` satisfying `γ² - (t + 2c) γ + m = 0`. The curve is the reduction of the curve
`E_L` of the lattice `L = ℤπ + ℤ`, `π = (t + √(t² - 4q))/2`, and `γ` is the reduction of
multiplication by `π + c`: `j(E_L)` is an algebraic integer (Kronecker), so `E_L` has good
reduction at a valuation subring of `ℂ` above `p`, whose residue field is `κ`.

## Main results

* `exists_reduction_cm`: an elliptic curve in characteristic `p` with an endomorphism `γ`
  satisfying `γ² - (t + 2c) γ + c² + tc + q = 0`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- For a prime `p ≥ 5`, `t, c ∈ ℤ` and `q ∈ ℕ` with `t² < 4q` and `p ∤ c² + tc + q`, there are an
algebraically closed field `κ` of characteristic `p`, an elliptic curve `W` over `κ` and an
endomorphism `γ` of `W` with `γ² - (t + 2c) γ + (c² + tc + q) = 0`. -/
theorem exists_reduction_cm (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (t c : ℤ) (q : ℕ)
    (ht : t ^ 2 < 4 * (q : ℤ)) (_hm : ¬ (p : ℤ) ∣ c ^ 2 + t * c + q) :
    ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : CharP κ p) (_ : DecidableEq κ)
      (W : WeierstrassCurve κ) (_ : W.IsElliptic) (γ : TauCeti.Isogeny.Hom W.toAffine W.toAffine),
      γ * γ - (t + 2 * c) • γ + (c ^ 2 + t * c + (q : ℤ)) •
        (1 : TauCeti.Isogeny.Hom W.toAffine W.toAffine) = 0 := by
  classical
  set E := (CM.cmLattice ht).weierstrassCurve
  obtain ⟨β, hβ, hrel⟩ := CM.exists_rationalHom_cm ht c
  have hjE : IsIntegral ℤ E.j := CM.isIntegral_j_cmLattice ht
  obtain ⟨B, hjB, hchar⟩ := CM.exists_valuationSubring_mem_charP p E.j hjE
  set v := B.valuation
  have hvB : v.valuationSubring = B := B.valuationSubring_valuation
  rw [← hvB] at hjB hchar
  have hκ : IsAlgClosed (IsLocalRing.ResidueField v.valuationSubring) :=
    ValuationSubring.isAlgClosed_residueField' _
  have hp := (Fact.out : p.Prime)
  have h2 : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.valuationSubring) p 2).not.mpr
      (fun h => by have := Nat.le_of_dvd two_pos h; omega)
    exact_mod_cast this
  have h3 : (3 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have := (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField v.valuationSubring) p 3).not.mpr
      (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)
    exact_mod_cast this
  obtain ⟨E₁, C, hC, hΔ⟩ := CM.exists_goodModel v.valuationSubring h2 h3 E hjB
  obtain ⟨W, hW, ν, hν, hνrel⟩ := CM.exists_reduced_rationalHom v E E₁ C hC hΔ hβ _ _ hrel
  obtain ⟨f, hf⟩ := CM.exists_hom_pointMap_eq_of_isRationalHom W hν
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, hκ, hchar, inferInstance,
    W, hW, f, ?_⟩
  exact CM.hom_relation_of_pointMap f _ _ (fun P => by simpa only [hf] using hνrel P)

end RamanujanPetersson
