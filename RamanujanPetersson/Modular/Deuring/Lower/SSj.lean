module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# The `j`-invariant of a supersingular curve satisfies `j ^ p² = j`

For a supersingular elliptic curve `W` over a field of characteristic `p`, `W.j ^ (p ^ 2) = W.j`
(Silverman, *The Arithmetic of Elliptic Curves*, Theorem V.3.1).

## Main results

* `SS3.ss_j_pow`: `W.j ^ (p ^ 2) = W.j` for a supersingular `W`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny

namespace RamanujanPetersson.SS3

/-- If the elliptic curve `W` over a field `L` of characteristic exponent `p` (a prime) is
supersingular, then `W.j ^ (p ^ 2) = W.j`. -/
theorem ss_j_pow {L : Type*} [Field L] (p : ℕ) [ExpChar L p] (hp : p.Prime)
    (W : WeierstrassCurve L) [W.IsElliptic] (hss : W.IsSupersingular p) :
    W.j ^ (p ^ 2) = W.j := by
  classical
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set φ := mulByIntIsogenyOfNeZero W.toAffine hp0 with hφ
  have hdeg : φ.degree = p ^ 2 := by
    rw [hφ, degree_mulByIntIsogenyOfNeZero]; simp
  have hsep : φ.separableDegree = 1 :=
    (WeierstrassCurve.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one (p := p)
      (W := W)).1 hss
  have hins : φ.inseparableDegree = p ^ 2 := by
    have h := φ.separableDegree_mul_inseparableDegree
    rw [hsep, hdeg, one_mul] at h
    exact h
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hins
  have hχdeg : χ.degree = 1 := by
    have h := congrArg Isogeny.degree hχ
    rw [degree_comp, degree_iterateRelativeFrobeniusIsogeny, hdeg] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2) (h.trans (one_mul _).symm)
  obtain ⟨C, hC, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχdeg
  have h1 := WeierstrassCurve.variableChange_j (W := W.map (iterateFrobenius L p 2)) (C := C)
  have h2 : (C • W.map (iterateFrobenius L p 2)).j = W.j := by
    simp only [hC]
  rw [h2, WeierstrassCurve.map_j] at h1
  simpa [iterateFrobenius_def] using h1.symm

end RamanujanPetersson.SS3
