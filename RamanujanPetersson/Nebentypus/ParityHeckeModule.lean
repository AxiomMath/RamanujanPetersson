module

public import RamanujanPetersson.Nebentypus.ParityHeckeTrace
public import RamanujanPetersson.Nebentypus.EichlerGamma1Eigen

/-!
# A Hecke module for the cusp forms of weight `w + 2` with nebentypus

For `N ≥ 5` and a prime `p ∤ N`, there are a finite-dimensional complex vector space `V` and
commuting operators `Tp`, `D` on `V` such that every nonzero cusp form of weight `w + 2` with
nebentypus `χ`, `χ(-1) = (-1)^w`, that is a `T_p`-eigenform with eigenvalue `c` gives a common
eigenvector `v ≠ 0` with `Tp v = χ(p)⁻¹ c v` and `D v = χ(p)⁻¹ v`, and such that for every `n ≥ 1`
the trace of `heckeSeq Tp D p (w + 2) n` is
`-∑_{|t| ≤ 2pⁿ} symTr (w + 2) pⁿ t · ellNParity N w p n t` plus `bdryComboParity N w p n`. The
space is `VModParity N w`, with `Tp` and `D` the operators induced by `pzT p` and `Dalg p w`.

## Main results

* `exists_heckeModule_parity_raw`: the statement above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral

/-- For `N ≥ 5` and a prime `p ∤ N`, there are a finite-dimensional complex vector space `V` and
commuting `Tp`, `D` on `V` such that: for every Dirichlet character `χ` mod `N` with
`χ (-1) = centralScalar w`, every nonzero cusp form of weight `w + 2` and nebentypus `χ` that is a
`T_p`-eigenform with eigenvalue `c` gives `v ≠ 0` with `Tp v = (χ p)⁻¹ c • v` and
`D v = (χ p)⁻¹ • v`; and for every `n ≥ 1`, the trace of `heckeSeq Tp D p (w + 2) n` is
`-∑_{|t| ≤ 2pⁿ} symTr (w + 2) pⁿ t * ellNParity N w p n t + bdryComboParity N w p n`. -/
theorem exists_heckeModule_parity_raw
    (N : ℕ) [NeZero N] (hN : 5 ≤ N)
    (w : ℕ) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    ∃ (V : Type) (_ : AddCommGroup V)
      (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (Tp D : V →ₗ[ℂ] V),
      Commute Tp D ∧
      (∀ (χ : DirichletCharacter ℂ N),
        χ (-1) = centralScalar w →
        ∀ (f : NebentypusCuspForm N ((w : ℤ) + 2) χ)
          (c : ℂ),
          f.toCuspForm ≠ 0 →
          IsHeckeEigenformAtχ f p c →
          ∃ v : V, v ≠ 0 ∧
            Tp v = ((χ p)⁻¹ * c) • v ∧
            D v = (χ p)⁻¹ • v) ∧
      ∀ n : ℕ, 1 ≤ n →
        LinearMap.trace ℂ V
            (heckeSeq Tp D p ((w : ℤ) + 2) n) =
          -∑ t ∈ Finset.Icc
              (-(2 * p ^ n : ℤ)) (2 * p ^ n),
            (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) *
              ellNParity N w p n t +
            bdryComboParity N w p n := by
  haveI := finiteDimensional_VNParity N w
  haveI : FiniteDimensional ℂ (WNParity N w) :=
    Submodule.finiteDimensional_of_le (WNParity_le_VNParity N w)
  refine
    ⟨VModParity N w, inferInstance, inferInstance,
      inferInstance,
      opVParity N w (pzT p),
      opVParity N w (Dalg p w),
      commute_opVParity N w p hpN, ?_, ?_⟩
  · intro χ hχ f c hf he
    exact exists_eigen_opVParity
      N hN w hχ p hpN f c hf he
  · intro n hn
    exact trace_heckeSeq_parity
      N (by omega) w p hpN n hn

end RamanujanPeterssonNebentypus
