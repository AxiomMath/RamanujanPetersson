module

public import RamanujanPetersson.Gamma0.Modular.Level.HeckeRel
public import RamanujanPetersson.Gamma0.Modular.Level.Trace
public import RamanujanPetersson.Gamma0.Modular.Level.Bound
public import RamanujanPetersson.Gamma0.Modular.Level.Eigen
public import RamanujanPetersson.Gamma0.Modular.Level.HeckeModuleAux

/-!
# The Hecke module at level `N`

The space `VMod N w` of level-`N` period polynomials modulo coboundaries, with
`Tp = opV N w (pzT p)` and `D = opV N w (Dalg p w)`, is a finite-dimensional Hecke module: `Tp` and
`D` commute, every nonzero `T_p`-eigenform of weight `w + 2` on `Γ₀(N)` gives an eigenvector of
`Tp` with the same eigenvalue that is fixed by `D`, and the trace of `heckeSeq` on it is
`-∑_t h_w(t, pⁿ) ellN N p n t + bdryCombo N w p n` (`trace_heckeSeq`), where `bdryCombo` is bounded
by `bdryCombo_bound`.

## Main results

* `exists_heckeModule`: for `N ≥ 5`, `w` even and a prime `p ∤ N`, a finite-dimensional Hecke
  module with these properties, and the resulting estimate for the trace of `heckeSeq`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Polynomial Finset CongruenceSubgroup

/-- For `N ≥ 5`, `w` even and a prime `p ∤ N`, there are a finite-dimensional complex vector space
`V` and commuting operators `Tp`, `D` on it such that every nonzero `f ∈ S_{w+2}(Γ₀(N))` with
`IsHeckeEigenformAt f p c` gives a nonzero `v` with `Tp v = c • v` and `D v = v`, and, for some `C`
and `d` and all `n ≥ 1`, the norm of
`tr(heckeSeq Tp D p (w + 2) n) + ∑_{|t| ≤ 2pⁿ} h_w(t, pⁿ) ellN N p n t` minus
`2 ∑_{x ∈ bigMain p (w + 2)} xⁿ` is at most `C (n + 1)^d ramanujanRadius p (w + 2) ^ n`. -/
theorem exists_heckeModule (N : ℕ) [NeZero N] (hN : 5 ≤ N) (w : ℕ) (hw : Even w) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : FiniteDimensional ℂ V)
      (Tp D : V →ₗ[ℂ] V), Commute Tp D ∧
      (∀ (f : CuspForm (Gamma0 N) ((w : ℤ) + 2)) (c : ℂ), f ≠ 0 → IsHeckeEigenformAt f p c →
        ∃ v : V, v ≠ 0 ∧ Tp v = c • v ∧ D v = v) ∧
      ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
        ‖LinearMap.trace ℂ V (heckeSeq Tp D p ((w : ℤ) + 2) n)
          + ∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
              (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
          - 2 * ((bigMain p ((w : ℤ) + 2)).map (· ^ n)).sum‖ ≤
          C * (n + 1) ^ d * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  refine ⟨VMod N w, inferInstance, inferInstance, finiteDimensional_VMod N w,
    opV N w (pzT p), opV N w (Dalg p w), commute_opV N w hw p hpN,
    fun f c hf he => exists_eigen_opV N hN w hw p hpN f c hf he, ?_⟩
  obtain ⟨C, d, h⟩ := bdryCombo_bound N hN w hw p hpN
  refine ⟨C, d, fun n hn => ?_⟩
  have key : LinearMap.trace ℂ (VMod N w)
        (heckeSeq (opV N w (pzT p)) (opV N w (Dalg p w)) p ((w : ℤ) + 2) n)
      + ∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
      - 2 * ((bigMain p ((w : ℤ) + 2)).map (· ^ n)).sum =
      bdryCombo N w p n - (if w = 0 then 2 * (p : ℂ) ^ n else 0) := by
    rw [trace_heckeSeq N (by omega) w hw p hpN n hn]
    by_cases h0 : w = 0
    · subst h0; simp [bigMain]
    · have : ((w : ℤ) + 2) ≠ 2 := by omega
      simp [bigMain, this, h0]
  rw [key]
  exact h n hn

end RamanujanPeterssonGeneral
