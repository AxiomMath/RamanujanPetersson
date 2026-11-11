module

public import RamanujanPetersson.Nebentypus.NebentypusRootScale
public import RamanujanPetersson.Gamma0.Analysis.PowerSumPoly

/-!
# An eigenvalue bound from a power-sum comparison, for arbitrary nebentypus

Let `χ` be a Dirichlet character mod `N`, `p` a natural number coprime to `N`, and `Tp`, `D`
commuting operators on a finite-dimensional complex vector space with a common eigenvector `v ≠ 0`,
`Tp v = χ(p)⁻¹ c v` and `D v = χ(p)⁻¹ v`. Suppose that the trace of `heckeSeq Tp D p k n` is
compared, up to an error `O((n + 1)^d rⁿ)`, with `2 (∑_{γ ∈ K} γⁿ - oriented n)`, and that
`oriented n` is compared, up to an error of the same shape, with `∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ`,
where `K ≤ L` and every `γ ∈ M` has `‖γ‖ ≤ r`. Then `‖c‖ ≤ 2 r`. No bound is assumed on the
elements of `K` or `L`.

## Main results

* `norm_nebentypus_eigenvalue_le_of_powerSum_comparison`: the bound `‖c‖ ≤ 2 r` above.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonNebentypus

open Module Submodule
open RamanujanPeterssonGeneral

/-- Let `χ` be a Dirichlet character mod `N`, `p` coprime to `N`, and `Tp`, `D` commuting operators
on a finite-dimensional complex vector space with `Tp v = (χ p)⁻¹ c • v` and `D v = (χ p)⁻¹ • v`
for some `v ≠ 0`. Let `K ≤ L` and `M` be multisets with `‖γ‖ ≤ r` for all `γ ∈ M`. If, for every
`n ≥ 1`, `‖tr (heckeSeq Tp D p k n) + 2 oriented n - 2 ∑_{γ ∈ K} γⁿ‖ ≤ Cmod (n + 1)^dmod rⁿ` and
`‖oriented n - (∑_{γ ∈ L} γⁿ - ∑_{γ ∈ M} γⁿ)‖ ≤ Cgeom (n + 1)^dgeom rⁿ`, then `‖c‖ ≤ 2 r`. -/
theorem norm_nebentypus_eigenvalue_le_of_powerSum_comparison
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Tp D : V →ₗ[ℂ] V) (hcomm : Commute Tp D)
    (p : ℕ) (hcop : p.Coprime N) (k : ℤ) (c : ℂ)
    (v : V) (hv : v ≠ 0)
    (hTv : Tp v = ((χ p)⁻¹ * c) • v)
    (hDv : D v = (χ p)⁻¹ • v)
    (oriented : ℕ → ℂ) (K L M : Multiset ℂ)
    (Cmod Cgeom r : ℝ) (dmod dgeom : ℕ)
    (hCmod : 0 ≤ Cmod) (hCgeom : 0 ≤ Cgeom) (hr : 0 ≤ r)
    (hK : K ≤ L)
    (hM : ∀ γ ∈ M, ‖γ‖ ≤ r)
    (hmod : ∀ n, 1 ≤ n →
      ‖LinearMap.trace ℂ V (heckeSeq Tp D p k n) + 2 * oriented n -
          2 * (K.map (· ^ n)).sum‖ ≤
        Cmod * (n + 1) ^ dmod * r ^ n)
    (hgeom : ∀ n, 1 ≤ n →
      ‖oriented n -
          ((L.map (· ^ n)).sum - (M.map (· ^ n)).sum)‖ ≤
        Cgeom * (n + 1) ^ dgeom * r ^ n) :
    ‖c‖ ≤ 2 * r := by
  obtain ⟨B, α, β, α₀, β₀, htrace, hα, hβ, hsum, hprod,
      hnormα, hnormβ, hsub⟩ :=
    exists_multiset_trace_heckeSeq_nebentypus_scaled χ Tp D hcomm p hcop k c
      v hv hTv hDv
  obtain ⟨L', rfl⟩ := Multiset.le_iff_exists_add.mp hK
  have hχnorm : ‖χ p‖ = 1 := by
    simpa [ZMod.coe_unitOfCoprime] using
      χ.unit_norm_eq_one (ZMod.unitOfCoprime p hcop)
  have hscale (S : Multiset ℂ) (n : ℕ) :
      (((S.map (fun z => χ p * z)).map (· ^ n)).sum) =
        (χ p) ^ n * (S.map (· ^ n)).sum := by
    induction S using Multiset.induction_on with
    | empty => simp
    | @cons z S ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, ih, mul_pow]
        ring
  have hMscaled : ∀ γ ∈ M.map (fun z => χ p * z), ‖γ‖ ≤ r := by
    intro γ hγ
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hγ
    simpa [norm_mul, hχnorm] using hM z hz
  let rawTrace : ℕ → ℂ := fun n =>
    (χ p) ^ n *
      (LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
        2 * ((L'.map (· ^ n)).sum - (M.map (· ^ n)).sum))
  have hR : ∀ n, 1 ≤ n →
      ‖rawTrace n‖ ≤ (Cmod + 2 * Cgeom) *
        (n + 1) ^ (max dmod dgeom) * r ^ n := by
    intro n hn
    have hm := hmod n hn
    have hg := hgeom n hn
    have he :
        LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
            2 * ((L'.map (· ^ n)).sum - (M.map (· ^ n)).sum) =
          (LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
              2 * oriented n - 2 * (K.map (· ^ n)).sum) -
            2 * (oriented n -
              (((K + L').map (· ^ n)).sum - (M.map (· ^ n)).sum)) := by
      simp only [Multiset.map_add, Multiset.sum_add]
      ring
    have hn1 : (1 : ℝ) ≤ n + 1 := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hpwmod : ((n : ℝ) + 1) ^ dmod ≤
        ((n : ℝ) + 1) ^ (max dmod dgeom) :=
      pow_le_pow_right₀ hn1 (le_max_left _ _)
    have hpwgeom : ((n : ℝ) + 1) ^ dgeom ≤
        ((n : ℝ) + 1) ^ (max dmod dgeom) :=
      pow_le_pow_right₀ hn1 (le_max_right _ _)
    have hrn : 0 ≤ r ^ n := pow_nonneg hr n
    dsimp only [rawTrace]
    rw [norm_mul, norm_pow, hχnorm, one_pow, one_mul, he]
    calc
      _ ≤ ‖LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
              2 * oriented n - 2 * (K.map (· ^ n)).sum‖ +
            ‖2 * (oriented n -
              (((K + L').map (· ^ n)).sum - (M.map (· ^ n)).sum))‖ :=
        norm_sub_le _ _
      _ = ‖LinearMap.trace ℂ V (heckeSeq Tp D p k n) +
              2 * oriented n - 2 * (K.map (· ^ n)).sum‖ +
            2 * ‖oriented n -
              (((K + L').map (· ^ n)).sum - (M.map (· ^ n)).sum)‖ := by
        rw [norm_mul]
        norm_num
      _ ≤ Cmod * (n + 1) ^ dmod * r ^ n +
            2 * (Cgeom * (n + 1) ^ dgeom * r ^ n) := by
        gcongr
      _ ≤ (Cmod + 2 * Cgeom) *
            (n + 1) ^ (max dmod dgeom) * r ^ n := by
        have hm' : Cmod * (n + 1) ^ dmod * r ^ n ≤
            Cmod * (n + 1) ^ (max dmod dgeom) * r ^ n := by
          gcongr
        have hg' : Cgeom * (n + 1) ^ dgeom * r ^ n ≤
            Cgeom * (n + 1) ^ (max dmod dgeom) * r ^ n := by
          gcongr
        nlinarith
  have hpowers : ∀ n, 1 ≤ n →
      (((B + L'.map (fun z => χ p * z) +
          L'.map (fun z => χ p * z)).map (· ^ n)).sum) =
        (((M.map (fun z => χ p * z) +
          M.map (fun z => χ p * z)).map (· ^ n)).sum) + rawTrace n := by
    intro n hn
    simp only [Multiset.map_add, Multiset.sum_add, htrace n,
      hscale, rawTrace]
    ring
  have hbound := norm_le_of_powerSum_poly
    (B + L'.map (fun z => χ p * z) + L'.map (fun z => χ p * z))
    (M.map (fun z => χ p * z) + M.map (fun z => χ p * z)) rawTrace
    (Cmod + 2 * Cgeom) r (max dmod dgeom) hr
    (fun γ hγ => by
      rcases Multiset.mem_add.mp hγ with hγ | hγ <;>
        exact hMscaled γ hγ)
    hR hpowers
  have hαr : ‖α‖ ≤ r := hbound α (by
    apply Multiset.mem_add.mpr
    left
    apply Multiset.mem_add.mpr
    left
    exact Multiset.mem_of_le hsub (by simp))
  have hβr : ‖β‖ ≤ r := hbound β (by
    apply Multiset.mem_add.mpr
    left
    apply Multiset.mem_add.mpr
    left
    exact Multiset.mem_of_le hsub (by simp))
  rw [← hsum]
  calc
    ‖α + β‖ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
    _ ≤ 2 * r := by linarith

end RamanujanPeterssonNebentypus
