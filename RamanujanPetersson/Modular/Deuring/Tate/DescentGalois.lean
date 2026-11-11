module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
public import RamanujanPetersson.Modular.Deuring.Tate.DescentSep

/-!
# Galois descent of the factor through `[N]`

If `β ∈ End_F(E)` and `γ_K ∈ End(E_K)` satisfy `β_K = γ_K ∘ [n]`, with `K/F` Galois, then `γ_K` is
the base change of some `γ ∈ End_F(E)`: `γ_K` is fixed by every coefficient conjugation because
`β_K` and `[n]` are, and `[n]` is epi.

## Main results

* `exists_hom_map_eq_of_comp_mulBy`: `γ_K` descends to `F`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti TauCeti.Isogeny WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  (W : WeierstrassCurve F) [W.IsElliptic]

/-- Let `K/F` be Galois and `n ≠ 0`. If `β ∈ End_F(E)` and an endomorphism `γK` of the base change
`E_K` satisfy `β_K = γK ∘ [n]`, then `γK` is the base change of some `γ ∈ End_F(E)`. -/
theorem exists_hom_map_eq_of_comp_mulBy (n : ℤ) (hn : n ≠ 0)
    (β : Hom W.toAffine W.toAffine)
    (γK : Hom (W.toAffine.map (algebraMap F K)) (W.toAffine.map (algebraMap F K)))
    (h : β.map (algebraMap F K) = γK.comp (n • Hom.id _)) :
    ∃ γ : Hom W.toAffine W.toAffine, γ.map (algebraMap F K) = γK := by
  classical
  rcases eq_or_ne γK 0 with rfl | hγ
  · exact ⟨0, Hom.zero_map _⟩
  obtain ⟨χ, rfl⟩ := (Hom.eq_zero_or_exists_ofIsogeny γK).resolve_left hγ
  set φ := mulByIntIsogenyOfNeZero W.toAffine hn with hφ
  have hφK : Hom.ofIsogeny (φ.map (algebraMap F K)) = n • Hom.id _ := by
    rw [← Hom.ofIsogeny_map, hφ, ofIsogeny_mulByIntIsogenyOfNeZero', Hom.map_zsmul, Hom.id_map]
  rw [← hφK, Hom.ofIsogeny_comp_ofIsogeny] at h
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [Hom.zero_map] at h
    exact Hom.ofIsogeny_ne_zero _ h.symm
  obtain ⟨β', rfl⟩ := (Hom.eq_zero_or_exists_ofIsogeny β).resolve_left hβ0
  rw [Hom.ofIsogeny_map] at h
  have hβ' : β'.map (algebraMap F K) = χ.comp (φ.map (algebraMap F K)) :=
    Hom.ofIsogeny_injective h
  have hfixed : ∀ σ : K ≃ₐ[F] K, χ.galoisConj W W σ = χ := by
    intro σ
    have h1 : (β'.map (algebraMap F K)).galoisConj W W σ = β'.map (algebraMap F K) :=
      galoisConj_map_algebraMap W W β' σ
    have h2 : (φ.map (algebraMap F K)).galoisConj W W σ = φ.map (algebraMap F K) :=
      galoisConj_map_algebraMap W W φ σ
    have h3 := galoisConj_comp W W W χ (φ.map (algebraMap F K)) σ
    have h4 : (χ.galoisConj W W σ).comp (φ.map (algebraMap F K)) =
        χ.comp (φ.map (algebraMap F K)) :=
      (congrArg (fun x => (χ.galoisConj W W σ).comp x) h2.symm).trans (h3.symm.trans
        ((congrArg (fun x => x.galoisConj W W σ) hβ'.symm).trans (h1.trans hβ')))
    exact comp_right_inj.1 h4
  obtain ⟨χ0, hχ0, -⟩ := (existsUnique_map_eq_iff_galoisFixed W W χ).2 hfixed
  exact ⟨Hom.ofIsogeny χ0, by rw [Hom.ofIsogeny_map, hχ0]⟩

end RamanujanPetersson
