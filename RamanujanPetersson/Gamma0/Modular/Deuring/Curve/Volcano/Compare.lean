module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.Basic
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.EndEmb
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.Volcano.EndData
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.OrderAlg
public import RamanujanPetersson.Modular.Deuring.Tate.Descent
public import TauCeti.Compat.E_Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Basic

/-!
# Comparing endomorphism rings along an isogeny of prime degree

Let `φ : W → W'` be an isogeny of prime degree `ℓ ≠ p` between ordinary elliptic curves over `F_q`,
with endomorphism rings `O` and `O'`, both embedded in the fraction field `K` of `O` (`O'` through
`β ↦ φ̂ β φ / ℓ`). Writing `O = ℤ + ℤω` and `O' = ℤ + ℤω'`, one has `ℓω' ∈ ℤ + ℤω` and
`ℓω ∈ ℤ + ℤω'`, and the geometric kernel of `φ` is stable under `O` iff `ω ∈ ℤ + ℤω'`.
Consequently, with `f = endIndexW W` and `f' = endIndexW W'`: if the kernel is stable, then
`f ∣ f' ∣ ℓ f`; otherwise `ℓ f' = f`.

## Main results

* `exists_intertwiner_of_stableW`: an endomorphism of `W` preserving the kernel of `φ` is
  intertwined by `φ` with an endomorphism of `W'`.
* `compare_dataW`: the bases `1, ω` and `1, ω'` and their relations in `K`.
* `endIndex_dvd_of_stableW`: `f ∣ f' ∣ ℓ f` when the kernel of `φ` is stable under `O`.
* `endIndex_eq_of_unstableW`: `ℓ f' = f` when it is not.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

open TauCeti TauCeti.Isogeny Waterhouse

section Geo

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- If an endomorphism `α` of `W` preserves the geometric kernel of an isogeny `φ : W → W'` of
prime degree `ℓ ≠ p`, then `β ∘ φ = φ ∘ α` for some endomorphism `β` of `W'`. -/
theorem exists_intertwiner_of_stableW {p : ℕ} [Fact p.Prime] [ExpChar F p] (W W' : WeierstrassCurve F)
    [W.IsElliptic] [W'.IsElliptic]
    (φ : Isogeny W.toAffine W'.toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ)
    (α : EndFW W) (hα : ∀ P ∈ geomKer φ, act α P ∈ geomKer φ) :
    ∃ β : EndFW W', β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  set Φ : Hom W.toAffine W'.toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom W'.toAffine W.toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id W.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id W'.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  have hΩ : ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 := by
    intro h
    haveI : CharP F p := (TauCeti.CompatE.expChar_prime_iff F (Fact.out : p.Prime)).1 ‹_›
    have : CharP (AlgebraicClosure F) p := charP_of_injective_algebraMap (algebraMap F _).injective p
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h
    exact hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h).symm
  have hker : ∀ P : EPts W', ℓ • P = 0 →
      endAct W' (Φ.comp (α.comp Ψ)) P = 0 := by
    intro P hP
    rw [endAct_apply, ← Hom.pointMapHom_apply]
    change act (Φ.comp (α.comp Ψ)) P = 0
    rw [RamanujanPetersson.act_comp, RamanujanPetersson.act_comp]
    have h1 : act Ψ P ∈ geomKer φ := by
      show act (Hom.ofIsogeny φ) (act Ψ P) = 0
      rw [← hΦ, ← RamanujanPetersson.act_comp, hΦΨ, RamanujanPetersson.act_nsmul, RamanujanPetersson.act_id, hP]
    have h2 := hα _ h1
    exact h2
  obtain ⟨β, hβ⟩ := exists_eq_nsmul_of_torsion_pointMap_eq_zero W' ℓ hΩ
    (Φ.comp (α.comp Ψ)) hker
  refine ⟨β, ?_⟩
  have h1 : ℓ • (β.comp Φ) = ℓ • (Φ.comp α) := by
    rw [← Hom.nsmul_comp, ← hβ, Hom.comp_assoc, Hom.comp_assoc α Ψ Φ, hΨΦ, Hom.comp_nsmul,
      Hom.comp_id, Hom.comp_nsmul]
  have h2 : ℓ • (β.comp Φ - Φ.comp α) = 0 := by rw [smul_sub, h1, sub_self]
  exact sub_eq_zero.1 (RamanujanPetersson.eq_zero_of_nsmul_eq_zero hℓ.ne_zero h2)

end Geo

section GF

variable (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 1 ≤ n)
  [DecidableEq (AlgebraicClosure (GaloisField p n))] [ExpChar (GaloisField p n) p]

include hn in
/-- For an isogeny `φ : W → W'` of prime degree `ℓ ≠ p` between ordinary curves over `F_{pⁿ}`,
there are `ω`, `ω'` in the fraction field `K` of `OrdinaryEnd hW`, integral over `ℤ` and each
linearly independent of `1` over `ℤ`, and integers with `|c| = endIndexW W`, `|c'| = endIndexW W'`,
`a + c ω = a' + c' ω'`, `ℓ ω' = u₁ + v₁ ω` and `ℓ ω = u₂ + v₂ ω'`, such that the geometric kernel
of `φ` is stable under every endomorphism of `W` iff `ω = u₃ + v₃ ω'` for some integers `u₃`,
`v₃`. -/
theorem compare_dataW (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p) (hWy : W'.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) :
    ∃ (ω ω' : FractionRing (OrdinaryEnd hW)) (a c a' c' u1 v1 u2 v2 : ℤ),
      c.natAbs = endIndexW W ∧ c'.natAbs = endIndexW W' ∧
      (∀ A B : ℤ, (A : FractionRing (OrdinaryEnd hW)) + B * ω = 0 → A = 0 ∧ B = 0) ∧
      (∀ A B : ℤ, (A : FractionRing (OrdinaryEnd hW)) + B * ω' = 0 → A = 0 ∧ B = 0) ∧
      @IsIntegral ℤ (FractionRing (OrdinaryEnd hW)) _ _ (Ring.toIntAlgebra _) ω ∧
      @IsIntegral ℤ (FractionRing (OrdinaryEnd hW)) _ _ (Ring.toIntAlgebra _) ω' ∧
      (a : FractionRing (OrdinaryEnd hW)) + c * ω = a' + c' * ω' ∧
      (ℓ : FractionRing (OrdinaryEnd hW)) * ω' = u1 + v1 * ω ∧
      (ℓ : FractionRing (OrdinaryEnd hW)) * ω = u2 + v2 * ω' ∧
      (EndStableW W (geomKer φ) ↔ ∃ u3 v3 : ℤ, ω = u3 + v3 * ω') := by
  classical
  obtain ⟨ι, hιinj, hιf, hιfrob⟩ := exists_endEmbedding_volc W W' hW φ
  obtain ⟨a, c, s, m, ω0, hb, hω0, hπ0, hc⟩ := exists_endDataW p n hn W hW
  obtain ⟨a', c', s', m', ω0', hb', hω0', hπ0', hc'⟩ := exists_endDataW p n hn W' hWy
  set K := FractionRing (OrdinaryEnd hW) with hK
  set e : OrdinaryEnd hW →+* K := algebraMap (OrdinaryEnd hW) K with he
  set εx := OrdinaryEnd.ringEquiv hW with hεx
  set εy := OrdinaryEnd.ringEquiv hWy with hεy
  have heinj : Function.Injective e := IsFractionRing.injective (OrdinaryEnd hW) K
  set J : OrdinaryEnd hWy →+* K := ι.comp εy.toRingHom with hJ
  have hJinj : Function.Injective J := hιinj.comp εy.injective
  have hcX : ∀ u v : ℤ, e (coordMap ω0 (u, v)) = (u : K) + v * e ω0 := by
    intro u v; simp [coordMap]
  have hcY : ∀ u v : ℤ, J (coordMap ω0' (u, v)) = (u : K) + v * J ω0' := by
    intro u v; simp [coordMap]
  have hindX : ∀ A B : ℤ, (A : K) + B * e ω0 = 0 → A = 0 ∧ B = 0 := by
    intro A B h
    have : coordMap ω0 (A, B) = coordMap ω0 (0, 0) := by
      apply heinj
      rw [hcX, hcX]; simpa using h
    have := hb.1 this
    simpa using this
  have hindY : ∀ A B : ℤ, (A : K) + B * J ω0' = 0 → A = 0 ∧ B = 0 := by
    intro A B h
    have : coordMap ω0' (A, B) = coordMap ω0' (0, 0) := by
      apply hJinj
      rw [hcY, hcY]; simpa using h
    have := hb'.1 this
    simpa using this
  have hπ : (a : K) + c * e ω0 = a' + c' * J ω0' := by
    have h1 : e (εx.symm (frobEnd_volc W)) = (a : K) + c * e ω0 := by
      rw [hπ0]; simp only [map_add, map_mul, map_intCast]
    have h2 : ι (frobEnd_volc W') = (a' : K) + c' * J ω0' := by
      have : ι (frobEnd_volc W') = J (εy.symm (frobEnd_volc W')) := by
        show ι (frobEnd_volc W') = ι (εy (εy.symm (frobEnd_volc W')))
        rw [εy.apply_symm_apply]
      rw [this, hπ0']; simp only [map_add, map_mul, map_intCast]
    have hfr : ι (frobEnd_volc W') = e (εx.symm (frobEnd_volc W)) := hιfrob
    rw [← h1, ← hfr, h2]
  set Φ : Hom W.toAffine W'.toAffine := Hom.ofIsogeny φ with hΦ
  set Ψ : Hom W'.toAffine W.toAffine := Hom.ofIsogeny φ.dual with hΨ
  have hΨΦ : Ψ.comp Φ = ℓ • Hom.id W.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_dual_comp_ofIsogeny, hφ]
  have hΦΨ : Φ.comp Ψ = ℓ • Hom.id W'.toAffine := by
    rw [hΨ, hΦ, ofIsogeny_comp_ofIsogeny_dual, hφ]
  have hℓ0 : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hιf' : ∀ β, e (εx.symm (Ψ.comp (β.comp Φ))) = (ℓ : K) * ι β := by
    intro β; rw [hιf β, hφ]
  have hcoY : ∀ β : EndFW W', ∃ u v : ℤ, ι β = (u : K) + v * J ω0' := by
    intro β
    obtain ⟨⟨u, v⟩, hz⟩ := hb'.2 (εy.symm β)
    refine ⟨u, v, ?_⟩
    have : ι β = J (εy.symm β) := by
      show ι β = ι (εy (εy.symm β))
      rw [εy.apply_symm_apply]
    rw [this, ← hz, hcY]
  have hcoX : ∀ z : OrdinaryEnd hW, ∃ u v : ℤ, e z = (u : K) + v * e ω0 := by
    intro z
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 z
    exact ⟨u, v, by rw [← hz, hcX]⟩
  obtain ⟨u1, v1, h1⟩ : ∃ u1 v1 : ℤ, (ℓ : K) * J ω0' = u1 + v1 * e ω0 := by
    obtain ⟨u, v, h⟩ := hcoX (εx.symm (Ψ.comp ((εy ω0').comp Φ)))
    refine ⟨u, v, ?_⟩
    rw [← h, hιf']
    rfl
  have hα0 : εx.symm (εx ω0) = ω0 := by simp
  obtain ⟨u2, v2, h2⟩ : ∃ u2 v2 : ℤ, (ℓ : K) * e ω0 = u2 + v2 * J ω0' := by
    set β1 : EndFW W' := Φ.comp ((εx ω0).comp Ψ) with hβ1
    have hT : Ψ.comp (β1.comp Φ) = (ℓ * ℓ) • (εx ω0) := by
      simp only [hβ1, Hom.comp_assoc]
      rw [← Hom.comp_assoc Ψ Φ, hΨΦ, Hom.nsmul_comp, Hom.comp_nsmul, Hom.id_comp, Hom.comp_id,
        smul_smul]
    have h3 : (ℓ : K) * ι β1 = (ℓ : K) * ((ℓ : K) * e ω0) := by
      rw [← hιf' β1, hT]
      rw [map_nsmul, map_nsmul, hα0, nsmul_eq_mul]
      push_cast; ring
    obtain ⟨u, v, h⟩ := hcoY β1
    refine ⟨u, v, ?_⟩
    rw [← h]
    exact (mul_left_cancel₀ hℓ0 h3).symm
  have hintX : @IsIntegral ℤ K _ _ (Ring.toIntAlgebra _) (e ω0) := by
    letI : Algebra ℤ K := Ring.toIntAlgebra _
    exact ((Algebra.IsIntegral.of_finite ℤ (OrdinaryEnd hW)).isIntegral ω0).map e.toIntAlgHom
  have hintY : @IsIntegral ℤ K _ _ (Ring.toIntAlgebra _) (J ω0') := by
    letI : Algebra ℤ K := Ring.toIntAlgebra _
    exact ((Algebra.IsIntegral.of_finite ℤ (OrdinaryEnd hWy)).isIntegral ω0').map J.toIntAlgHom
  refine ⟨e ω0, J ω0', a, c, a', c', u1, v1, u2, v2, hc, hc', hindX, hindY, hintX, hintY, hπ, h1, h2,
    ?_, ?_⟩
  · intro hst
    obtain ⟨β2, hβ2⟩ := exists_intertwiner_of_stableW (p := p) W W' φ ℓ hℓ hℓp hφ (εx ω0)
      (fun P hP => hst _ P hP)
    have hT : Ψ.comp (β2.comp Φ) = ℓ • (εx ω0) := by
      rw [hβ2, ← Hom.comp_assoc, hΨΦ, Hom.nsmul_comp, Hom.id_comp]
    have h3 : (ℓ : K) * ι β2 = (ℓ : K) * e ω0 := by
      rw [← hιf' β2, hT, map_nsmul, hα0, nsmul_eq_mul, map_mul, map_natCast]
    obtain ⟨u, v, h⟩ := hcoY β2
    exact ⟨u, v, by rw [← h]; exact (mul_left_cancel₀ hℓ0 h3).symm⟩
  · rintro ⟨u3, v3, h3⟩ α P hP
    set β3 : EndFW W' := εy (coordMap ω0' (u3, v3)) with hβ3
    have hιβ3 : ι β3 = e ω0 := by
      have : ι β3 = J (coordMap ω0' (u3, v3)) := rfl
      rw [this, hcY, h3]
    have hT : Ψ.comp (β3.comp Φ) = ℓ • (εx ω0) := by
      apply εx.symm.injective
      apply heinj
      rw [hιf' β3, hιβ3, map_nsmul, hα0, nsmul_eq_mul, map_mul, map_natCast]
    have hX : β3.comp Φ = Φ.comp (εx ω0) := by
      have h4 : Φ.comp (Ψ.comp (β3.comp Φ)) = Φ.comp (ℓ • (εx ω0)) := by rw [hT]
      rw [← Hom.comp_assoc, hΦΨ, Hom.nsmul_comp, Hom.id_comp, Hom.comp_nsmul] at h4
      have h5 : ℓ • (β3.comp Φ - Φ.comp (εx ω0)) = 0 := by
        rw [smul_sub, h4, sub_self]
      exact sub_eq_zero.1 (RamanujanPetersson.eq_zero_of_nsmul_eq_zero hℓ.ne_zero h5)
    obtain ⟨⟨u, v⟩, hz⟩ := hb.2 (εx.symm α)
    have hid : εx.symm (Hom.id W.toAffine) = 1 := by
      rw [← Hom.one_def]; exact map_one _
    have hα : α = u • Hom.id W.toAffine + v • εx ω0 := by
      apply εx.symm.injective
      rw [map_add, map_zsmul, map_zsmul, hid, hα0, ← hz]
      simp [coordMap]
    have hcomm : Φ.comp α = (u • Hom.id W'.toAffine + v • β3).comp Φ := by
      rw [hα, Hom.comp_add, Hom.comp_zsmul, Hom.comp_zsmul, Hom.comp_id, Hom.add_comp,
        Hom.zsmul_comp, Hom.zsmul_comp, Hom.id_comp, hX]
    have hPker : act Φ P = 0 := by
      have := hP
      simpa [geomKer, hΦ] using this
    show act α P ∈ geomKer φ
    have : act Φ (act α P) = 0 := by
      rw [← RamanujanPetersson.act_comp, hcomm, RamanujanPetersson.act_comp, hPker, map_zero]
    simpa [geomKer, hΦ] using this

/-- A curve isogenous to an ordinary elliptic curve over `F_{pⁿ}` is ordinary. -/
theorem isOrdinary_of_isogenyW (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) :
    W'.IsOrdinary p := by
  rw [WeierstrassCurve.isOrdinary_iff_not_dvd_frobeniusTrace] at hW ⊢
  rw [← traceFrob_eq_frobeniusTrace] at hW ⊢
  rwa [traceFrob_eq_of_isogeny_volc W W' φ]

include hn in
/-- Let `φ : W → W'` be an isogeny of prime degree `ℓ ≠ p` over `F_{pⁿ}`, with `W` ordinary and the
geometric kernel of `φ` stable under every endomorphism of `W`. Then `endIndexW W ∣ endIndexW W'`
and `endIndexW W' ∣ ℓ * endIndexW W`. -/
theorem endIndex_dvd_of_stableW (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) (hstab : EndStableW W (geomKer φ)) :
    endIndexW W ∣ endIndexW W' ∧ endIndexW W' ∣ ℓ * endIndexW W := by
  have hWy := isOrdinary_of_isogenyW p n W W' hW φ
  obtain ⟨ω, ω', a, c, a', c', u1, v1, u2, v2, hc, hc', hind, hind', hint, hint', hπ, h1, h2, hiff⟩ :=
    compare_dataW p n hn W W' hW hWy φ ℓ hℓ hℓp hφ
  rw [← hc, ← hc']
  exact order_conductors_of_mem hℓ hind hind' hπ h1 h2 (hiff.1 hstab)

include hn in
/-- Let `φ : W → W'` be an isogeny of prime degree `ℓ ≠ p` over `F_{pⁿ}`, with `W` ordinary. If the
geometric kernel of `φ` is not stable under every endomorphism of `W`, then
`ℓ * endIndexW W' = endIndexW W`. -/
theorem endIndex_eq_of_unstableW (W W' : WeierstrassCurve (GaloisField p n))
    [W.IsElliptic] [W'.IsElliptic]
    (hW : W.IsOrdinary p)
    (φ : Isogeny W.toAffine W'.toAffine) (ℓ : ℕ) (hℓ : ℓ.Prime)
    (hℓp : ℓ ≠ p) (hφ : φ.degree = ℓ) (hns : ¬ EndStableW W (geomKer φ)) :
    ℓ * endIndexW W' = endIndexW W := by
  have hWy := isOrdinary_of_isogenyW p n W W' hW φ
  obtain ⟨ω, ω', a, c, a', c', u1, v1, u2, v2, hc, hc', hind, hind', hint, hint', hπ, h1, h2, hiff⟩ :=
    compare_dataW p n hn W W' hW hWy φ ℓ hℓ hℓp hφ
  rw [← hc, ← hc']
  exact order_conductors_of_not_mem hℓ hint hint' hind hind' hπ h1 h2 (fun h => hns (hiff.2 h))

end GF

end RamanujanPeterssonGeneral
