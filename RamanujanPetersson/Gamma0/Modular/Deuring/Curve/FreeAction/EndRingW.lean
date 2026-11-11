module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DefsW
public import RamanujanPetersson.Gamma0.Modular.Deuring.Defs
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.EndEmbW
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Fact
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DegPolyW
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.OrderAlg
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.TorsionW
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition

/-!
# The quotient by `W[𝔞]` has the same endomorphism ring

Let `W` be an ordinary elliptic curve over a finite field `F` of characteristic `p`,
`O = End_F(W)`, and `φ : W → W'` an isogeny of degree prime to `p` whose geometric kernel is `W[𝔞]`
for an ideal `𝔞` of `O`.

* Every `α ∈ O` has an intertwiner `β ∈ End(W')`, `β φ = φ α`: if `deg α` is prime to `p`, `α`
  preserves `W[𝔞] = ker φ`, so `φ α` factors through `φ`; in general some `α + k + lπ` with
  `k, l ∈ {0, 1}` has degree prime to `p`, and `π` commutes with `φ`.
* An endomorphism of `W` that kills the geometric kernel of `φ` factors through `φ`.
* If `𝔞` is invertible of norm prime to `p`, every `β ∈ End(W')` is an intertwiner: cancelling `𝔞`
  gives `φ̂ β φ ∈ (deg φ) O`, and `β φ = φ α` with `(deg φ) α = φ̂ β φ`.

Hence `α ↦ β` is a ring isomorphism `O ≅ End(W')` sending the Frobenius endomorphism of `W` to that
of `W'`, and the indices of `ℤ[π]` in the two endomorphism rings agree.

## Main results

* `exists_intertwinerW`: every endomorphism of `W` has an intertwiner on `W'`.
* `exists_comp_of_killsW`: an endomorphism killing the kernel of `φ` factors through `φ`.
* `exists_intertwiner_of_endW`: every endomorphism of `W'` is an intertwiner.
* `endIndex_quotientW`: `endIndexW W' = endIndexW W`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson TauCeti Waterhouse
open TauCeti.Isogeny (Hom)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- `ℤ`-torsion-freeness of `Hom`: `n • u = n • v` with `n ≠ 0` forces `u = v`. -/
theorem zsmul_cancel {W₁ W₂ : WeierstrassCurve.Affine F} [W₁.IsElliptic] [W₂.IsElliptic]
    {n : ℤ} (hn : n ≠ 0) {u v : Hom W₁ W₂} (h : n • u = n • v) : u = v := by
  have h1 : n • (u - v) = 0 := by rw [smul_sub, h, sub_self]
  have h2 := QuadraticMap.map_smul (Hom.degreeForm W₁ W₂) n (u - v)
  rw [h1] at h2
  simp only [map_zero, Hom.degreeForm_apply, smul_eq_mul] at h2
  have h3 : ((u - v).degree : ℤ) = 0 := by
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact absurd (mul_self_eq_zero.1 h) hn
    · exact h
  have h4 : (u - v).degree = 0 := by exact_mod_cast h3
  exact sub_eq_zero.mp ((Hom.degree_eq_zero_iff _).1 h4)

private theorem not_dvd_one_free : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.le_of_dvd (by norm_num) h
  have := (Fact.out : p.Prime).two_le
  omega

section Intertwine

variable (W W' : WeierstrassCurve F) [W.IsElliptic] [W'.IsElliptic]
  (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
  (φ : Isogeny (W).toAffine (W').toAffine)
  (hker : geomKer φ = torsionIdealW W hW 𝔞) (hcop : Nat.Coprime φ.degree p)

include hker hcop

/-- If `α` is an endomorphism of `W` of degree prime to `p`, there is an endomorphism `β` of `W'`
with `β ∘ φ = φ ∘ α`. -/
theorem exists_intertwiner_sepW (α : Hom (W).toAffine (W).toAffine)
    (hα : Nat.Coprime α.degree p) :
    ∃ β : Hom (W').toAffine (W').toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  haveI := charP_of_expChar (F := F) (p := p)
  have hz : α ≠ 0 := by
    rintro rfl
    rw [Hom.degree_zero, Nat.coprime_zero_left] at hα
    exact (Fact.out : p.Prime).one_lt.ne' hα
  set α' := Hom.toIsogeny hz with hα'
  have hαα : Hom.ofIsogeny α' = α := Hom.ofIsogeny_toIsogeny hz
  have hdeg : Nat.Coprime (φ.comp α').degree p := by
    rw [Isogeny.degree_comp]
    refine Nat.Coprime.mul_left hcop ?_
    rw [← Hom.degree_ofIsogeny, hαα]; exact hα
  have hle : geomKer φ ≤ geomKer (φ.comp α') := by
    intro P hP
    have hP' : act α P ∈ geomKer φ := by
      rw [hker] at hP ⊢; exact act_mem_torsionIdealW W hW 𝔞 α hP
    show act (Hom.ofIsogeny (φ.comp α')) P = 0
    rw [act_ofIsogeny_comp, hαα]
    exact hP'
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ (φ.comp α') hcop hdeg hle
  refine ⟨Hom.ofIsogeny θ, ?_⟩
  rw [Hom.ofIsogeny_comp_ofIsogeny, hθ, ← Hom.ofIsogeny_comp_ofIsogeny, hαα]

/-- The Frobenius endomorphisms intertwine `φ`: `frobEndW W' ∘ φ = φ ∘ frobEndW W`. -/
theorem frob_comp_isogenyW :
    (frobEndW W').comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp (frobEndW W) := by
  unfold frobEndW
  rw [Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny, Isogeny.frobeniusIsogeny_comp]

/-- Every endomorphism `α` of `W` has an endomorphism `β` of `W'` with `β ∘ φ = φ ∘ α`. -/
theorem exists_intertwinerW
    (α : Hom (W).toAffine (W).toAffine) :
    ∃ β : Hom (W').toAffine (W').toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  obtain ⟨k, l, -, -, hk⟩ := exists_degree_translateW (p := p) W hW α 1 not_dvd_one_free
  set f := α + (((k : ℤ) * 1)) • (1 : Hom (W).toAffine (W).toAffine) +
    (((l : ℤ) * 1)) • frobEndW W with hf
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  obtain ⟨βf, hβf⟩ := exists_intertwiner_sepW W W' hW 𝔞 φ hker hcop f hcf
  refine ⟨βf - (((k : ℤ) * 1)) • (1 : Hom (W').toAffine (W').toAffine) -
    (((l : ℤ) * 1)) • frobEndW W', ?_⟩
  have hφf : (Hom.ofIsogeny φ).comp f = (Hom.ofIsogeny φ).comp α +
      ((k : ℤ) * 1) • Hom.ofIsogeny φ + ((l : ℤ) * 1) • (Hom.ofIsogeny φ).comp (frobEndW W) := by
    rw [hf, Hom.comp_add, Hom.comp_add, Hom.comp_zsmul, Hom.comp_zsmul, Hom.one_def, Hom.comp_id]
  rw [Hom.sub_comp, Hom.sub_comp, Hom.zsmul_comp, Hom.zsmul_comp, hβf, hφf,
    frob_comp_isogenyW W W' hW 𝔞 φ hker hcop, Hom.one_def, Hom.id_comp]
  abel

/-- An endomorphism `a` of `W` that kills the geometric kernel of `φ` is `χ ∘ φ` for some
homomorphism `χ : W' → W`. -/
theorem exists_comp_of_killsW
    (a : Hom (W).toAffine (W).toAffine)
    (ha : ∀ P ∈ geomKer φ, act a P = 0) :
    ∃ χ : Hom (W').toAffine (W).toAffine,
      a = χ.comp (Hom.ofIsogeny φ) := by
  haveI := charP_of_expChar (F := F) (p := p)
  set N : ℤ := (φ.degree : ℤ) with hN
  have hpN : ¬ (p : ℤ) ∣ N := by
    intro h
    have h' : p ∣ φ.degree := Int.natCast_dvd_natCast.mp (by simpa [hN] using h)
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hcop) h'
    exact (Fact.out : p.Prime).one_lt.ne' this
  obtain ⟨k, l, -, -, hk⟩ := exists_degree_translateW (p := p) W hW a N hpN
  set f := a + (((k : ℤ) * N)) • (1 : Hom (W).toAffine (W).toAffine) +
    (((l : ℤ) * N)) • frobEndW W with hf
  have hN1 : (N • (1 : Hom (W).toAffine (W).toAffine)) =
      (Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ) := by
    rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hN, natCast_zsmul, Hom.one_def]
  have hkN : (((k : ℤ) * N)) • (1 : Hom (W).toAffine (W).toAffine) +
      (((l : ℤ) * N)) • frobEndW W =
      (((k : ℤ) • (Hom.ofIsogeny φ).dual) +
        (l : ℤ) • ((Hom.ofIsogeny φ).dual.comp (frobEndW W'))).comp (Hom.ofIsogeny φ) := by
    rw [Hom.add_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_assoc, frob_comp_isogenyW W W' hW 𝔞 φ hker hcop,
      ← Hom.comp_assoc, mul_smul, mul_smul, hN1]
    rw [← hN1, Hom.zsmul_comp, Hom.one_def, Hom.id_comp]
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  have hz : f ≠ 0 := by
    rintro h0
    rw [h0, Hom.degree_zero, Nat.coprime_zero_left] at hcf
    exact (Fact.out : p.Prime).one_lt.ne' hcf
  set f' := Hom.toIsogeny hz
  have hff : Hom.ofIsogeny f' = f := Hom.ofIsogeny_toIsogeny hz
  have hle : geomKer φ ≤ geomKer f' := by
    intro P hP
    show act (Hom.ofIsogeny f') P = 0
    have h0 : act (Hom.ofIsogeny φ) P = 0 := hP
    have h1 : act (((k : ℤ) * N) • (1 : Hom (W).toAffine (W).toAffine) +
        (((l : ℤ) * N)) • frobEndW W) P = 0 := by
      rw [hkN, act_comp, h0, map_zero]
    rw [hff, hf, add_assoc, act_add, ha P hP, zero_add, h1]
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ f' hcop (by
    rw [← Hom.degree_ofIsogeny, hff]; exact hcf) hle
  refine ⟨Hom.ofIsogeny θ - (((k : ℤ) • (Hom.ofIsogeny φ).dual) +
        (l : ℤ) • ((Hom.ofIsogeny φ).dual.comp (frobEndW W'))), ?_⟩
  rw [Hom.sub_comp, Hom.ofIsogeny_comp_ofIsogeny, hθ, hff, ← hkN, hf]
  abel

/-- If `𝔞` is invertible and of norm prime to `p`, then for every endomorphism `β` of `W'` there is
an endomorphism `α` of `W` with `β ∘ φ = φ ∘ α`. -/
theorem exists_intertwiner_of_endW 
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
      (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (β : Hom (W').toAffine (W').toAffine) :
    ∃ α : Hom (W).toAffine (W).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  set e := OrdinaryEnd.ringEquiv hW with he
  set φ' := Hom.ofIsogeny φ with hφ'
  set N : ℕ := φ.degree with hN
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  set D : Hom (W).toAffine (W).toAffine :=
    φ'.dual.comp (β.comp φ') with hD
  have hφφd : φ'.comp φ'.dual = (N : ℤ) • Hom.id (W').toAffine := by
    rw [Hom.comp_dual_self, hφ', Hom.degree_ofIsogeny, hN, natCast_zsmul]
  have hann : ∀ s : OrdinaryEnd hW, s ∈ 𝔞 →
      ∃ χ : Hom (W').toAffine (W).toAffine, e s = χ.comp φ' := by
    intro s hs
    have h1 : s ∈ annOfW W hW (torsionIdealW W hW 𝔞) := by
      rw [annOf_torsionIdealW W hW 𝔞 h𝔞 hc𝔞]; exact hs
    rw [← hker] at h1
    exact exists_comp_of_killsW W W' hW 𝔞 φ hker hcop (e s) (fun P hP => h1 P hP)
  have hmem : ∀ χ : Hom (W').toAffine (W).toAffine,
      e.symm (χ.comp φ') ∈ 𝔞 := by
    intro χ
    rw [← annOf_torsionIdealW W hW 𝔞 h𝔞 hc𝔞, ← hker]
    intro P hP
    show act (e (e.symm (χ.comp φ'))) P = 0
    rw [RingEquiv.apply_symm_apply, act_comp]
    have h0 : act φ' P = 0 := hP
    rw [h0, map_zero]
  have hle : Ideal.span {e.symm D} * 𝔞 ≤ Ideal.span {(N : OrdinaryEnd hW)} * 𝔞 := by
    rw [Ideal.span_singleton_mul_le_iff]
    intro s hs
    obtain ⟨χ, hχ⟩ := hann s hs
    have key : s * e.symm D = (N : OrdinaryEnd hW) * e.symm ((χ.comp β).comp φ') := by
      apply e.injective
      rw [map_mul, map_mul, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hχ,
        map_natCast, Hom.mul_def, hD, Hom.comp_assoc, ← Hom.comp_assoc φ', hφφd, Hom.zsmul_comp,
        Hom.id_comp, Hom.comp_zsmul, ← Hom.comp_assoc χ, ← nsmul_eq_mul, natCast_zsmul]
    rw [mul_comm (e.symm D) s, key]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (hmem _)
  obtain ⟨α₀, hα₀⟩ := dvd_of_span_mul_le 𝔞 h𝔞 _ _ hle
  refine ⟨e α₀, ?_⟩
  refine zsmul_cancel hN0 ?_
  have hD2 : D = (N : ℤ) • e α₀ := by
    have := congrArg e hα₀
    rw [RingEquiv.apply_symm_apply, map_mul, map_natCast] at this
    rw [this, ← nsmul_eq_mul, natCast_zsmul]
  have hφD : φ'.comp D = (N : ℤ) • β.comp φ' := by
    rw [hD, ← Hom.comp_assoc, hφφd, Hom.zsmul_comp, Hom.id_comp]
  calc (N : ℤ) • β.comp φ' = φ'.comp D := hφD.symm
    _ = φ'.comp ((N : ℤ) • e α₀) := by rw [hD2]
    _ = (N : ℤ) • φ'.comp (e α₀) := Hom.comp_zsmul _ _ _

end Intertwine

/-- If `W` is ordinary and `φ : W → W'` has degree prime to `p` and geometric kernel `W[𝔞]` for an
invertible ideal `𝔞` of `OrdinaryEnd hW` of norm prime to `p`, then
`endIndexW W' = endIndexW W`. -/
theorem endIndex_quotientW (W W' : WeierstrassCurve F)
    [(W).IsElliptic] [(W').IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (φ : Isogeny (W).toAffine (W').toAffine)
    (hker : geomKer φ = torsionIdealW W hW 𝔞) (hcop : Nat.Coprime φ.degree p) :
    endIndexW W' = endIndexW W := by
  classical
  set φ' := Hom.ofIsogeny φ with hφ'
  have huniq : ∀ β₁ β₂ : Hom (W').toAffine (W').toAffine,
      β₁.comp φ' = β₂.comp φ' → β₁ = β₂ := by
    intro β₁ β₂ hh
    have : (β₁ - β₂).comp φ' = 0 := by rw [Hom.sub_comp, hh, sub_self]
    rcases Hom.comp_eq_zero_iff.1 this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (Hom.ofIsogeny_ne_zero φ)
  choose c hc using exists_intertwinerW W W' hW 𝔞 φ hker hcop
  let cH : Hom W.toAffine W.toAffine →+* Hom W'.toAffine W'.toAffine :=
    { toFun := c
      map_one' := huniq _ _ (by rw [hc, Hom.one_def, Hom.one_def, Hom.id_comp, Hom.comp_id])
      map_mul' := fun a b => huniq _ _ (by
        rw [hc, Hom.mul_def, Hom.mul_def, Hom.comp_assoc (c a) (c b) φ', hc b,
          ← Hom.comp_assoc (c a) φ' b, hc a, Hom.comp_assoc φ' a b])
      map_zero' := huniq _ _ (by rw [hc, Hom.comp_zero, Hom.zero_comp])
      map_add' := fun a b => huniq _ _ (by
        rw [hc, Hom.add_comp, hc, hc, Hom.comp_add]) }
  have hcH : ∀ a, cH a = c a := fun a => rfl
  have hbij : Function.Bijective cH := by
    constructor
    · intro a b hab
      have : (c a).comp φ' = (c b).comp φ' := by rw [show c a = c b from hab]
      rw [hc, hc] at this
      have h0 : φ'.comp (a - b) = 0 := by rw [Hom.comp_sub, this, sub_self]
      rcases Hom.comp_eq_zero_iff.1 h0 with h1 | h1
      · exact absurd h1 (Hom.ofIsogeny_ne_zero φ)
      · exact sub_eq_zero.mp h1
    · intro β
      obtain ⟨a, ha⟩ := exists_intertwiner_of_endW W W' hW 𝔞 φ hker hcop h hc𝔞 β
      exact ⟨a, huniq _ _ (by rw [hcH, hc, ha])⟩
  have hfrob : cH (frobEndW W) = frobEndW W' := by
    refine huniq _ _ ?_
    show (c (frobEndW W)).comp φ' = _
    rw [hc, hφ']
    exact (frob_comp_isogenyW W W' hW 𝔞 φ hker hcop).symm
  have hx : endIndexW W = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEndW W} : Set (Hom W.toAffine W.toAffine)))).toAddSubgroup.index := by
    unfold endIndexW; rw [dite_eq_left (inferInstance : (W).IsElliptic)]; rfl
  have hy' : endIndexW W' = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEndW W'} : Set (Hom W'.toAffine W'.toAffine)))).toAddSubgroup.index := by
    unfold endIndexW; rw [dite_eq_left (inferInstance : (W').IsElliptic)]; rfl
  rw [hx, hy']
  let eqv : Hom W.toAffine W.toAffine ≃+* Hom W'.toAffine W'.toAffine := RingEquiv.ofBijective cH hbij
  have hfrob' : eqv (frobEndW W) = frobEndW W' := hfrob
  have := index_adjoin_ringEquiv eqv (frobEndW W)
  rw [hfrob'] at this
  exact this

end RamanujanPeterssonGeneral
