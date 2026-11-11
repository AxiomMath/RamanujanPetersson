module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.EndEmb
public import RamanujanPetersson.Modular.Deuring.Bridge.EndIndex
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Fact
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.DegPoly
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.OrderAlg
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition

/-!
# The quotient of `E_x` by `E_x[𝔞]` has the index of `E_x`, for `a_E² < 4q`

Let `E_x = shortW x.1 x.2` be an elliptic curve over a finite field `F` of characteristic `p ≥ 5`
with `a_{E_x}² < 4q`, `q = #F`, `O = End_F(E_x)`, `𝔞` an invertible ideal of `O` with `#(O/𝔞)`
prime to `p`, and `φ : E_x → E_y` an isogeny of degree prime to `p` with `geomKer φ = E_x[𝔞]`. For
every `α ∈ O` there is `β ∈ End_F(E_y)` with `β φ = φ α`, and every `β ∈ End_F(E_y)` arises in this
way; `α ↦ β` is a ring isomorphism `O ≅ End_F(E_y)` sending the Frobenius of `E_x` to that of
`E_y`, so `E_x` and `E_y` have the same index `[End_F : ℤ[π]]`.

## Main results

* `FSS.exists_intertwiner`: every `α ∈ End_F(E_x)` has `β ∈ End_F(E_y)` with `β φ = φ α`.
* `FSS.exists_comp_of_kills`: an endomorphism of `E_x` that kills `geomKer φ` factors through `φ`.
* `FSS.exists_intertwiner_of_end`: every `β ∈ End_F(E_y)` has `α ∈ End_F(E_x)` with `β φ = φ α`.
* `FSS.endIndex_quotient`: `endIndex y = endIndex x`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace FSS

open TauCeti Waterhouse
open TauCeti.Isogeny (Hom)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
/-- `Hom(W₁, W₂)` is `ℤ`-torsion-free: `n • u = n • v` with `n ≠ 0` forces `u = v`. -/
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

section Intertwine

variable (x y : F × F) [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
  (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
  (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine)
  (hker : geomKer φ = torsionIdeal x hW 𝔞) (hcop : Nat.Coprime φ.degree p)

include hker hcop

omit [DecidableEq F] in
/-- For `a_{E_x}² < 4q`, an ideal `𝔞` of `O = SSEnd x hW` and an isogeny `φ : E_x → E_y` of degree
prime to `p` with `geomKer φ = E_x[𝔞]`, every `α ∈ End_F(E_x)` of degree prime to `p` has
`β ∈ End_F(E_y)` with `β ∘ φ = φ ∘ α`. -/
theorem exists_intertwiner_sep (α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    (hα : Nat.Coprime α.degree p) :
    ∃ β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  classical
  have := charP_of_expChar (F := F) (p := p)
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
      rw [hker] at hP ⊢; exact act_mem_torsionIdeal x hW 𝔞 α hP
    change act (Hom.ofIsogeny (φ.comp α')) P = 0
    rw [act_ofIsogeny_comp, hαα]
    exact hP'
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ (φ.comp α') hcop hdeg hle
  refine ⟨Hom.ofIsogeny θ, ?_⟩
  rw [Hom.ofIsogeny_comp_ofIsogeny, hθ, ← Hom.ofIsogeny_comp_ofIsogeny, hαα]

omit [DecidableEq F] in
/-- For `a_{E_x}² < 4q`, an ideal `𝔞` of `O = SSEnd x hW`, `p ≥ 5` and an isogeny `φ : E_x → E_y`
of degree prime to `p` with `geomKer φ = E_x[𝔞]`, every `α ∈ End_F(E_x)` has `β ∈ End_F(E_y)` with
`β ∘ φ = φ ∘ α`. -/
theorem exists_intertwiner (hp5 : 5 ≤ p)
    (α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) :
    ∃ β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  classical
  obtain ⟨k, -, hk⟩ := exists_degree_translate (p := p) hp5 α 1 (by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    omega)
  set f := α + (((k : ℤ) * 1)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    with hf
  have hcf : Nat.Coprime f.degree p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_)
    intro h
    exact hk (by exact_mod_cast h)
  obtain ⟨βf, hβf⟩ := exists_intertwiner_sep x y hW 𝔞 φ hker hcop f hcf
  refine ⟨βf - (((k : ℤ) * 1)) • (1 : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine), ?_⟩
  have hα : α = f - (((k : ℤ) * 1)) •
      (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) := by
    rw [hf, add_sub_cancel_right]
  rw [Hom.sub_comp, Hom.zsmul_comp, hβf, hα, Hom.comp_sub, Hom.comp_zsmul, Hom.one_def,
    Hom.one_def, Hom.id_comp, Hom.comp_id]

omit [DecidableEq F] in
/-- For `a_{E_x}² < 4q`, an ideal `𝔞` of `O = SSEnd x hW`, `p ≥ 5` and an isogeny `φ : E_x → E_y`
of degree prime to `p` with `geomKer φ = E_x[𝔞]`, every endomorphism `a` of `E_x` that kills
`geomKer φ` is `χ ∘ φ` for some `χ ∈ Hom(E_y, E_x)`. -/
theorem exists_comp_of_kills (hp5 : 5 ≤ p)
    (a : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    (ha : ∀ P ∈ geomKer φ, act a P = 0) :
    ∃ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine,
      a = χ.comp (Hom.ofIsogeny φ) := by
  classical
  have := charP_of_expChar (F := F) (p := p)
  set N : ℤ := (φ.degree : ℤ) with hN
  have hpN : ¬ (p : ℤ) ∣ N := by
    intro h
    have h' : p ∣ φ.degree := Int.natCast_dvd_natCast.mp (by simpa [hN] using h)
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hcop) h'
    exact (Fact.out : p.Prime).one_lt.ne' this
  obtain ⟨k, -, hk⟩ := exists_degree_translate (p := p) hp5 a N hpN
  set f := a + (((k : ℤ) * N)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)
    with hf
  have hN1 : (N • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) =
      (Hom.ofIsogeny φ).dual.comp (Hom.ofIsogeny φ) := by
    rw [Hom.dual_comp_self, Hom.degree_ofIsogeny, hN, natCast_zsmul, Hom.one_def]
  have hkN : (((k : ℤ) * N)) • (1 : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) =
      ((k : ℤ) • (Hom.ofIsogeny φ).dual).comp (Hom.ofIsogeny φ) := by
    rw [Hom.zsmul_comp, ← hN1, mul_smul]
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
    change act (Hom.ofIsogeny f') P = 0
    rw [hff, hf, act_add, ha P hP, zero_add, hkN, act_comp]
    have h0 : act (Hom.ofIsogeny φ) P = 0 := hP
    rw [h0, map_zero]
  obtain ⟨θ, hθ⟩ := exists_comp_of_geomKer_le (p := p) φ f' hcop (by
    rw [← Hom.degree_ofIsogeny, hff]; exact hcf) hle
  refine ⟨Hom.ofIsogeny θ - (k : ℤ) • (Hom.ofIsogeny φ).dual, ?_⟩
  rw [Hom.sub_comp, Hom.ofIsogeny_comp_ofIsogeny, hθ, hff, ← hkN, hf, add_sub_cancel_right]

omit [DecidableEq F] in
/-- For `a_{E_x}² < 4q`, an invertible ideal `𝔞` of `O = SSEnd x hW` with `#(O/𝔞)` prime to
`p ≥ 5`, and an isogeny `φ : E_x → E_y` of degree prime to `p` with `geomKer φ = E_x[𝔞]`, every
`β ∈ End_F(E_y)` satisfies `β ∘ φ = φ ∘ α` for some `α ∈ End_F(E_x)`. -/
theorem exists_intertwiner_of_end (hp5 : 5 ≤ p)
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
      (FractionRing (SSEnd x hW))))
    (hc𝔞 : (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p)
    (β : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine) :
    ∃ α : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine,
      β.comp (Hom.ofIsogeny φ) = (Hom.ofIsogeny φ).comp α := by
  classical
  set e := SSEnd.ringEquiv x hW with he
  set φ' := Hom.ofIsogeny φ with hφ'
  set N : ℕ := φ.degree with hN
  have hN0 : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr φ.degree_ne_zero
  set D : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    φ'.dual.comp (β.comp φ') with hD
  have hφφd : φ'.comp φ'.dual = (N : ℤ) • Hom.id (shortW y.1 y.2).toAffine := by
    rw [Hom.comp_dual_self, hφ', Hom.degree_ofIsogeny, hN, natCast_zsmul]
  have hann : ∀ s : SSEnd x hW, s ∈ 𝔞 →
      ∃ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine, e s = χ.comp φ' := by
    intro s hs
    have h1 : s ∈ annOf x hW (torsionIdeal x hW 𝔞) := by
      rw [annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞]; exact hs
    rw [← hker] at h1
    exact exists_comp_of_kills x y hW 𝔞 φ hker hcop hp5 (e s) (fun P hP => h1 P hP)
  have hmem : ∀ χ : Hom (shortW y.1 y.2).toAffine (shortW x.1 x.2).toAffine,
      e.symm (χ.comp φ') ∈ 𝔞 := by
    intro χ
    rw [← annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞, ← hker]
    intro P hP
    change act (e (e.symm (χ.comp φ'))) P = 0
    rw [RingEquiv.apply_symm_apply, act_comp]
    have h0 : act φ' P = 0 := hP
    rw [h0, map_zero]
  have hle : Ideal.span {e.symm D} * 𝔞 ≤ Ideal.span {(N : SSEnd x hW)} * 𝔞 := by
    rw [Ideal.span_singleton_mul_le_iff]
    intro s hs
    obtain ⟨χ, hχ⟩ := hann s hs
    have key : s * e.symm D = (N : SSEnd x hW) * e.symm ((χ.comp β).comp φ') := by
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

omit [DecidableEq F] in
/-- For `a_{E_x}² < 4q`, an invertible ideal `𝔞` of `O = SSEnd x hW` with `#(O/𝔞)` prime to
`p ≥ 5`, and an isogeny `φ : E_x → E_y` of degree prime to `p` with `geomKer φ = E_x[𝔞]`, the curve
`E_y` has the index of `E_x`: `endIndex y = endIndex x`. -/
theorem endIndex_quotient (hp5 : 5 ≤ p) (x y : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (hW : SSHyp x) (𝔞 : Ideal (SSEnd x hW))
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (SSEnd x hW))
        (FractionRing (SSEnd x hW))))
    (hc𝔞 : (Nat.card (SSEnd x hW ⧸ 𝔞)).Coprime p)
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine)
    (hker : geomKer φ = torsionIdeal x hW 𝔞) (hcop : Nat.Coprime φ.degree p) :
    endIndex y = endIndex x := by
  classical
  set φ' := Hom.ofIsogeny φ with hφ'
  have huniq : ∀ β₁ β₂ : Hom (shortW y.1 y.2).toAffine (shortW y.1 y.2).toAffine,
      β₁.comp φ' = β₂.comp φ' → β₁ = β₂ := by
    intro β₁ β₂ hh
    have : (β₁ - β₂).comp φ' = 0 := by rw [Hom.sub_comp, hh, sub_self]
    rcases Hom.comp_eq_zero_iff.1 this with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 (Hom.ofIsogeny_ne_zero φ)
  choose c hc using exists_intertwiner x y hW 𝔞 φ hker hcop hp5
  let cH : EndF x →+* EndF y :=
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
      obtain ⟨a, ha⟩ := exists_intertwiner_of_end x y hW 𝔞 φ hker hcop hp5 h hc𝔞 β
      exact ⟨a, huniq _ _ (by rw [hcH, hc, ha])⟩
  have hfrob : cH (frobEnd x) = frobEnd y := by
    refine huniq _ _ ?_
    change (c (frobEnd x)).comp φ' = _
    rw [hc]
    unfold frobEnd
    rw [hφ', Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny,
      Isogeny.frobeniusIsogeny_comp]
  have hx : endIndex x = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd x} : Set (EndF x)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW x.1 x.2).IsElliptic)]
  have hy' : endIndex y = (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ ({frobEnd y} : Set (EndF y)))).toAddSubgroup.index := by
    unfold endIndex; rw [dite_eq_left (inferInstance : (shortW y.1 y.2).IsElliptic)]
  rw [hx, hy']
  let eqv : EndF x ≃+* EndF y := RingEquiv.ofBijective cH hbij
  have hfrob' : eqv (frobEnd x) = frobEnd y := hfrob
  have := index_adjoin_ringEquiv eqv (frobEnd x)
  rw [hfrob'] at this
  exact this

end FSS

end RamanujanPetersson
