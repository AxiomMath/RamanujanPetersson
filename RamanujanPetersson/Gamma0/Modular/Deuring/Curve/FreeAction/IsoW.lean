module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.DefsW
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.IsoRing
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.IsoFactor
public import RamanujanPetersson.Gamma0.Modular.Deuring.Curve.FreeAction.TorsionW
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Isogenous curves, and isomorphic quotients from ideals of the same class

Let `W` be an ordinary elliptic curve over a finite field with endomorphism ring `O`. Isogenous
curves have the same trace of Frobenius. If `φ : W → V` has geometric kernel `W[𝔞]` and degree
`#(O/𝔞)`, for an invertible ideal `𝔞` of norm prime to `p`, then `𝔞` consists of the endomorphisms
of `W` that factor through `φ`. Consequently, if the quotients of `W` by `W[𝔞]` and by `W[𝔟]` are
isomorphic over `F`, then `𝔞` and `𝔟` have the same class: for an isomorphism `θ`, `θ φ₁` and `φ₂`
lie in the rank-one `O`-module `Hom(W, W₂)`, so `θ φ₁ = φ₂ λ` with `λ ∈ Frac(O)^×`, and `𝔞 = λ 𝔟`
(Waterhouse, Theorem 3.11).

## Main results

* `traceFrob_eq_of_isogenyW`: isogenous curves have the same trace of Frobenius.
* `mem_iff_exists_compW`: `α ∈ 𝔞` iff `α` factors through `φ`.
* `invClass_eq_of_isoW`: isomorphic quotients come from ideals of the same class.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson TauCeti Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

/-- Isogenous elliptic curves over a finite field have the same trace of Frobenius: an isogeny
`φ : W → W'` gives `traceFrob W' = traceFrob W`. -/
theorem traceFrob_eq_of_isogenyW (W W' : WeierstrassCurve F) [W.IsElliptic]
    [W'.IsElliptic]
    (φ : Isogeny (W).toAffine (W').toAffine) :
    traceFrob (W') = traceFrob (W) := by
  rw [traceFrob_eq_frobeniusTrace, traceFrob_eq_frobeniusTrace]
  exact (φ.frobeniusTrace_eq).symm

/-- For an invertible ideal `𝔞` of `O = OrdinaryEnd hW` of norm prime to `p` and an isogeny
`φ : W → V` with geometric kernel `W[𝔞]` and degree `#(O/𝔞)`: `α ∈ 𝔞` iff `α = g ∘ φ` for some
`g : V → W`. -/
theorem mem_iff_exists_compW (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    {V : WeierstrassCurve F} [V.IsElliptic]
    (φ : Isogeny (W).toAffine V.toAffine)
    (hk : geomKer φ = torsionIdealW W hW 𝔞) (hd : φ.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (α : OrdinaryEnd hW) :
    α ∈ 𝔞 ↔ ∃ g : Isogeny.Hom V.toAffine (W).toAffine,
      OrdinaryEnd.ringEquiv hW α = g.comp (Isogeny.Hom.ofIsogeny φ) := by
  classical
  haveI : CharP F p := charP_of_expChar
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hc𝔞
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔞)
  haveI : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  have hNF : (N : F) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff F p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hc𝔞.symm.eq_one_of_dvd h0)
  have hφp : Nat.Coprime φ.degree p := by rw [hd]; exact hc𝔞
  have hnat : ∀ (n : ℕ) (R : GeomPt (W)), actOW W hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actOW, map_natCast]; rfl
  constructor
  · intro hα
    refine factor_end (p := p) φ hφp N hNF (fun P hP => ?_) _ (fun P hP => ?_)
    · rw [hk] at hP
      rw [← hnat]
      exact hP _ hN𝔞
    · rw [hk] at hP
      exact hP α hα
  · rintro ⟨g, hg⟩
    have h2 := annOf_torsionIdealW W hW 𝔞 h𝔞 hc𝔞
    rw [← h2]
    intro P hP
    rw [← hk] at hP
    have hP0 : act (Isogeny.Hom.ofIsogeny φ) P = 0 := hP
    show actOW W hW α P = 0
    have : actOW W hW α P = act (OrdinaryEnd.ringEquiv hW α) P := rfl
    rw [this, hg, act_comp, hP0]
    exact (act g).map_zero

/-- If `φ₁ : W → W₁` and `φ₂ : W → W₂` have geometric kernels `W[𝔞]` and `W[𝔟]` and degrees
`#(O/𝔞)` and `#(O/𝔟)`, for invertible ideals `𝔞`, `𝔟` of `O = OrdinaryEnd hW` of norm prime to `p`,
and `θ : W₁ → W₂` is an isogeny of degree `1`, then `invClass 𝔞 = invClass 𝔟`. -/
theorem invClass_eq_of_isoW (W W₁ W₂ : WeierstrassCurve F)
    [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    (hW : (W).IsOrdinary p) (𝔞 𝔟 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (h𝔟 : IsUnit (𝔟 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (hc𝔟 : (Nat.card (OrdinaryEnd hW ⧸ 𝔟)).Coprime p)
    (φ₁ : Isogeny (W).toAffine (W₁).toAffine)
    (φ₂ : Isogeny (W).toAffine (W₂).toAffine)
    (hk₁ : geomKer φ₁ = torsionIdealW W hW 𝔞) (hk₂ : geomKer φ₂ = torsionIdealW W hW 𝔟)
    (hd₁ : φ₁.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (hd₂ : φ₂.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔟))
    (θ : Isogeny (W₁).toAffine (W₂).toAffine) (hθ : θ.degree = 1) :
    invClass 𝔞 h𝔞 = invClass 𝔟 h𝔟 := by
  classical
  set O := OrdinaryEnd hW
  set e := OrdinaryEnd.ringEquiv hW with he
  set N₂ := Nat.card (O ⧸ 𝔟) with hN₂
  have hA := mem_iff_exists_compW W hW 𝔞 h𝔞 hc𝔞 φ₁ hk₁ hd₁
  have hB := mem_iff_exists_compW W hW 𝔟 h𝔟 hc𝔟 φ₂ hk₂ hd₂
  obtain ⟨c, hct, htc⟩ := exists_inverse_hom θ hθ
  set t := Isogeny.Hom.ofIsogeny θ with ht
  set f₁ := Isogeny.Hom.ofIsogeny φ₁
  set f₂ := Isogeny.Hom.ofIsogeny φ₂
  set ψ' : Isogeny.Hom (W).toAffine (W).toAffine :=
    f₂.dual.comp (t.comp f₁) with hψ'
  have key : ∀ g' : Isogeny.Hom (W₂).toAffine (W).toAffine,
      (g'.comp f₂).comp ψ' = (N₂ : ℕ) • ((g'.comp t).comp f₁) := by
    intro g'
    rw [hψ', Isogeny.Hom.comp_assoc g' f₂, ← Isogeny.Hom.comp_assoc f₂ f₂.dual,
      Isogeny.Hom.comp_dual_self, Isogeny.Hom.degree_ofIsogeny, hd₂, ← natCast_zsmul,
      Isogeny.Hom.zsmul_comp, Isogeny.Hom.id_comp, Isogeny.Hom.comp_zsmul, natCast_zsmul,
      Isogeny.Hom.comp_assoc]
  have hE : ∀ (n : ℕ) (a : O), e ((n : O) * a) = n • e a := fun n a => by
    rw [map_mul, map_natCast, nsmul_eq_mul]
  set ψO : O := e.symm ψ' with hψO
  have heψ : e ψO = ψ' := e.apply_symm_apply _
  have hmain : Ideal.span {ψO} * 𝔟 = Ideal.span {(N₂ : O)} * 𝔞 := by
    apply le_antisymm
    · intro y hy
      obtain ⟨b, hb, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g', hg'⟩ := (hB b).1 hb
      have ha : e.symm ((g'.comp t).comp f₁) ∈ 𝔞 :=
        (hA _).2 ⟨g'.comp t, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, ha, e.injective ?_⟩
      rw [hE, e.apply_symm_apply, mul_comm, map_mul, heψ, hg', ← key g']
      rfl
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := Ideal.mem_span_singleton_mul.1 hy
      obtain ⟨g, hg⟩ := (hA a).1 ha
      have hb : e.symm ((g.comp c).comp f₂) ∈ 𝔟 :=
        (hB _).2 ⟨g.comp c, by rw [e.apply_symm_apply]⟩
      refine Ideal.mem_span_singleton_mul.2 ⟨_, hb, e.injective ?_⟩
      rw [hE, hg, mul_comm, map_mul, heψ, e.apply_symm_apply]
      have := key (g.comp c)
      rw [Isogeny.Hom.comp_assoc g c t, hct, Isogeny.Hom.comp_id] at this
      exact this
  have hψ0 : ψO ≠ 0 := by
    intro h0
    have : ψ' = 0 := by rw [← heψ, h0, map_zero]
    rw [hψ'] at this
    rcases Isogeny.Hom.comp_eq_zero_iff.1 this with h | h
    · exact Isogeny.Hom.ofIsogeny_ne_zero _ ((Isogeny.Hom.dual_eq_zero_iff).1 h)
    · rcases Isogeny.Hom.comp_eq_zero_iff.1 h with h' | h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
      · exact Isogeny.Hom.ofIsogeny_ne_zero _ h'
  have hN0 : (N₂ : O) ≠ 0 := by
    have : N₂ ≠ 0 := by
      intro h0
      rw [h0] at hc𝔟
      exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔟)
    exact_mod_cast this
  unfold invClass
  rw [ClassGroup.mk_eq_mk_of_coe_ideal (I' := 𝔞) (J' := 𝔟) h𝔞.unit_spec h𝔟.unit_spec]
  exact ⟨N₂, ψO, hN0, hψ0, hmain.symm⟩

