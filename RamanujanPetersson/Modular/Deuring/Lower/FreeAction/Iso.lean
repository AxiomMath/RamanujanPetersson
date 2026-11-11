module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.IsoRing
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.IsoFactor
public import RamanujanPetersson.Modular.Deuring.Lower.FreeAction.Torsion
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Traces, isomorphisms of short curves, and `E_𝔞 ≅ E_𝔟 ⇒ [𝔞] = [𝔟]`

Isogenous curves over a finite field have the same trace of Frobenius. In characteristic `≠ 2, 3`
the isomorphisms between short curves are exactly the scalings `scaleAB u : (a, b) ↦ (u⁴a, u⁶b)`,
which preserve the index `[End_F : ℤ[π]]`. Let `E_x = shortW x.1 x.2` be ordinary,
`O = End_F(E_x)`, `𝔞, 𝔟` invertible ideals of `O` with `#(O/𝔞)`, `#(O/𝔟)` prime to `p ≥ 5`, and
`φ₁ : E_x → E_{y₁}`, `φ₂ : E_x → E_{y₂}` isogenies with geometric kernels `E_x[𝔞]`, `E_x[𝔟]` and
degrees `#(O/𝔞)`, `#(O/𝔟)`. If `E_{y₁} ≅ E_{y₂}` over `F`, then `[𝔞] = [𝔟]` in `Cl(O)` (Waterhouse,
*Abelian varieties over finite fields*, 1969, Thm 3.11).

## Main results

* `traceFrob_eq_of_isogeny`: isogenous short curves have the same trace.
* `exists_degree_one_of_scaleAB`: a scaling `scaleAB u z = y` gives an isomorphism `E_z ≅ E_y`.
* `exists_scaleAB_of_degree_one`: in characteristic `≠ 2, 3`, an isomorphism of short curves is a
  scaling.
* `endIndex_eq_of_scaleAB`: scaling preserves `endIndex`.
* `mem_iff_exists_comp`: `α ∈ 𝔞` if and only if `α = g ∘ φ` for some `g`.
* `invClass_eq_of_iso`: `E_{y₁} ≅ E_{y₂}` implies `invClass 𝔞 = invClass 𝔟`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

omit [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
/-- Isogenous short curves have the same trace of Frobenius: an isogeny `E_x → E_y` gives
`traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2)`. -/
theorem traceFrob_eq_of_isogeny (x y : F × F) [(shortW x.1 x.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine (shortW y.1 y.2).toAffine) :
    traceFrob (shortW y.1 y.2) = traceFrob (shortW x.1 x.2) := by
  rw [traceFrob_eq_frobeniusTrace, traceFrob_eq_frobeniusTrace]
  exact (φ.frobeniusTrace_eq).symm

omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
/-- If `scaleAB u z = y`, there is an isogeny `E_z → E_y` of degree one. -/
theorem exists_degree_one_of_scaleAB (z y : F × F) [(shortW z.1 z.2).IsElliptic]
    [(shortW y.1 y.2).IsElliptic] (u : Fˣ) (h : scaleAB u z = y) :
    ∃ θ : Isogeny (shortW z.1 z.2).toAffine (shortW y.1 y.2).toAffine, θ.degree = 1 := by
  have e : (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) • shortW z.1 z.2 =
      shortW y.1 y.2 := by
    subst h
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, scaleAB]
  exact ⟨Isogeny.variableChangeIsogeny (C := ⟨u⁻¹, 0, 0, 0⟩) e,
    Isogeny.degree_variableChangeIsogeny _ e⟩

omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
/-- If `2 ≠ 0` and `3 ≠ 0` in `F`, an isogeny `E_z → E_y` of degree one forces `scaleAB u z = y`
for some `u ∈ Fˣ`. -/
theorem exists_scaleAB_of_degree_one (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (z y : F × F)
    [(shortW z.1 z.2).IsElliptic] [(shortW y.1 y.2).IsElliptic]
    (θ : Isogeny (shortW z.1 z.2).toAffine (shortW y.1 y.2).toAffine) (hθ : θ.degree = 1) :
    ∃ u : Fˣ, scaleAB u z = y := by
  obtain ⟨C, hC, -⟩ := Isogeny.exists_variableChangeIsogeny_eq_of_degree_eq_one θ hθ
  have h1 := congrArg WeierstrassCurve.a₁ hC
  have h2' := congrArg WeierstrassCurve.a₂ hC
  have h3' := congrArg WeierstrassCurve.a₃ hC
  have h4 := congrArg WeierstrassCurve.a₄ hC
  have h6 := congrArg WeierstrassCurve.a₆ hC
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, shortW] at h1 h2' h3' h4 h6
  have hu : ∀ n : ℕ, ((C.u⁻¹ : Fˣ) : F) ^ n ≠ 0 := fun n => pow_ne_zero _ (Units.ne_zero _)
  have hs : C.s = 0 := by
    have : ((C.u⁻¹ : Fˣ) : F) * (0 + 2 * C.s) = 0 := h1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (Units.ne_zero _)
    · simpa [h2] using h
  have hr : C.r = 0 := by
    have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (0 - C.s * 0 + 3 * C.r - C.s ^ 2) = 0 := h2'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hu 2)
    · simpa [hs, h3] using h
  have ht : C.t = 0 := by
    have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (0 + C.r * 0 + 2 * C.t) = 0 := h3'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (hu 3)
    · simpa [h2] using h
  refine ⟨C.u⁻¹, ?_⟩
  simp only [hr, hs, ht] at h4 h6
  simp only [scaleAB]
  refine Prod.ext ?_ ?_
  · simpa using h4
  · simpa using h6

omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
/-- If `scaleAB u z = y` and `4a³ + 27b² ≠ 0` for `z = (a, b)`, then `endIndex z = endIndex y`. -/
theorem endIndex_eq_of_scaleAB [Finite F] (z y : F × F) (u : Fˣ) (h : scaleAB u z = y)
    (_hz : 4 * z.1 ^ 3 + 27 * z.2 ^ 2 ≠ 0) : endIndex z = endIndex y := by
  classical
  subst h
  set y := scaleAB u z with hy
  have e : (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F) • shortW z.1 z.2 =
      shortW y.1 y.2 := by
    ext <;> simp [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
      WeierstrassCurve.variableChange_a₆, shortW, hy, scaleAB]
  unfold endIndex
  by_cases hEz : (shortW z.1 z.2).IsElliptic
  · have hEy : (shortW y.1 y.2).IsElliptic := by
      have := hEz
      rw [← e]; infer_instance
    rw [dite_eq_left hEz, dite_eq_left hEy]
    have := hEz
    have := hEy
    have hθ := Isogeny.degree_variableChangeIsogeny (C := (⟨u⁻¹, 0, 0, 0⟩ :
      WeierstrassCurve.VariableChange F)) e
    obtain ⟨c, h1, h2⟩ := exists_inverse_hom
      (Isogeny.variableChangeIsogeny
        (C := (⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F)) e) hθ
    exact index_adjoin_frobenius_eq _ c h1 h2
  · have hEy : ¬ (shortW y.1 y.2).IsElliptic := by
      intro hEy
      apply hEz
      have : ((⟨u⁻¹, 0, 0, 0⟩ : WeierstrassCurve.VariableChange F)⁻¹ • shortW y.1 y.2).IsElliptic :=
        inferInstance
      rwa [← e, inv_smul_smul] at this
    rw [dite_eq_right hEz, dite_eq_right hEy]

omit [Fintype F] [DecidableEq F] in
/-- For `E_x` ordinary, an invertible ideal `𝔞` of `O = OrdinaryEnd hW` with `#(O/𝔞)` prime to
`p ≥ 5`, and an isogeny `φ : E_x → V` with `geomKer φ = E_x[𝔞]` and `deg φ = #(O/𝔞)`, an element
`α ∈ O` lies in `𝔞` if and only if `α = g ∘ φ` for some `g ∈ Hom(V, E_x)`. -/
theorem mem_iff_exists_comp [Finite F] (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    {V : WeierstrassCurve F} [V.IsElliptic]
    (φ : Isogeny (shortW x.1 x.2).toAffine V.toAffine)
    (hk : geomKer φ = torsionIdeal x hW 𝔞) (hd : φ.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (α : OrdinaryEnd hW) :
    α ∈ 𝔞 ↔ ∃ g : Isogeny.Hom V.toAffine (shortW x.1 x.2).toAffine,
      OrdinaryEnd.ringEquiv hW α = g.comp (Isogeny.Hom.ofIsogeny φ) := by
  classical
  have := Fintype.ofFinite F
  have : CharP F p := charP_of_expChar
  have hN0 : Nat.card (OrdinaryEnd hW ⧸ 𝔞) ≠ 0 := by
    intro h0
    rw [h0] at hc𝔞
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.coprime_zero_left p |>.1 hc𝔞)
  have : Finite (OrdinaryEnd hW ⧸ 𝔞) := Nat.finite_of_card_ne_zero hN0
  set N := Nat.card (OrdinaryEnd hW ⧸ 𝔞) with hNdef
  have hN𝔞 : (N : OrdinaryEnd hW) ∈ 𝔞 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
    exact natCard_cast_quot_eq_zero 𝔞
  have hNF : (N : F) ≠ 0 := by
    intro h0
    rw [CharP.cast_eq_zero_iff F p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hc𝔞.symm.eq_one_of_dvd h0)
  have hφp : Nat.Coprime φ.degree p := by rw [hd]; exact hc𝔞
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : OrdinaryEnd hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  constructor
  · intro hα
    refine factor_end (p := p) φ hφp N hNF (fun P hP => ?_) _ (fun P hP => ?_)
    · rw [hk] at hP
      rw [← hnat]
      exact hP _ hN𝔞
    · rw [hk] at hP
      exact hP α hα
  · rintro ⟨g, hg⟩
    have h2 := annOf_torsionIdeal hp5 x hW 𝔞 h𝔞 hc𝔞
    rw [← h2]
    intro P hP
    rw [← hk] at hP
    have hP0 : act (Isogeny.Hom.ofIsogeny φ) P = 0 := hP
    change actO x hW α P = 0
    have : actO x hW α P = act (OrdinaryEnd.ringEquiv hW α) P := rfl
    rw [this, hg, act_comp, hP0]
    exact (act g).map_zero

omit [Fintype F] [DecidableEq F] in
/-- Assume `2 ≠ 0` in `F`. For `E_x` ordinary, invertible ideals `𝔞, 𝔟` of `O = OrdinaryEnd hW`
with `#(O/𝔞)` and `#(O/𝔟)` prime to `p ≥ 5`, and isogenies `φ₁ : E_x → E_{y₁}`, `φ₂ : E_x → E_{y₂}`
with `geomKer φ₁ = E_x[𝔞]`, `geomKer φ₂ = E_x[𝔟]`, `deg φ₁ = #(O/𝔞)` and `deg φ₂ = #(O/𝔟)`: if
there is an isogeny `E_{y₁} → E_{y₂}` of degree one, then `invClass 𝔞 = invClass 𝔟` in `Cl(O)`
(Waterhouse 1969, Thm 3.11). -/
theorem invClass_eq_of_iso [Finite F] (hp5 : 5 ≤ p) (_h2 : (2 : F) ≠ 0) (x y₁ y₂ : F × F)
    [(shortW x.1 x.2).IsElliptic] [(shortW y₁.1 y₁.2).IsElliptic] [(shortW y₂.1 y₂.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (𝔞 𝔟 : Ideal (OrdinaryEnd hW))
    (h𝔞 : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (h𝔟 : IsUnit (𝔟 : FractionalIdeal (nonZeroDivisors (OrdinaryEnd hW))
        (FractionRing (OrdinaryEnd hW))))
    (hc𝔞 : (Nat.card (OrdinaryEnd hW ⧸ 𝔞)).Coprime p)
    (hc𝔟 : (Nat.card (OrdinaryEnd hW ⧸ 𝔟)).Coprime p)
    (φ₁ : Isogeny (shortW x.1 x.2).toAffine (shortW y₁.1 y₁.2).toAffine)
    (φ₂ : Isogeny (shortW x.1 x.2).toAffine (shortW y₂.1 y₂.2).toAffine)
    (hk₁ : geomKer φ₁ = torsionIdeal x hW 𝔞) (hk₂ : geomKer φ₂ = torsionIdeal x hW 𝔟)
    (hd₁ : φ₁.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔞))
    (hd₂ : φ₂.degree = Nat.card (OrdinaryEnd hW ⧸ 𝔟))
    (θ : Isogeny (shortW y₁.1 y₁.2).toAffine (shortW y₂.1 y₂.2).toAffine) (hθ : θ.degree = 1) :
    invClass 𝔞 h𝔞 = invClass 𝔟 h𝔟 := by
  classical
  set O := OrdinaryEnd hW
  set e := OrdinaryEnd.ringEquiv hW with he
  set N₂ := Nat.card (O ⧸ 𝔟) with hN₂
  have hA := mem_iff_exists_comp hp5 x hW 𝔞 h𝔞 hc𝔞 φ₁ hk₁ hd₁
  have hB := mem_iff_exists_comp hp5 x hW 𝔟 h𝔟 hc𝔟 φ₂ hk₂ hd₂
  obtain ⟨c, hct, htc⟩ := exists_inverse_hom θ hθ
  set t := Isogeny.Hom.ofIsogeny θ with ht
  set f₁ := Isogeny.Hom.ofIsogeny φ₁
  set f₂ := Isogeny.Hom.ofIsogeny φ₂
  set ψ' : Isogeny.Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine :=
    f₂.dual.comp (t.comp f₁) with hψ'
  have key : ∀ g' : Isogeny.Hom (shortW y₂.1 y₂.2).toAffine (shortW x.1 x.2).toAffine,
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

end RamanujanPetersson
