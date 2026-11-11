module

public import RamanujanPetersson.Modular.Deuring.Tate.LinAlg
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Cyclicity of `G[ℓ]` over a ring of rank two acting with saturation

Let `G` be an abelian group with `#G[ℓ] = ℓ²`, and `ρ : R →+* End G` a ring action of a ring `R`
with a `ℤ`-basis `e₁, e₂` such that `ρ r` killing `G[ℓ]` forces `r ∈ ℓR` (saturation). Then `G[ℓ]`
is cyclic over `R`: the image of `R` in `End_{𝔽_ℓ} G[ℓ]` is a `2`-dimensional subalgebra of the
endomorphisms of a plane (`RamanujanPetersson.exists_cyclic_vector_of_finrank_subalgebra`).

## Main definitions

* `tors`: the `ℓ`-torsion subgroup `G[ℓ]`, a `ZMod ℓ`-module.
* `phi`: the action of `R` on `G[ℓ]` by `ZMod ℓ`-linear maps.

## Main results

* `exists_cyclic_of_saturated`: under these hypotheses some `v ∈ G[ℓ]` satisfies
  `G[ℓ] = {ρ r v | r ∈ R}`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace Cyc

variable (G : Type*) [AddCommGroup G] (ℓ : ℕ)

/-- The `ℓ`-torsion subgroup. -/
def tors : AddSubgroup G where
  carrier := {x | ℓ • x = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, ha, neg_zero]

variable {G ℓ}

/-- `x ∈ tors G ℓ` if and only if `ℓ • x = 0`. -/
theorem mem_tors {x : G} : x ∈ tors G ℓ ↔ ℓ • x = 0 := Iff.rfl

/-- The `ℓ`-torsion subgroup `G[ℓ]` as a `ZMod ℓ`-module. -/
instance torsModule : Module (ZMod ℓ) (tors G ℓ) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (by
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact x.2))

/-- On `G[ℓ]`, `c : ZMod ℓ` acts as multiplication by the natural number `c.val`. -/
theorem zmod_smul_tors (c : ZMod ℓ) [NeZero ℓ] (x : tors G ℓ) : c • x = c.val • x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact Nat.cast_smul_eq_nsmul (ZMod ℓ) _ x

section Action

variable {R : Type*} [Ring R] (ρ : R →+* AddMonoid.End G)

/-- Each `ρ r` maps `G[ℓ]` into itself. -/
theorem act_mem (r : R) {x : G} (hx : x ∈ tors G ℓ) : ρ r x ∈ tors G ℓ := by
  rw [mem_tors] at *
  rw [← map_nsmul (ρ r) ℓ x, hx, map_zero]

/-- The action of `r` on `G[ℓ]` as an additive map. -/
def actAdd (r : R) : tors G ℓ →+ tors G ℓ where
  toFun x := ⟨ρ r x, act_mem ρ r x.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

/-- The action of `R` on `G[ℓ]` as `ZMod ℓ`-linear maps. -/
def phi : R →+* Module.End (ZMod ℓ) (tors G ℓ) where
  toFun r := (actAdd ρ r).toZModLinearMap ℓ
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp [actAdd])
  map_mul' r s := LinearMap.ext fun x => Subtype.ext (by simp [actAdd])
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp [actAdd])
  map_add' r s := LinearMap.ext fun x => Subtype.ext (by simp [actAdd]; rfl)

/-- `phi ρ r` acts on `G[ℓ]` as `ρ r`. -/
theorem phi_apply (r : R) (x : tors G ℓ) : ((phi ρ r x : tors G ℓ) : G) = ρ r x := rfl

/-- `c • phi ρ r = phi ρ (c.val • r)` for `c : ZMod ℓ`. -/
theorem smul_phi [NeZero ℓ] (c : ZMod ℓ) (r : R) :
    c • (phi ρ r : Module.End (ZMod ℓ) (tors G ℓ)) = phi ρ (c.val • r) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.smul_apply, zmod_smul_tors]
  simp only [AddSubgroup.coe_nsmul, phi_apply, map_nsmul]
  rfl

/-- `phi ρ` sends the natural number `c.val` to the scalar `c • 1`. -/
theorem phi_val [NeZero ℓ] (c : ZMod ℓ) :
    phi ρ ((c.val : ℕ) : R) = c • (1 : Module.End (ZMod ℓ) (tors G ℓ)) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.smul_apply, zmod_smul_tors, map_natCast (phi ρ), Module.End.natCast_apply]
  rfl

end Action

section Main

variable {R : Type*} [Ring R] (ρ : R →+* AddMonoid.End G)

/-- Let `ℓ` be prime with `#G[ℓ] = ℓ²`, and let `R` have a `ℤ`-basis `e₁, e₂`. If every `r ∈ R` for
which `ρ r` kills `G[ℓ]` lies in `ℓ R`, then `G[ℓ]` is a cyclic `R`-module: some `v` with
`ℓ • v = 0` has every `w` with `ℓ • w = 0` of the form `ρ r v`. -/
theorem exists_cyclic_of_saturated [Fact ℓ.Prime] (hcard : Nat.card (tors G ℓ) = ℓ ^ 2)
    (e₁ e₂ : R) (hb : ∀ r : R, ∃! c : ℤ × ℤ, r = c.1 • e₁ + c.2 • e₂)
    (hsat : ∀ r : R, (∀ x : G, ℓ • x = 0 → ρ r x = 0) → ∃ s : R, r = ℓ • s) :
    ∃ v : G, ℓ • v = 0 ∧ ∀ w : G, ℓ • w = 0 → ∃ r : R, ρ r v = w := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hℓ2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have : Finite (tors G ℓ) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : Module.Finite (ZMod ℓ) (tors G ℓ) := Module.Finite.of_finite
  have hV : Module.finrank (ZMod ℓ) (tors G ℓ) = 2 := by
    have := Module.natCard_eq_pow_finrank (K := ZMod ℓ) (V := tors G ℓ)
    rw [hcard, Nat.card_zmod] at this
    exact (Nat.pow_right_injective hℓ2 this).symm
  let A : Subalgebra (ZMod ℓ) (Module.End (ZMod ℓ) (tors G ℓ)) :=
    { toSubsemiring := (phi ρ : R →+* Module.End (ZMod ℓ) (tors G ℓ)).range.toSubsemiring
      algebraMap_mem' := fun c => ⟨((c.val : ℕ) : R), by
        rw [phi_val, Algebra.algebraMap_eq_smul_one]⟩ }
  have hmemA : ∀ r : R, phi ρ r ∈ A := fun r => ⟨r, rfl⟩
  let a₁ : A := ⟨phi ρ e₁, hmemA e₁⟩
  let a₂ : A := ⟨phi ρ e₂, hmemA e₂⟩
  have hli : LinearIndependent (ZMod ℓ) ![a₁, a₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 : s • (phi ρ e₁ : Module.End (ZMod ℓ) (tors G ℓ)) +
        t • (phi ρ e₂ : Module.End (ZMod ℓ) (tors G ℓ)) = 0 := by
      have := congrArg Subtype.val hst
      simpa [a₁, a₂] using this
    rw [smul_phi, smul_phi, ← map_add] at h0
    have hker : ∀ x : G, ℓ • x = 0 → ρ (s.val • e₁ + t.val • e₂) x = 0 := by
      intro x hx
      have := congrArg (fun f => ((f ⟨x, hx⟩ : tors G ℓ) : G)) h0
      exact this
    obtain ⟨s', hs'⟩ := hsat _ hker
    obtain ⟨⟨c₁, c₂⟩, hc, -⟩ := hb s'
    have e1 : (s.val • e₁ + t.val • e₂ : R) = ((s.val : ℤ)) • e₁ + ((t.val : ℤ)) • e₂ := by
      simp []
    have e2 : (ℓ • s' : R) = ((ℓ : ℤ) * c₁) • e₁ + ((ℓ : ℤ) * c₂) • e₂ := by
      rw [hc]
      simp only [smul_add, mul_smul, natCast_zsmul]
    have := (hb (s.val • e₁ + t.val • e₂)).unique (y₁ := ((s.val : ℤ), (t.val : ℤ)))
      (y₂ := ((ℓ : ℤ) * c₁, (ℓ : ℤ) * c₂)) (by rw [e1.symm]) (by rw [← e2, hs'])
    simp only [Prod.mk.injEq] at this
    have hs : (ℓ : ℤ) ∣ (s.val : ℤ) := ⟨c₁, this.1⟩
    have ht : (ℓ : ℤ) ∣ (t.val : ℤ) := ⟨c₂, this.2⟩
    refine ⟨?_, ?_⟩
    · rw [← ZMod.natCast_zmod_val s]
      exact (ZMod.natCast_eq_zero_iff _ _).2 (by exact_mod_cast hs)
    · rw [← ZMod.natCast_zmod_val t]
      exact (ZMod.natCast_eq_zero_iff _ _).2 (by exact_mod_cast ht)
  have hspan : ⊤ ≤ Submodule.span (ZMod ℓ) (Set.range ![a₁, a₂]) := by
    rintro ⟨a, r, rfl⟩ -
    obtain ⟨⟨c₁, c₂⟩, hc, -⟩ := hb r
    have : (⟨phi ρ r, ⟨r, rfl⟩⟩ : A) = (c₁ : ZMod ℓ) • a₁ + (c₂ : ZMod ℓ) • a₂ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_add, Subalgebra.coe_smul, a₁, a₂]
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, ← map_add, ← hc]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hA2 : Module.finrank (ZMod ℓ) A = 2 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)]
    simp
  obtain ⟨v, hv⟩ := exists_cyclic_vector_of_finrank_subalgebra hV A hA2
  refine ⟨v, v.2, fun w hw => ?_⟩
  obtain ⟨a, ha, hav⟩ := hv ⟨w, hw⟩
  obtain ⟨r, rfl⟩ := ha
  exact ⟨r, congrArg Subtype.val hav⟩

end Main

end Cyc

end RamanujanPetersson
