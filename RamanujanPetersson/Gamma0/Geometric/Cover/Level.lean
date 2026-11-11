module

public import RamanujanPetersson.Gamma0.Geometric.Cover.Algebra
public import RamanujanPetersson.Gamma0.Geometric.Cover.LevelAux

/-!
# The level cover `Z → U` as a finite étale `U`-scheme

For the Tate family `F` (`five` or `seven`) over `U = Spec R`, `R = baseRing F.disc`, and a level
`N` with `N₀ ∣ N` and `p ∤ N`, the level cover is `Z = Spec A` for the algebra `A` of
`exists_levelAlgebra`. It is finite and étale over `U`; its `F_{p^n}`-points over `t` are the ring
homomorphisms `A → F_{p^n}` over `baseEval t`, and its fibre at the geometric base point is
nonempty, because `A` is a nonzero finite étale algebra over the domain `R`, hence faithfully flat.

## Main results

* `exists_levelCover`: a finite étale `Y → U` with nonempty geometric fibre whose `F_{p^n}`-points
  over every `t ∈ U(F_{p^n})` number `F.levelCount N t`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime]

/-- For `F = five` or `F = seven` and a level `N` with `F.N₀ ∣ N` and `p ∤ N`, there is a finite
étale `Y` over `base F.disc` whose fibre at `basePoint F.disc` is nonempty and such that, for every
`n ≥ 1` and `t : BPoint F.disc n`, the morphisms `f : Spec F_{p^n} ⟶ Y` with
`f ≫ Y.hom = Spec.map (baseEval t)` number `F.levelCount N t`. -/
theorem exists_levelCover (F : TateFamily p) (hF : F = five ∨ F = seven) [Fact (F.disc ≠ 0)]
    (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N) :
    ∃ Y : FiniteEtaleOver (base F.disc),
      Nonempty ((finiteEtaleFiberFunctor (basePoint F.disc)).obj Y) ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
        Nat.card {f : Spec (.of (GaloisField p n)) ⟶ Y.left //
          f ≫ Y.hom = Spec.map (CommRingCat.ofHom (baseEval t))} = F.levelCount N t := by
  obtain ⟨A, _, _, hfin, het, hnt, hcount⟩ := exists_levelAlgebra F hF N hN hpN
  let α : baseRing F.disc →+* A := algebraMap (baseRing F.disc) A
  have hα_fin : RingHom.Finite α := RingHom.finite_algebraMap.2 hfin
  have hα_et : RingHom.Etale α := RingHom.etale_algebraMap.2 het
  let π : Spec (CommRingCat.of A) ⟶ base F.disc := Spec.map (CommRingCat.ofHom α)
  haveI : IsFinite π := (IsFinite.SpecMap_iff _).2 hα_fin
  haveI : Etale π := (HasRingHomProperty.Spec_iff (P := @Etale) (Q := RingHom.Etale)).2 hα_et
  refine ⟨MorphismProperty.Over.mk ⊤ π ⟨inferInstance, inferInstance⟩, ?_, ?_⟩
  · have hflat : Module.Flat (baseRing F.disc) A := inferInstance
    have htf : Module.IsTorsionFree (baseRing F.disc) A := inferInstance
    have hinj : Function.Injective α := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      have : r • (1 : A) = 0 := by rw [Algebra.smul_def, mul_one]; exact hr
      rcases smul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h one_ne_zero
    generalize basePoint F.disc = x
    obtain ⟨χ, hχ⟩ := exists_ringHom_lift_of_isIntegral (A := A) (specHomEquiv x.hom)
      (by rw [(RingHom.ker_eq_bot_iff_eq_zero α).2 (injective_iff_map_eq_zero α |>.1 hinj)]; exact bot_le)
    have h := ((specLiftEquiv α (specHomEquiv x.hom)).symm ⟨χ, hχ⟩).2
    exact ⟨⟨_, h.trans (specHomEquiv.symm_apply_apply x.hom)⟩⟩
  · intro n hn t
    rw [← hcount n hn t]
    exact Nat.card_congr (specLiftEquiv α (baseEval t))

end RamanujanPeterssonGeneral
