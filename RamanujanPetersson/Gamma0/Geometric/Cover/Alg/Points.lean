module

public import RamanujanPetersson.Gamma0.Geometric.Family

/-!
# `F_p[T][1/g]` is detected by its finite-field points

## Main results

* `exists_bPoint_baseEval_ne_zero`: a nonzero element of `F_p[T][1/g]` is nonzero at some point
  `t ∈ F_{p^n}` of `U_g`, `n ≥ 1`.
-/

@[expose] public noncomputable section

open Polynomial

namespace RamanujanPeterssonGeneral

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- A nonzero element of `F_p[T][1/g]` is nonzero at some point `t ∈ F_{p^n}` of `U_g`. -/
theorem exists_bPoint_baseEval_ne_zero (r : baseRing g) (hr : r ≠ 0) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (t : BPoint g n), baseEval t r ≠ 0 := by
  obtain ⟨⟨f, ⟨_, k, rfl⟩⟩, hfr⟩ := IsLocalization.surj (Submonoid.powers g) r
  simp only at hfr
  have hu : IsUnit (algebraMap (ZMod p)[X] (baseRing g) (g ^ k)) := by
    rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit g).pow k
  have hf : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at hfr
    exact hr (hu.mul_left_eq_zero.mp hfr)
  have hq : f * g ≠ 0 := mul_ne_zero hf (Fact.out)
  set d := (f * g).natDegree
  have hn : 1 ≤ d + 1 := Nat.le_add_left 1 d
  have hex : ∃ t : GaloisField p (d + 1),
      (f * g).eval₂ (algebraMap (ZMod p) (GaloisField p (d + 1))) t ≠ 0 := by
    by_contra hall
    push Not at hall
    have hm : ((f * g).map (algebraMap (ZMod p) (GaloisField p (d + 1)))) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap (ZMod p) (GaloisField p (d + 1))).injective).mpr hq
    have hsub : (Finset.univ : Finset (GaloisField p (d + 1))).val ⊆
        ((f * g).map (algebraMap (ZMod p) (GaloisField p (d + 1)))).roots := fun t _ => by
      rw [Polynomial.mem_roots hm, Polynomial.IsRoot, Polynomial.eval_map]; exact hall t
    have := Polynomial.card_le_degree_of_subset_roots hsub
    rw [Polynomial.natDegree_map] at this
    simp only [Finset.card_val, Finset.card_univ] at this
    rw [Fintype.card_eq_nat_card, GaloisField.card p (d + 1) (by omega)] at this
    have h2 := Nat.lt_pow_self (n := d + 1) (Fact.out : p.Prime).one_lt
    omega
  obtain ⟨t, ht⟩ := hex
  rw [Polynomial.eval₂_mul] at ht
  have htg : g.eval₂ (algebraMap (ZMod p) (GaloisField p (d + 1))) t ≠ 0 := right_ne_zero_of_mul ht
  refine ⟨d + 1, hn, ⟨t, htg⟩, ?_⟩
  intro h0
  have hev : ∀ f : (ZMod p)[X], baseEval (⟨t, htg⟩ : BPoint g (d + 1)) (algebraMap _ (baseRing g) f) =
      f.eval₂ (algebraMap (ZMod p) (GaloisField p (d + 1))) t := fun f =>
    IsLocalization.Away.lift_eq _ _ f
  have := congrArg (baseEval (⟨t, htg⟩ : BPoint g (d + 1))) hfr
  rw [map_mul, h0, zero_mul, hev] at this
  exact left_ne_zero_of_mul ht this.symm

end RamanujanPeterssonGeneral
