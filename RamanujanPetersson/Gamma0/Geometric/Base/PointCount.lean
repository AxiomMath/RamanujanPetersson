module

public import RamanujanPetersson.Gamma0.Geometric.Base.Setup
public import RamanujanPetersson.Gamma0.Geometric.Base.PointCountFibre

/-!
# Points of `U_g` over `F_{p^n}` versus closed points

Every closed point `y` of `U_g`, of degree `d`, lies below a point of `U_g(F_{p^d})`; and a sum
over `U_g(F_{p^n})` of a function of the Frobenius elements `baseFrob t` equals the sum, over the
closed points `y` of degree `d ∣ n`, of `d` times the function at `Fr_y ^ (n / d)`.

## Main results

* `exists_bPoint_baseClosed_eq`: a closed point of degree `d` lies below a point of `U_g(F_{p^d})`.
* `sum_bPoint_eq_finsum_closedPoints`: the sum over `U_g(F_{p^n})` as a sum over closed points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPeterssonGeneral

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime] {g : (ZMod p)[X]} [Fact (g ≠ 0)]

/-- A closed point `y` of `U_g` has residue degree `d ≥ 1` and is the closed point below some
`t ∈ BPoint g d`. -/
theorem exists_bPoint_baseClosed_eq (y : closedPoints (base g)) :
    1 ≤ residueDegree (baseHom g) y.1 ∧
      ∃ t : BPoint g (residueDegree (baseHom g) y.1), baseClosed t = y := by
  have hpos : 1 ≤ residueDegree (baseHom g) y.1 := residueDegree_pos (baseHom g) y.1 y.2
  refine ⟨hpos, ?_⟩
  have h := natCard_bPoint_fibre hpos y
  rw [ite_eq_left dvd_rfl] at h
  have : Nonempty {t : BPoint g (residueDegree (baseHom g) y.1) // baseClosed t = y} := by
    apply Nat.card_pos_iff.1 (by omega) |>.1
  obtain ⟨⟨t, ht⟩⟩ := this
  exact ⟨t, ht⟩

/-- For `n ≥ 1`, `∑_{t ∈ U_g(F_{p^n})} F (baseFrob t)` is the sum, over the closed points `y` of
`U_g` whose degree `d` divides `n`, of `d • F (Fr_y ^ (n / d))`. -/
theorem sum_bPoint_eq_finsum_closedPoints {M : Type*} [AddCommGroup M] [Module ℚ M]
    (F : EtaleFundamentalGroup (base g) (basePoint g) → M) (n : ℕ) (hn : 1 ≤ n) :
    ∑ t : BPoint g n, F (baseFrob t) =
      ∑ᶠ (y : closedPoints (base g)) (_ : residueDegree (baseHom g) y.1 ∣ n),
        (residueDegree (baseHom g) y.1 : ℚ) • F
          (geometricFrobeniusFamily (baseHom g) (basePoint g) y ^
            (n / residueDegree (baseHom g) y.1)) := by
  classical
  set d : closedPoints (base g) → ℕ := fun y => residueDegree (baseHom g) y.1 with hd
  set H : closedPoints (base g) → M := fun y =>
    F (geometricFrobeniusFamily (baseHom g) (basePoint g) y ^ (n / d y)) with hH
  have h1 : ∀ t : BPoint g n, F (baseFrob t) = H (baseClosed t) := fun t => rfl
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := baseClosed (n := n))
    (s := Finset.univ) (t := Finset.univ.image baseClosed)
    (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t))]
  have hcard : ∀ j, (Finset.univ.filter (fun i : BPoint g n => baseClosed i = j)).card =
      if d j ∣ n then d j else 0 := by
    intro j
    rw [← natCard_bPoint_fibre hn j, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmem : ∀ j, d j ∣ n → j ∈ Finset.univ.image (baseClosed (n := n)) := by
    intro j hj
    by_contra hnn
    have h0 : (Finset.univ.filter (fun i : BPoint g n => baseClosed i = j)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hi
      exact hnn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    have := hcard j
    rw [h0, ite_eq_left hj] at this
    have hpos : 0 < d j := residueDegree_pos (baseHom g) j.1 j.2
    simp at this
    omega
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image baseClosed)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ i ∈ Finset.univ.filter (fun i : BPoint g n => baseClosed i = j),
        H (baseClosed i) = H j := fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard j, finsum_eq_if]
    split_ifs <;> simp [hH, hd, Nat.cast_smul_eq_nsmul]
  · intro y hy
    by_contra hnn
    apply hy
    beta_reduce
    rw [finsum_eq_if, ite_eq_right]
    intro h
    exact hnn (hmem y h)

end RamanujanPeterssonGeneral
