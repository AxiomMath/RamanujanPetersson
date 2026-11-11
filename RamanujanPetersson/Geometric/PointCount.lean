module

public import RamanujanPetersson.Geometric.Setup
public import RamanujanPetersson.Geometric.PointCount.Fibre

/-!
# Points of `U` over `F_{p^N}` and closed points

Every closed point `y` of `U` comes from some `t ∈ U(F_{p^{deg y}})`, and `deg y ≥ 1`. A sum over
`U(F_{p^N})` of a function of `Fr_y^(N/deg y)` is the sum over the closed points `y` with
`deg y ∣ N`, weighted by `deg y`: there are exactly `deg y` embeddings `κ(y) → F_{p^N}`.

## Main results

* `exists_jPoint_jLineClosed_eq`: every closed point comes from a point over `F_{p^{deg y}}`.
* `sum_jPoint_eq_finsum_closedPoints`: a sum over `U(F_{p^N})` as a weighted sum over closed
  points.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

attribute [local instance] HasDerivedCategory.standard

variable {p : ℕ} [Fact p.Prime]

/-- Every closed point `y` of `U` has residue degree `deg y ≥ 1` and is the closed point below some
`t ∈ U(F_{p^{deg y}})`. -/
theorem exists_jPoint_jLineClosed_eq (y : closedPoints (jLine p)) :
    1 ≤ residueDegree (jLineHom p) y.1 ∧
      ∃ t : JPoint (p := p) (residueDegree (jLineHom p) y.1), jLineClosed t = y := by
  have hpos : 1 ≤ residueDegree (jLineHom p) y.1 := residueDegree_pos (jLineHom p) y.1 y.2
  refine ⟨hpos, ?_⟩
  have h := natCard_jPoint_fibre (p := p) hpos y
  rw [ite_eq_left dvd_rfl] at h
  have : Nonempty {t : JPoint (p := p) (residueDegree (jLineHom p) y.1) // jLineClosed t = y} := by
    apply Nat.card_pos_iff.1 (by omega) |>.1
  obtain ⟨⟨t, ht⟩⟩ := this
  exact ⟨t, ht⟩

/-- For `N ≥ 1`, `∑_{t ∈ U(F_{p^N})} F(jLineFrob t)` is the sum over the closed points `y` with
`deg y ∣ N` of `deg y • F(Fr_y ^ (N / deg y))`. -/
theorem sum_jPoint_eq_finsum_closedPoints {M : Type*} [AddCommGroup M] [Module ℚ M]
    (F : EtaleFundamentalGroup (jLine p) (jLineBase p) → M) (N : ℕ) (hN : 1 ≤ N) :
    ∑ t : JPoint (p := p) N, F (jLineFrob t) =
      ∑ᶠ (y : closedPoints (jLine p)) (_ : residueDegree (jLineHom p) y.1 ∣ N),
        (residueDegree (jLineHom p) y.1 : ℚ) • F
          (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y ^
            (N / residueDegree (jLineHom p) y.1)) := by
  classical
  set d : closedPoints (jLine p) → ℕ := fun y => residueDegree (jLineHom p) y.1 with hd
  set H : closedPoints (jLine p) → M := fun y =>
    F (geometricFrobeniusFamily (jLineHom p) (jLineBase p) y ^ (N / d y)) with hH
  have h1 : ∀ t : JPoint (p := p) N, F (jLineFrob t) = H (jLineClosed t) := fun t => rfl
  simp_rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := jLineClosed (p := p) (N := N))
    (s := Finset.univ) (t := Finset.univ.image jLineClosed)
    (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t))]
  have hcard : ∀ j, (Finset.univ.filter (fun i : JPoint (p := p) N => jLineClosed i = j)).card =
      if d j ∣ N then d j else 0 := by
    intro j
    rw [← natCard_jPoint_fibre hN j, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hmem : ∀ j, d j ∣ N → j ∈ Finset.univ.image (jLineClosed (p := p) (N := N)) := by
    intro j hj
    by_contra hn
    have h0 : (Finset.univ.filter (fun i : JPoint (p := p) N => jLineClosed i = j)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hi
      exact hn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    have := hcard j
    rw [h0, ite_eq_left hj] at this
    have hpos : 0 < d j := residueDegree_pos (jLineHom p) j.1 j.2
    simp at this
    omega
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image jLineClosed)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ i ∈ Finset.univ.filter (fun i : JPoint (p := p) N => jLineClosed i = j),
        H (jLineClosed i) = H j := fun i hi => by rw [(Finset.mem_filter.1 hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hcard j, finsum_eq_if]
    split_ifs <;> simp [hH, hd, Nat.cast_smul_eq_nsmul]
  · intro y hy
    by_contra hn
    apply hy
    beta_reduce
    rw [finsum_eq_if, ite_eq_right]
    intro h
    exact hn (hmem y h)

end RamanujanPetersson
