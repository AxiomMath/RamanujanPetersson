module

public import RamanujanPetersson.Modular.Deuring.KroneckerHurwitz.ForestSum

/-!
# Kronecker–Hurwitz relation: splitting by the sign of `j`

The set `A N` of tuples with `k > 0` and determinant `N` is the disjoint union of `S N` (`j > 0`),
`Z N` (`j = 0`) and the image of `S N` under the reflection `Sm` (`j < 0`), which multiplies the
matrix `[[j - p, -q], [k, j]]` of a tuple on the right by `[[0, -1], [1, 0]]`. For `N ≥ 1` the
total weight `∑ᶠ x ∈ A N, W x` is therefore `∑ᶠ x ∈ S N, Gf x + ∑ᶠ x ∈ Z N, W x`.

## Main definitions

* `KH.A`: the tuples with `k > 0` and determinant `N`.
* `KH.Z`: the tuples of `A N` with `j = 0`.
* `KH.Sm`: the reflection `(p, q, k, j) ↦ (q - k, j - p, j, -k)`.
* `KH.W`: the weight `wt p k q` of a tuple.

## Main results

* `KH.A_eq`: `A N = S N ∪ (Z N ∪ Sm '' S N)`, a disjoint union by `KH.disj_SZ` and `KH.disj_Z`.
* `KH.A_split`: `∑ᶠ x ∈ A N, W x = ∑ᶠ x ∈ S N, Gf x + ∑ᶠ x ∈ Z N, W x` for `N ≥ 1`.
-/

@[expose] public section

namespace RamanujanPetersson.KH

open Function

/-- All tuples of determinant `N` with `k > 0`. -/
def A (N : ℤ) : Set Pt := {x | 0 < x.k ∧ x.det = N}

/-- The tuples of determinant `N` with `k > 0` and `j = 0`. -/
def Z (N : ℤ) : Set Pt := {x | 0 < x.k ∧ x.j = 0 ∧ x.det = N}

/-- The reflection `Sm (p, q, k, j) = (q - k, j - p, j, -k)`: on matrices, right multiplication by
`[[0, -1], [1, 0]]`. -/
def Sm (x : Pt) : Pt := ⟨x.q - x.k, x.j - x.p, x.j, -x.k⟩

/-- The weight `W x = wt p k q` of `x = (p, q, k, j)`: the weight of the form `[k, p, q]`. -/
def W (x : Pt) : ℚ := wt x.p x.k x.q

/-- `Sm` is injective. -/
theorem Sm_injective : Injective Sm := by
  intro x y h
  simp only [Sm, Pt.mk.injEq] at h
  apply Pt.ext' <;> omega

/-- For `x ∈ S N`, `Sm x ∈ A N` and the `j`-component of `Sm x` is negative. -/
theorem Sm_mem {N : ℤ} {x : Pt} (hx : x ∈ S N) : Sm x ∈ A N ∧ (Sm x).j < 0 := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨⟨by simpa [Sm] using h2, ?_⟩, by simp [Sm]; omega⟩
  simp only [Pt.det, Sm] at h3 ⊢
  linear_combination h3

/-- `A N = S N ∪ (Z N ∪ Sm '' S N)`. -/
theorem A_eq (N : ℤ) : A N = S N ∪ (Z N ∪ Sm '' S N) := by
  ext x
  simp only [Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy x.j 0 with h | h | h
    · right; right
      refine ⟨⟨x.k - x.q, x.p - x.j, -x.j, x.k⟩, ⟨by simp; omega, by simp; omega, ?_⟩, ?_⟩
      · simp only [Pt.det] at h2 ⊢; linear_combination h2
      · apply Pt.ext' <;> simp [Sm]
    · right; left; exact ⟨h1, h, h2⟩
    · left; exact ⟨h1, h, h2⟩
  · rintro (⟨a, _, c⟩ | ⟨a, _, c⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨a, c⟩
    · exact ⟨a, c⟩
    · exact (Sm_mem hy).1

/-- `S N` is disjoint from `Z N ∪ Sm '' S N`. -/
theorem disj_SZ (N : ℤ) : Disjoint (S N) (Z N ∪ Sm '' S N) := by
  rw [Set.disjoint_left]
  rintro x ⟨h1, h2, h3⟩ (⟨_, h, _⟩ | ⟨y, hy, rfl⟩)
  · omega
  · have := (Sm_mem hy).2; omega

/-- `Z N` and `Sm '' S N` are disjoint. -/
theorem disj_Z (N : ℤ) : Disjoint (Z N) (Sm '' S N) := by
  rw [Set.disjoint_left]
  rintro x ⟨_, h, _⟩ ⟨y, hy, rfl⟩
  have := (Sm_mem hy).2; omega

/-- `W (Sm x) = wt (q - k) j (j - p)` for `x = (p, q, k, j)`. -/
theorem W_Sm (x : Pt) : W (Sm x) = wt (x.q - x.k) x.j (x.j - x.p) := rfl

/-- `Gf x = W x + W (Sm x)`. -/
theorem Gf_eq (x : Pt) : Gf x = W x + W (Sm x) := rfl

/-- For `N ≥ 1`, `S N ∩ support W` is finite. -/
theorem supp_W_S_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ support W).Finite :=
  (box_finite hN).subset
    (fun x hx => ⟨hx.1, by have := wt_ne_zero hx.2; exact ⟨this.2.1, this.2.2⟩⟩)

/-- For `N ≥ 1`, the set of `x ∈ S N` with `W (Sm x) ≠ 0` is finite. -/
theorem supp_WSm_finite {N : ℤ} (hN : 1 ≤ N) : (S N ∩ support (fun x => W (Sm x))).Finite := by
  refine (box_finite hN).subset (fun x hx => ⟨hx.1, ?_⟩)
  have h := wt_ne_zero hx.2
  simp only [Sm] at h
  have hk := hx.1.1
  simp only [Set.mem_ofPred_eq]
  omega

/-- For `N ≥ 1`, `∑ᶠ x ∈ A N, W x = ∑ᶠ x ∈ S N, Gf x + ∑ᶠ x ∈ Z N, W x`: the total weight of `A N`
splits according to the sign of `j`. -/
theorem A_split {N : ℤ} (hN : 1 ≤ N) :
    ∑ᶠ x ∈ A N, W x = ∑ᶠ x ∈ S N, Gf x + ∑ᶠ x ∈ Z N, W x := by
  have hZ : (Z N ∩ support W).Finite := by
    have : (Z N ∩ support W) ⊆ (fun t : ℤ × ℤ × ℤ => Pt.mk t.1 t.2.1 t.2.2 0) ''
        (Set.Icc 0 N ×ˢ Set.Icc 1 N ×ˢ Set.Icc 1 N) := by
      rintro x ⟨⟨hk, hj, hd⟩, hne⟩
      have h := wt_ne_zero hne
      simp only [Pt.det, hj] at hd
      have hq : x.q ≤ N := by nlinarith
      have hk' : x.k ≤ N := by nlinarith
      refine ⟨(x.p, x.q, x.k), ?_, ?_⟩
      · simp only [Set.mem_prod, Set.mem_Icc]
        refine ⟨⟨h.1, by omega⟩, ⟨by omega, hq⟩, ⟨by omega, hk'⟩⟩
      · apply Pt.ext' <;> simp [hj]
    exact (((Set.finite_Icc _ _).prod
      ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))).image _).subset this
  have hSm : (Sm '' S N ∩ support W).Finite := by
    have hm : Set.MapsTo Sm (S N ∩ support (fun x => W (Sm x))) (Sm '' S N ∩ support W) :=
      fun x hx => ⟨⟨x, hx.1, rfl⟩, hx.2⟩
    have := (supp_WSm_finite hN).image Sm
    refine this.subset ?_
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  have hZS : ((Z N ∪ Sm '' S N) ∩ support W).Finite := by
    rw [Set.union_inter_distrib_right]; exact hZ.union hSm
  rw [A_eq N, finsum_mem_union' (disj_SZ N) (supp_W_S_finite hN) hZS,
    finsum_mem_union' (disj_Z N) hZ hSm, finsum_mem_image Sm_injective.injOn]
  have : ∑ᶠ x ∈ S N, Gf x = ∑ᶠ x ∈ S N, W x + ∑ᶠ x ∈ S N, W (Sm x) := by
    rw [← finsum_mem_add_distrib' (supp_W_S_finite hN) (supp_WSm_finite hN)]
    rfl
  rw [this]; ring

end RamanujanPetersson.KH
