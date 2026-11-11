module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Subring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Composition
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# `End_F(E)` for `a_E² < 4q`: `ℤ`-rank `2` and commutativity

For an elliptic curve `E` over a finite field `F_q`, if the Frobenius endomorphism `π` is not in
`ℤ` (which holds when `a_E² < 4q`), then `End_F(E)` is commutative and a finitely generated
`ℤ`-module of rank `2`.

Adaptation of TauCeti's `Frobenius/Ordinary.lean`: the only inputs there are that `π ∉ ℤ` and
that `End_F(E)` commutes with `π` (true for every `F`-rational endomorphism); ordinarity is not
used otherwise.

## Main results

* `frobenius_notMem_range_of_sq_lt`: `a_E² < 4q` forces `π ∉ ℤ`.
* `hom_mul_comm`: `End_F(E)` is commutative when `π ∉ ℤ`.
* `finrank_hom`: `End_F(E)` has `ℤ`-rank `2` when `π ∉ ℤ`.
-/

@[expose] public noncomputable section

open TauCeti.Isogeny

namespace RamanujanPetersson.SS

variable {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- `a_E² < 4q` forces `π ∉ ℤ`. -/
theorem frobenius_notMem_range_of_sq_lt (ht : W.frobeniusTrace ^ 2 < 4 * (Nat.card F : ℤ)) :
    Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine) := by
  rintro ⟨n, hn⟩
  have hdeg := congrArg Hom.degree hn
  rw [Hom.degree_ofIsogeny, degree_frobeniusIsogeny, ← zsmul_one, Hom.one_def, Hom.degree_zsmul,
    Hom.degree_id, mul_one] at hdeg
  have hch := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny (W := W.toAffine)
  rw [← hn, ← Hom.mul_def, ← zsmul_one n, Hom.one_def] at hch
  have hq : (Nat.card F : ℤ) = n ^ 2 := by
    have := congrArg (fun k : ℕ => (k : ℤ)) hdeg
    simpa [Int.natAbs_sq] using this.symm
  have hcast : ((n * n : ℤ) : Hom W.toAffine W.toAffine) =
      ((W.frobeniusTrace * n - Nat.card F : ℤ) : Hom W.toAffine W.toAffine) := by
    push_cast
    simp only [← Hom.one_def, zsmul_eq_mul, nsmul_eq_mul, mul_one] at hch
    exact hch
  have hint := Int.cast_injective hcast
  have hpos : 0 < Nat.card F := Nat.card_pos
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hq
    omega
  have h2 : W.frobeniusTrace = 2 * n := by
    have : n * (2 * n - W.frobeniusTrace) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hn0
    · linarith
  nlinarith


/-- Every `F`-rational endomorphism of `E` commutes with the Frobenius endomorphism `π`. -/
theorem commute_frobenius (f : Hom W.toAffine W.toAffine) :
    Commute f (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) := by
  have := Hom.frobenius_comp f
  exact (show _ * _ = _ * _ by rw [Hom.mul_def, Hom.mul_def]; exact this.symm)

/-- With `π ∉ ℤ`, a fixed nonzero integer multiplies `End_F(E)` into `ℤ[π]`. -/
theorem exists_zsmul_mem_adjoin_of_notMem
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    ∃ N : ℤ, N ≠ 0 ∧ ∀ f : Hom W.toAffine W.toAffine,
      N • f ∈ Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)} := by
  set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  set a := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) π 1
  set v : Hom W.toAffine W.toAffine := 2 • π - a • 1 with hv_def
  have hv : v.dual = -v := Hom.dual_two_nsmul_sub_polar_smul_one π
  have hv₀ : v ≠ 0 := by
    intro h
    have hli := (linearIndependent_one_ofIsogeny_frobeniusIsogeny_iff W.toAffine).2 hπ
    have := LinearIndependent.pair_iff.1 hli (-a) 2 (by
      rw [← h, hv_def, two_zsmul, two_nsmul, neg_smul]; abel)
    omega
  refine ⟨4 * v.degree,
    mul_ne_zero four_ne_zero (Nat.cast_ne_zero.2 ((v.degree_eq_zero_iff).not.2 hv₀)), fun f ↦ ?_⟩
  set t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
  set u : Hom W.toAffine W.toAffine := 2 • f - t • 1 with hu_def
  have hu : u.dual = -u := Hom.dual_two_nsmul_sub_polar_smul_one f
  have huv : u * v = v * u := by
    have hc := commute_frobenius W f
    have h1 : Commute (2 • f) (2 • π) := (hc.smul_left 2).smul_right 2
    have h2 : Commute (t • (1 : Hom W.toAffine W.toAffine)) (2 • π) :=
      ((Commute.one_left _).smul_left t).smul_right 2
    have h3 : Commute (2 • f) (a • (1 : Hom W.toAffine W.toAffine)) :=
      ((Commute.one_right _).smul_right a).smul_left 2
    have h4 : Commute (t • (1 : Hom W.toAffine W.toAffine)) (a • (1 : Hom W.toAffine W.toAffine)) :=
      ((Commute.one_left _).smul_left t).smul_right a
    exact ((h1.sub_left h2).sub_right (h3.sub_left h4))
  have h2 := Hom.mul_self_eq_neg_degree_of_dual_eq_neg (x := u + v)
    (by rw [Hom.dual_add, hu, hv, neg_add])
  rw [add_mul, mul_add, mul_add, ← huv, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hu,
    Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv] at h2
  set e : ℤ := u.degree + v.degree - (u + v).degree
  have he : 2 • (u * v) = e • 1 := by
    rw [two_nsmul, sub_smul, add_smul]
    linear_combination (norm := abel_nf) h2
  have key : (2 * (v.degree : ℤ)) • u = -(e • v) := by
    have h3 := congrArg (· * v) he
    simp only [smul_mul_assoc, mul_assoc, Hom.mul_self_eq_neg_degree_of_dual_eq_neg hv, mul_neg,
      mul_smul_comm, mul_one, one_mul] at h3
    rw [← h3, smul_neg, neg_neg, mul_smul, two_zsmul, two_nsmul]
  have hf : (4 * (v.degree : ℤ)) • f = (2 * v.degree * t) • 1 - e • v := by
    rw [sub_eq_add_neg, ← key, hu_def]
    module
  rw [hf]
  have hπ' : π ∈ Algebra.adjoin ℤ {π} := Algebra.subset_adjoin rfl
  exact sub_mem (zsmul_mem (one_mem _) _) (zsmul_mem (sub_mem (nsmul_mem hπ' 2)
    (zsmul_mem (one_mem _) _)) _)

/-- If `π ∉ ℤ`, then `End_F(E)` is commutative. -/
theorem hom_mul_comm (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (f g : Hom W.toAffine W.toAffine) : f * g = g * f := by
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_of_notMem W hπ
  have hc : Commute (N • g) (Hom.ofIsogeny (frobeniusIsogeny W.toAffine)) :=
    (commute_frobenius W g).smul_left N
  have h1 : Commute (N • f) (N • g) :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute (h f) hc).symm
  have h2 : (N * N) • (f * g) = (N * N) • (g * f) := by
    have := h1.eq
    rw [smul_mul_smul_comm, smul_mul_smul_comm] at this
    exact this
  exact smul_right_injective _ (mul_ne_zero hN hN) h2

/-- If `π ∉ ℤ`, then `End_F(E)` is a finitely generated `ℤ`-module. -/
theorem module_finite_hom (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    Module.Finite ℤ (Hom W.toAffine W.toAffine) := by
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_of_notMem W hπ
  let g : Hom W.toAffine W.toAffine →ₗ[ℤ] Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)}) :=
    (N • LinearMap.id).codRestrict _ h
  have hg : Function.Injective g := fun f f' hff' ↦
    smul_right_injective _ hN (congrArg Subtype.val hff')
  have : Module.Finite ℤ (Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)})) := by
    rw [toSubmodule_adjoin_ofIsogeny_frobeniusIsogeny]
    exact Module.Finite.span_of_finite ℤ (Set.toFinite _)
  exact Module.Finite.of_injective g hg

/-- If `π ∉ ℤ`, then `End_F(E)` has `ℤ`-rank `2`. -/
theorem finrank_hom (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    Module.finrank ℤ (Hom W.toAffine W.toAffine) = 2 := by
  have := module_finite_hom W hπ
  have h2 := (finrank_adjoin_ofIsogeny_frobeniusIsogeny_eq_two_iff W.toAffine).2 hπ
  rw [← Subalgebra.finrank_toSubmodule] at h2
  obtain ⟨N, hN, h⟩ := exists_zsmul_mem_adjoin_of_notMem W hπ
  let g : Hom W.toAffine W.toAffine →ₗ[ℤ] Subalgebra.toSubmodule
      (Algebra.adjoin ℤ {Hom.ofIsogeny (frobeniusIsogeny W.toAffine)}) :=
    (N • LinearMap.id).codRestrict _ h
  have hg : Function.Injective g := fun f f' hff' ↦
    smul_right_injective _ hN (congrArg Subtype.val hff')
  exact le_antisymm (h2 ▸ LinearMap.finrank_le_finrank_of_injective hg)
    (h2 ▸ Submodule.finrank_le _)

end RamanujanPetersson.SS
