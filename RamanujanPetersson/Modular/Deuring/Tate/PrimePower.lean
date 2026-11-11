module

public import RamanujanPetersson.Modular.Deuring.Tate.Descent
public import RamanujanPetersson.Modular.Deuring.Tate.AbstractLift
public import RamanujanPetersson.Modular.Deuring.Tate.SSEnd
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# `E[ℓ^k]` is cyclic over `End_F(E)` for `a_E² < 4q`

Let `E/F_q` have `a_E² < 4q`, let `O = End_F(E)`, and let `ℓ ≠ p` be prime. Then `O/ℓ` is a
`2`-dimensional subalgebra of `End_{𝔽_ℓ}(E[ℓ])` (injective by saturation,
`exists_eq_nsmul_of_torsion_pointMap_eq_zero`; of dimension `2` since `O` is free of rank `2`), and
`E[ℓ]` is a plane, so `E[ℓ]` is a cyclic `O`-module (`Cyc.exists_cyclic_of_saturated`). From a
generator `v` of `E[ℓ]` choose `m` with `ℓ^{k-1} m = v`; by induction on `j ≤ k`, `E[ℓ^j] ⊆ O m`
(`Cyc.exists_cyclic_pow`).

## Main results

* `exists_generator_prime`: `E(F̄)[ℓ]` is a cyclic `End_F(E)`-module.
* `exists_generator_prime_pow`: `E(F̄)[ℓ^k]` is a cyclic `End_F(E)`-module.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

open TauCeti.Isogeny

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {p : ℕ} [Fact p.Prime] [ExpChar F p]
  [DecidableEq (AlgebraicClosure F)]

/-- A field of exponential characteristic a prime `p` has characteristic `p`. -/
theorem charP_of_expChar_fact {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [h : ExpChar K p] :
    CharP K p := by
  rcases h with h | ⟨hp⟩
  · exact absurd (Fact.out : Nat.Prime 1) Nat.not_prime_one
  · assumption

omit [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
/-- A prime `ℓ ≠ p` is nonzero in the algebraic closure of `F`. -/
theorem natCast_ne_zero_alg (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 := by
  intro h
  have : ExpChar (AlgebraicClosure F) p :=
    expChar_of_injective_algebraMap (algebraMap F _).injective p
  have : CharP (AlgebraicClosure F) p := charP_of_expChar_fact
  have := (CharP.cast_eq_zero_iff (AlgebraicClosure F) p ℓ).1 h
  exact hℓ ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) (Fact.out : ℓ.Prime)).1 this).symm

omit [DecidableEq F] [DecidableEq (AlgebraicClosure F)] in
/-- If `a_E² < 4q`, then `End_F(E)` has a `ℤ`-basis `e₁, e₂`: every endomorphism is
`c₁ • e₁ + c₂ • e₂` for a unique `(c₁, c₂) ∈ ℤ²`. -/
theorem exists_basis_hom_of_sq_lt_pp (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ)) :
    ∃ e₁ e₂ : Hom W.toAffine W.toAffine,
      ∀ f : Hom W.toAffine W.toAffine, ∃! c : ℤ × ℤ, f = c.1 • e₁ + c.2 • e₂ := by
  classical
  have hπ := SS.frobenius_notMem_range_of_sq_lt W (by rwa [Nat.card_eq_fintype_card])
  have := SS.module_finite_hom W hπ
  have : Module.Free ℤ (Hom W.toAffine W.toAffine) := Module.free_of_finite_type_torsion_free'
  let b := Module.finBasisOfFinrankEq ℤ (Hom W.toAffine W.toAffine) (SS.finrank_hom W hπ)
  have key : ∀ c0 c1 : ℤ,
      b.repr (c0 • b 0 + c1 • b 1) = Finsupp.single 0 c0 + Finsupp.single 1 c1 := by
    intro c0 c1
    rw [map_add, map_zsmul, map_zsmul, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  refine ⟨b 0, b 1, fun f => ⟨(b.repr f 0, b.repr f 1), ?_, ?_⟩⟩
  · have := b.sum_repr f
    rw [Fin.sum_univ_two] at this
    exact this.symm
  · rintro ⟨c0, c1⟩ hc
    simp only at hc
    have h := congrArg b.repr hc
    rw [key] at h
    have h0 := congrArg (fun g => g 0) h
    have h1 := congrArg (fun g => g 1) h
    simp at h0 h1
    exact Prod.ext h0.symm h1.symm

omit [DecidableEq F] in
/-- If `a_E² < 4q` and `ℓ ≠ p` is prime, then `E(F̄)[ℓ]` is a cyclic `End_F(E)`-module: some `P`
with `ℓ • P = 0` has every `Q` with `ℓ • Q = 0` of the form `endAct W α P`. -/
theorem exists_generator_prime (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) :
    ∃ P : EPts W, ℓ • P = 0 ∧
      ∀ Q : EPts W, ℓ • Q = 0 → ∃ α : Hom W.toAffine W.toAffine, endAct W α P = Q := by
  classical
  have hchar : ((ℓ : ℕ) : AlgebraicClosure F) ≠ 0 := natCast_ne_zero_alg ℓ hℓ
  obtain ⟨e₁, e₂, hb⟩ := exists_basis_hom_of_sq_lt_pp W ht
  have hcard : Nat.card (Cyc.tors (EPts W) ℓ) = ℓ ^ 2 := by
    have := (W.toAffine.map (algebraMap F (AlgebraicClosure F))).natCard_setOf_zsmul_eq_zero
      (n := (ℓ : ℤ)) (by simpa using hchar)
    rw [show Nat.card (Cyc.tors (EPts W) ℓ) = Nat.card {R : EPts W | (ℓ : ℤ) • R = 0} from
      Nat.card_congr (Equiv.subtypeEquivRight (fun x => by
        simp only [Cyc.mem_tors, natCast_zsmul, Set.mem_ofPred_eq]))]
    rw [this, Int.natAbs_natCast]
  exact Cyc.exists_cyclic_of_saturated (endAct W) hcard e₁ e₂ hb (fun r hr =>
    exists_eq_nsmul_of_torsion_pointMap_eq_zero W ℓ hchar r hr)

omit [Fintype F] [DecidableEq F] in
/-- `E(F̄)` is divisible: for `ℓ ≠ 0` every point is `ℓ • y` for some point `y`. -/
theorem epts_divisible (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) (hℓ : ℓ ≠ 0) (Q : EPts W) :
    ∃ y : EPts W, ℓ • y = Q := by
  have hne : ((ℓ : ℕ) : Hom (W.toAffine.map (algebraMap F (AlgebraicClosure F)))
      (W.toAffine.map (algebraMap F (AlgebraicClosure F)))) ≠ 0 := Nat.cast_ne_zero.2 hℓ
  obtain ⟨y, hy⟩ := Hom.pointMap_surjective hne Q
  exact ⟨y, by rwa [← nsmul_one, Hom.nsmul_pointMap, Hom.one_def, Hom.id_pointMap] at hy⟩

omit [DecidableEq F] in
/-- If `a_E² < 4q` and `ℓ ≠ p` is prime, then for every `k` the group `E(F̄)[ℓ^k]` is a cyclic
`End_F(E)`-module. -/
theorem exists_generator_prime_pow (W : WeierstrassCurve F) [W.IsElliptic]
    (ht : W.frobeniusTrace ^ 2 < 4 * (Fintype.card F : ℤ))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p) (k : ℕ) :
    ∃ P : EPts W, (ℓ ^ k) • P = 0 ∧
      ∀ Q : EPts W, (ℓ ^ k) • Q = 0 → ∃ α : Hom W.toAffine W.toAffine, endAct W α P = Q := by
  obtain ⟨v, hv0, hv⟩ := exists_generator_prime W ht ℓ hℓ
  exact Cyc.exists_cyclic_pow (endAct W) ℓ (epts_divisible W ℓ (Fact.out : ℓ.Prime).ne_zero)
    hv0 hv k

end RamanujanPetersson
