module

public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.Defs
public import RamanujanPetersson.Modular.Deuring.Lower.FreeActionSS.EndQBasis
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTateSS
import Mathlib.Algebra.CharP.Defs

/-!
# `E[N] ≅ O / N O` as `O`-modules

Let `E : y² = x³ + ax + b` be an elliptic curve over a finite field of characteristic `p ≥ 5` with
`a_E² < 4q`, whose endomorphism ring `O = SSEnd` has a `ℤ`-basis `1, ω`. For `N` prime to `p` there
is a bijection `O / N O ≃ E[N]` compatible with the action of `O`. Under it, for an ideal `𝔞`
containing `N`, the `𝔞`-torsion `E[𝔞]` corresponds to the annihilator of `𝔞` in `O / N O`.

## Main results

* `FSS.exists_torsion_equiv`: the `O`-equivariant bijection `O / N O ≃ E[N]`.
* `FSS.mem_torsionIdeal_iff`: `E[𝔞]` is the image of the annihilator of `𝔞` in `O / N O`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

namespace FSS

open TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
  {p : ℕ} [Fact p.Prime] [ExpChar F p]

omit [DecidableEq F] in
/-- For the curve `shortW x.1 x.2` with `a² < 4 #F` (`SSHyp x`) over a finite field of
characteristic `p ≥ 5`, with a `QBasis` of its endomorphism ring `O = SSEnd x hW`, and `N ≠ 0`
prime to `p`, there is a bijection `e` from `O / N O` to the geometric points `R` with `N • R = 0`
such that `e (a z) = actO x hW a (e z)` for all `a ∈ O`. -/
theorem exists_torsion_equiv (hp5 : 5 ≤ p) (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (Q : QBasis (SSEnd x hW)) (N : ℕ) [NeZero N]
    (hN : N.Coprime p) :
    ∃ e : QuotN N (O := SSEnd x hW) ≃ {R : GeomPt (shortW x.1 x.2) // N • R = 0},
      ∀ (a : SSEnd x hW) (z : QuotN N (O := SSEnd x hW)),
        (e (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z) : GeomPt (shortW x.1 x.2)) =
          actO x hW a (e z) := by
  classical
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have : CharP F p := charP_of_expChar_fact
  obtain ⟨P, hPN, hPgen⟩ := exists_generator_torsion_of_sq_lt hp5 (shortW x.1 x.2)
    (by simpa [SSHyp, Nat.card_eq_fintype_card] using hW) N hN0 hN
  have hadd : ∀ (a b : SSEnd x hW) (R : GeomPt (shortW x.1 x.2)),
      actO x hW (a + b) R = actO x hW a R + actO x hW b R := fun a b R => by
    simp only [actO, map_add]; rfl
  have hmul : ∀ (a b : SSEnd x hW) (R : GeomPt (shortW x.1 x.2)),
      actO x hW (a * b) R = actO x hW a (actO x hW b R) := fun a b R => by
    simp only [actO, map_mul]; rfl
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : SSEnd x hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  have hzero : ∀ R : GeomPt (shortW x.1 x.2), actO x hW (0 : SSEnd x hW) R = 0 := fun R => by
    simp only [actO, map_zero]; rfl
  let f : SSEnd x hW → GeomPt (shortW x.1 x.2) := fun α => actO x hW α P
  have hfJ : ∀ r : SSEnd x hW, f (r * (N : SSEnd x hW)) = 0 := fun r => by
    change actO x hW (r * (N : SSEnd x hW)) P = 0
    rw [hmul, hnat, hPN]
    exact (actO x hW r).map_zero
  let ev : QuotN N (O := SSEnd x hW) → GeomPt (shortW x.1 x.2) :=
    fun a => f (Ideal.Quotient.mk_surjective a).choose
  have ev_mk :
      ∀ z : SSEnd x hW, ev (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z) = f z := by
    intro z
    change f (Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z)).choose = f z
    set w :=
      (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z)).choose
    have hw : Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) w =
        Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z :=
      (Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) z)).choose_spec
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at hw
    obtain ⟨r, hr⟩ := hw
    have : w = z + r * (N : SSEnd x hW) := by rw [hr]; ring
    change f w = f z
    rw [this]
    change actO x hW (z + r * (N : SSEnd x hW)) P = actO x hW z P
    rw [hadd]
    have := hfJ r
    change actO x hW (r * (N : SSEnd x hW)) P = 0 at this
    rw [this, add_zero]
  have hev_mem : ∀ z, N • ev z = 0 := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [ev_mk]
    change N • actO x hW w P = 0
    rw [← hnat, ← hmul, mul_comm, hmul, hnat, hPN]
    exact (actO x hW w).map_zero
  have hev_act : ∀ (a : SSEnd x hW) (z : QuotN N (O := SSEnd x hW)),
      ev (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z) = actO x hW a (ev z) := by
    intro a z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [← map_mul, ev_mk, ev_mk]
    exact hmul a w P
  have : Finite (QuotN N (O := SSEnd x hW)) := finite_quotN Q N
  let g : QuotN N (O := SSEnd x hW) → {R : GeomPt (shortW x.1 x.2) // N • R = 0} :=
    fun z => ⟨ev z, hev_mem z⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨R, hR⟩
    obtain ⟨α, hα⟩ := hPgen R hR
    refine ⟨Ideal.Quotient.mk _ ((SSEnd.ringEquiv x hW).symm α), Subtype.ext ?_⟩
    change ev _ = R
    rw [ev_mk]
    change actO x hW ((SSEnd.ringEquiv x hW).symm α) P = R
    simp only [actO, RingEquiv.apply_symm_apply]
    exact (Hom.pointMapHom_apply (α.map (algebraMap F (AlgebraicClosure F))) P).trans hα
  have hK : (N : AlgebraicClosure F) ≠ 0 := by
    have : ExpChar (AlgebraicClosure F) p :=
      expChar_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
    have : CharP (AlgebraicClosure F) p :=
      (expChar_prime_iff (R := AlgebraicClosure F) Fact.out).1 ‹_›
    intro h0
    rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p] at h0
    exact (Fact.out : p.Prime).one_lt.ne' (hN.symm.eq_one_of_dvd h0)
  have hcardE : Nat.card {R : GeomPt (shortW x.1 x.2) // N • R = 0} = N ^ 2 := by
    have := (shortW x.1 x.2).toAffine.map (algebraMap F (AlgebraicClosure F))
      |>.natCard_setOf_zsmul_eq_zero (n := (N : ℤ)) (by simpa using hK)
    simp only [Int.natAbs_natCast] at this
    rw [← this]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun R => ?_)
    rw [Set.mem_ofPred_eq, natCast_zsmul]
  have hbij : Function.Bijective g :=
    hsurj.bijective_of_nat_card_le (by
      rw [hcardE, card_quotN Q N])
  exact ⟨Equiv.ofBijective g hbij, hev_act⟩

omit [DecidableEq F] in
/-- Let `e` be a bijection from `O / N O` to the geometric points killed by `N` with
`e (a z) = actO x hW a (e z)`, and `𝔞` an ideal of `O = SSEnd x hW` containing `N`. A geometric
point `R` lies in `torsionIdeal x hW 𝔞` iff `R = e z` for some `z ∈ O / N O` with `a z = 0` for all
`a ∈ 𝔞`. -/
theorem mem_torsionIdeal_iff (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : SSHyp x) (N : ℕ)
    (e : QuotN N (O := SSEnd x hW) ≃ {R : GeomPt (shortW x.1 x.2) // N • R = 0})
    (he : ∀ (a : SSEnd x hW) (z : QuotN N (O := SSEnd x hW)),
        (e (Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z) : GeomPt (shortW x.1 x.2)) =
          actO x hW a (e z))
    (𝔞 : Ideal (SSEnd x hW)) (hN𝔞 : (N : SSEnd x hW) ∈ 𝔞) (R : GeomPt (shortW x.1 x.2)) :
    R ∈ torsionIdeal x hW 𝔞 ↔ ∃ z : QuotN N (O := SSEnd x hW),
      (∀ a ∈ 𝔞, Ideal.Quotient.mk (nIdeal N : Ideal (SSEnd x hW)) a * z = 0) ∧
        (e z : GeomPt (shortW x.1 x.2)) = R := by
  have hnat : ∀ (n : ℕ) (R : GeomPt (shortW x.1 x.2)), actO x hW (n : SSEnd x hW) R = n • R :=
    fun n R => by
      simp only [actO, map_natCast]; rfl
  have e0 : (e 0 : GeomPt (shortW x.1 x.2)) = 0 := by
    have := he 0 0
    rw [map_zero, zero_mul] at this
    rw [this]
    simp only [actO, map_zero]; rfl
  have einj : ∀ z, (e z : GeomPt (shortW x.1 x.2)) = 0 → z = 0 := fun z hz =>
    e.injective (Subtype.ext (hz.trans e0.symm))
  constructor
  · intro hR
    have hRN : N • R = 0 := by
      rw [← hnat]; exact hR _ hN𝔞
    refine ⟨e.symm ⟨R, hRN⟩, fun a ha => einj _ ?_, by simp⟩
    rw [he]
    simpa using hR a ha
  · rintro ⟨z, hz, rfl⟩ a ha
    rw [← he, hz a ha]
    exact e0

end FSS

end RamanujanPetersson
