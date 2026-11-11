module

public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.UpAlg
public import RamanujanPetersson.Modular.Deuring.Lower.Volcano.Transport
public import RamanujanPetersson.Modular.Deuring.Waterhouse.Module
public import RamanujanPetersson.Modular.Deuring.Tate.LocalTate
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed

/-!
# Torsion points and endomorphism-stable lines of `E[ℓ]`

For an elliptic curve `W` over a finite field, `tors W N` is the group of geometric points killed
by `N`; it has `N²` elements when `N` is prime to the characteristic. Let `E_x` be an ordinary
curve whose endomorphism ring has a `ℤ`-basis `1, ω` with `ω² = s ω - m`, and `ℓ ≠ p` a prime. If
some `r ∈ ℤ` has `ℓ ∣ s - 2r` and `ℓ² ∣ r² - s r + m`, then `E_x[ℓ]` has a line stable under
`End_F(E_x)`.

## Main definitions

* `Up.tors`: the `N`-torsion of the geometric points of `W`.
* `Up.restrictTors`: the restriction of an additive map to the `N`-torsion.

## Main results

* `Up.card_tors`: `#W[N] = N²` for `N` prime to the characteristic.
* `Up.torsion_gen`: a generator `P` of `E_x[N]` with every point equal to `a P + b (ω - r) P`.
* `Up.gamma_sq`: `γ = ω - r` satisfies `γ² = (s - 2r) γ - (r² - s r + m)`.
* `Up.exists_stable_line_core`: a subgroup of order `ℓ` stable under `End_F(E_x)`.
* `nonsing_of_isElliptic`: an elliptic `shortW a b` has `4a³ + 27b² ≠ 0`.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson.Up

open TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- The `N`-torsion `{z | N • z = 0}` of the geometric points of `W`. -/
def tors (W : WeierstrassCurve F) [W.IsElliptic] (N : ℕ) : AddSubgroup (GeomPt W) where
  carrier := {z | (N : ℤ) • z = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_add, ha, hb, add_zero]
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *; rw [smul_neg, ha, neg_zero]

/-- `z ∈ tors W N` iff `N • z = 0`. -/
theorem mem_tors {W : WeierstrassCurve F} [W.IsElliptic] {N : ℕ} {z : GeomPt W} :
    z ∈ tors W N ↔ (N : ℤ) • z = 0 := Iff.rfl

/-- If `F` has characteristic `p` and `p ∤ N`, the `N`-torsion of the geometric points of `W` has
`N²` elements. -/
theorem card_tors (W : WeierstrassCurve F) [W.IsElliptic] {p : ℕ} [Fact p.Prime] [CharP F p]
    (N : ℕ) (hN : ¬ p ∣ N) : Nat.card (tors W N) = N ^ 2 := by
  classical
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have hchar : (((N : ℤ)) : AlgebraicClosure F) ≠ 0 := by
    intro h
    apply hN
    have : ((N : ℕ) : AlgebraicClosure F) = 0 := by exact_mod_cast h
    exact (CharP.cast_eq_zero_iff (AlgebraicClosure F) p N).1 this
  have := WeierstrassCurve.Affine.natCard_setOf_zsmul_eq_zero
    (W := W.toAffine.map (algebraMap F (AlgebraicClosure F))) hchar
  rw [Int.natAbs_natCast] at this
  exact this

/-- `(u + v A) P = u • P + v • A P` for an additive endomorphism `A` and `u v : ℤ`. -/
theorem end_comb_apply {G : Type*} [AddCommGroup G] (A : AddMonoid.End G) (u v : ℤ) (P : G) :
    ((u : AddMonoid.End G) + (v : AddMonoid.End G) * A) P = u • P + v • A P := by
  change ((u : AddMonoid.End G) P) + ((v : AddMonoid.End G) (A P)) = _
  rw [AddMonoid.End.intCast_apply, AddMonoid.End.intCast_apply]

/-- `(A - r) P = A P - r • P` for an additive endomorphism `A` and `r : ℤ`. -/
theorem end_sub_apply {G : Type*} [AddCommGroup G] (A : AddMonoid.End G) (r : ℤ) (P : G) :
    (A - (r : AddMonoid.End G)) P = A P - r • P := by
  change A P - (r : AddMonoid.End G) P = _
  rw [AddMonoid.End.intCast_apply]

/-- Let `E_x` be ordinary over a finite field of characteristic `p ≥ 5`, `1, ω` a `ℤ`-basis of its
endomorphism ring, `r : ℤ` and `N > 0` prime to `p`. There is a geometric point `P` with
`N • P = 0` such that every `z` with `N • z = 0` is `a • P + b • (ω - r) P` for some `a b : ℤ`. -/
theorem torsion_gen {p : ℕ} [Fact p.Prime] [ExpChar F p] (hp5 : 5 ≤ p) (x : F × F)
    [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p) (N : ℕ) (hN0 : 0 < N)
    (hNp : N.Coprime p) (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω)) (r : ℤ) :
    ∃ P : GeomPt (shortW x.1 x.2), (N : ℤ) • P = 0 ∧
      ∀ z : GeomPt (shortW x.1 x.2), (N : ℤ) • z = 0 →
        ∃ a b : ℤ, z = a • P +
          b • (actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) P := by
  obtain ⟨P, hP, hgen⟩ := exists_generator_torsion hp5 (shortW x.1 x.2) hW N hN0 hNp
  refine ⟨P, by simpa using hP, fun z hz => ?_⟩
  obtain ⟨α, hα⟩ := hgen z (by simpa using hz)
  obtain ⟨⟨u, v⟩, huv⟩ := hb.2 ((OrdinaryEnd.ringEquiv hW).symm α)
  set ε := OrdinaryEnd.ringEquiv hW with hε
  have hαe : α = (u : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) +
      (v : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) * ε ω := by
    have : α = ε (ε.symm α) := (ε.apply_symm_apply α).symm
    rw [this, ← huv]
    simp [coordMap]
  have hz : z = actEnd (shortW x.1 x.2) α P := by
    rw [← hα]; exact (Hom.pointMapHom_apply _ _).symm
  refine ⟨u + v * r, v, ?_⟩
  rw [hz, hαe, map_add, map_mul, map_intCast, map_intCast, map_sub, map_intCast]
  rw [end_comb_apply, end_sub_apply]
  simp [add_smul, smul_sub, mul_smul]

/-- If `ω² = s ω - m` in the endomorphism ring of the ordinary curve `E_x`, then `γ = ω - r` acts
on the geometric points of `E_x` with `γ (γ z) = (s - 2r) • γ z - (r² - s r + m) • z`. -/
theorem gamma_sq {p : ℕ} [Fact p.Prime] [ExpChar F p] (x : F × F) [(shortW x.1 x.2).IsElliptic]
    (hW : (shortW x.1 x.2).IsOrdinary p) (ω : OrdinaryEnd hW) (s m r : ℤ)
    (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW)) (z : GeomPt (shortW x.1 x.2)) :
    (actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _)))
        ((actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) z) =
      (s - 2 * r) • (actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) - (r : Hom _ _))) z -
        (r ^ 2 - s * r + m) • z := by
  set ε := OrdinaryEnd.ringEquiv hW with hε
  have hrel0 : (ω - (r : OrdinaryEnd hW)) * (ω - (r : OrdinaryEnd hW)) =
      ((s - 2 * r : ℤ) : OrdinaryEnd hW) * (ω - (r : OrdinaryEnd hW)) -
        ((r ^ 2 - s * r + m : ℤ) : OrdinaryEnd hW) := by
    push_cast
    linear_combination hω
  have hrel := congrArg ε hrel0
  simp only [map_mul, map_sub, map_intCast] at hrel
  have hact := congrArg (fun T => actEnd (shortW x.1 x.2) T z) hrel
  simp only [map_mul, map_sub, map_intCast] at hact
  rw [map_sub, map_intCast]
  set G := actEnd (shortW x.1 x.2) (ε ω) - (r : AddMonoid.End (GeomPt (shortW x.1 x.2))) with hG
  have h1 : (G * G) z = G (G z) := rfl
  have h2 : (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) * G) z =
      (s - 2 * r) • G z := by
    change ((s - 2 * r : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) (G z) = _
    rw [AddMonoid.End.intCast_apply]
  have h3 : (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) * G -
      ((r ^ 2 - s * r + m : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2)))) z =
      (s - 2 * r) • G z - (r ^ 2 - s * r + m) • z := by
    change (((s - 2 * r : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) * G) z -
      ((r ^ 2 - s * r + m : ℤ) : AddMonoid.End (GeomPt (shortW x.1 x.2))) z = _
    rw [h2, AddMonoid.End.intCast_apply]
  rw [← h1, hact, h3]

/-- Let `E_x` be ordinary over a finite field of characteristic `p ≥ 5`, `1, ω` a `ℤ`-basis of its
endomorphism ring with `ω² = s ω - m`, and `ℓ ≠ p` a prime. If `s - 2r = ℓ c` and
`r² - s r + m = ℓ² d`, some subgroup `G` of the geometric points of `E_x` with `Nat.card G = ℓ` is
stable under `End_F(E_x)`. -/
theorem exists_stable_line_core {p : ℕ} [Fact p.Prime] [CharP F p] [ExpChar F p] (hp5 : 5 ≤ p)
    (x : F × F) [(shortW x.1 x.2).IsElliptic] (hW : (shortW x.1 x.2).IsOrdinary p) (ℓ : ℕ)
    (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (ω : OrdinaryEnd hW) (hb : Function.Bijective (coordMap ω))
    (s m r c d : ℤ) (hω : ω ^ 2 = (s : OrdinaryEnd hW) * ω - (m : OrdinaryEnd hW))
    (hc : s - 2 * r = ℓ * c) (hd : r ^ 2 - s * r + m = (ℓ : ℤ) ^ 2 * d) :
    ∃ G : AddSubgroup (GeomPt (shortW x.1 x.2)), Nat.card G = ℓ ∧ EndStable x G := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hcop : ℓ.Coprime p := (Nat.coprime_primes hℓ Fact.out).2 hℓp
  obtain ⟨P, hP, hgen⟩ := torsion_gen hp5 x hW ℓ hℓ.pos hcop ω hb r
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = actEnd (shortW x.1 x.2) ((OrdinaryEnd.ringEquiv hW ω) -
      (r : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = γ P := ⟨_, rfl⟩
  have hℓQ : (ℓ : ℤ) • Q = 0 := by
    rw [hQ, ← map_zsmul, hP, map_zero]
  have hγQ : γ Q = 0 := by
    have h := gamma_sq x hW ω s m r hω P
    rw [← hγ, ← hQ, hc, hd] at h
    rw [h, mul_comm (ℓ : ℤ) c, mul_smul, hℓQ]
    have : ((ℓ : ℤ) ^ 2 * d) • P = 0 := by
      rw [show ((ℓ : ℤ) ^ 2 * d) = ((ℓ : ℤ) * d) * ℓ by ring, mul_smul, hP, smul_zero]
    rw [this]; simp
  have hQne : Q ≠ 0 := by
    intro hQ0
    have hsub : tors (shortW x.1 x.2) ℓ ≤ AddSubgroup.zmultiples P := by
      intro z hz
      obtain ⟨a, b, rfl⟩ := hgen z (mem_tors.1 hz)
      rw [← hγ, ← hQ, hQ0, smul_zero, add_zero]
      exact AddSubgroup.zsmul_mem_zmultiples P a
    have h4 : Nat.card (tors (shortW x.1 x.2) ℓ) = ℓ ^ 2 :=
      card_tors (shortW x.1 x.2) ℓ (fun h => hℓp ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 h).symm)
    have : Finite (tors (shortW x.1 x.2) ℓ) :=
      Nat.finite_of_card_ne_zero (by rw [h4]; exact pow_ne_zero 2 hℓ.ne_zero)
    have hfin : IsOfFinAddOrder P := by
      rw [isOfFinAddOrder_iff_nsmul_eq_zero]
      exact ⟨ℓ, hℓ.pos, by simpa using hP⟩
    have : Finite (AddSubgroup.zmultiples P) :=
      Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples]; exact (hfin.addOrderOf_pos).ne')
    have h1 : Nat.card (tors (shortW x.1 x.2) ℓ) ≤ Nat.card (AddSubgroup.zmultiples P) :=
      Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub) (AddSubgroup.inclusion_injective hsub)
    have h2 : Nat.card (AddSubgroup.zmultiples P) = addOrderOf P := Nat.card_zmultiples P
    have h3 : addOrderOf P ∣ ℓ := addOrderOf_dvd_of_nsmul_eq_zero (by simpa using hP)
    have := Nat.le_of_dvd hℓ.pos h3
    rw [h4, h2] at h1
    nlinarith [hℓ.two_le]
  refine ⟨AddSubgroup.zmultiples Q, ?_, ?_⟩
  · rw [Nat.card_zmultiples]
    exact addOrderOf_eq_prime (by simpa using hℓQ) hQne
  · intro α P' hP'
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hP'
    obtain ⟨⟨u, v⟩, huv⟩ := hb.2 ((OrdinaryEnd.ringEquiv hW).symm α)
    have hαe : α = (u : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) +
        (v : Hom (shortW x.1 x.2).toAffine (shortW x.1 x.2).toAffine) *
          OrdinaryEnd.ringEquiv hW ω := by
      have : α = OrdinaryEnd.ringEquiv hW ((OrdinaryEnd.ringEquiv hW).symm α) :=
        ((OrdinaryEnd.ringEquiv hW).apply_symm_apply α).symm
      rw [this, ← huv]
      simp [coordMap]
    have hωQ : actEnd (shortW x.1 x.2) (OrdinaryEnd.ringEquiv hW ω) Q = r • Q := by
      have : actEnd (shortW x.1 x.2) (OrdinaryEnd.ringEquiv hW ω) =
          γ + (r : AddMonoid.End (GeomPt (shortW x.1 x.2))) := by
        rw [hγ, map_sub, map_intCast]; abel
      rw [this]
      change γ Q + (r : AddMonoid.End (GeomPt (shortW x.1 x.2))) Q = _
      rw [hγQ, zero_add, AddMonoid.End.intCast_apply]
    change act α (k • Q) ∈ AddSubgroup.zmultiples Q
    have hactQ : act α Q = actEnd (shortW x.1 x.2) α Q := rfl
    rw [map_zsmul (act α) k Q, hactQ, hαe, map_add, map_mul, map_intCast, map_intCast]
    rw [end_comb_apply, hωQ, smul_smul]
    rw [← add_smul, smul_smul]
    exact AddSubgroup.zsmul_mem_zmultiples Q _

end RamanujanPetersson.Up


namespace RamanujanPetersson.Up

open TauCeti TauCeti.Isogeny Waterhouse

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [DecidableEq (AlgebraicClosure F)]

/-- The restriction `tors W N →+ tors W' N` of an additive map `f` between geometric points. -/
def restrictTors {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic] (f : GeomPt W →+ GeomPt W')
    (N : ℕ) : tors W N →+ tors W' N where
  toFun z := ⟨f z.1, by
    rw [mem_tors, ← map_zsmul, mem_tors.1 z.2, map_zero]⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

/-- `restrictTors f N z` is the point `f z`. -/
@[simp]
theorem restrictTors_coe {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (f : GeomPt W →+ GeomPt W') (N : ℕ) (z : tors W N) : (restrictTors f N z).1 = f z.1 := rfl

/-- Every element of `tors W N` is killed by `N`. -/
theorem tors_smul_zero {W : WeierstrassCurve F} [W.IsElliptic] (N : ℕ) (z : tors W N) :
    (N : ℤ) • z = 0 := by
  ext; simpa using mem_tors.1 z.2

end RamanujanPetersson.Up

namespace RamanujanPetersson

/-- If `shortW x.1 x.2` is elliptic, then `4 x.1³ + 27 x.2² ≠ 0`. -/
theorem nonsing_of_isElliptic {K : Type*} [Field K] (x : K × K) [(shortW x.1 x.2).IsElliptic] :
    4 * x.1 ^ 3 + 27 * x.2 ^ 2 ≠ 0 := by
  have hΔ : (shortW x.1 x.2).Δ = -16 * (4 * x.1 ^ 3 + 27 * x.2 ^ 2) := by
    simp only [shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hne : (shortW x.1 x.2).Δ ≠ 0 := (WeierstrassCurve.IsElliptic.isUnit (W := shortW x.1 x.2)).ne_zero
  intro h
  apply hne
  rw [hΔ, h, mul_zero]

end RamanujanPetersson
