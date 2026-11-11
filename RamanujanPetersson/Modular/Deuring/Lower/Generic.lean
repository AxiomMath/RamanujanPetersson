module

public import RamanujanPetersson.Modular.Deuring.Lower.FrobFactor
public import RamanujanPetersson.Modular.Deuring.SupersingularMass.Aut
public import RamanujanPetersson.Modular.Deuring.SupersingularMass.J
public import RamanujanPetersson.Modular.Deuring.Bridge.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Units
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular

/-!
# Traces of supersingular curves with `j ≠ 0, 1728` over a field of order `p^{2m}`

Let `F` be a finite field of characteristic `p ≠ 2, 3` with `#F = p^{2m}`, `m ≥ 1`. A supersingular
nonsingular curve `y² = x³ + ax + b` over `F` with `a ≠ 0` and `b ≠ 0` has trace of Frobenius `2pᵐ`
or `-2pᵐ`.

## Main results

* `SS3.scalar_charpoly`: if the Frobenius endomorphism is multiplication by `c ∈ ℤ`, then
  `c² - a_W c + #F = 0`.
* `SS3.trace_eq_pm_of_ss_generic`: the trace is `2pᵐ` or `-2pᵐ`.
-/

@[expose] public section

open TauCeti TauCeti.Isogeny

namespace RamanujanPetersson.SS3


/-- If the Frobenius endomorphism of the elliptic curve `W` over the finite field `F` is `c • 1` in
`Hom W.toAffine W.toAffine` (`c ∈ ℤ`), then `c * c - W.frobeniusTrace * c + #F = 0`. -/
theorem scalar_charpoly {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F)
    [W.IsElliptic] (c : ℤ)
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) = c • (1 : Hom W.toAffine W.toAffine)) :
    c * c - W.frobeniusTrace * c + (Nat.card F : ℤ) = 0 := by
  have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
  rw [← Hom.mul_def, hπ, show Hom.id W.toAffine = (1 : Hom W.toAffine W.toAffine) from rfl] at h
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  have h0 :
      ((c * c - W.frobeniusTrace * c + (Nat.card F : ℤ) : ℤ) : Hom W.toAffine W.toAffine) = 0 := by
    push_cast
    rw [h]
    abel
  exact_mod_cast h0

/-- Let `F` be a finite field of characteristic `p` with `2 ≠ 0`, `3 ≠ 0` in `F` and
`#F = p ^ (2 * m)`, `m ≠ 0`. If `y² = x³ + ax + b` is nonsingular with `a ≠ 0`, `b ≠ 0` and
`p ∣ traceFrob (shortW a b)` (supersingular), its trace of Frobenius is `2pᵐ` or `-2pᵐ`. -/
theorem trace_eq_pm_of_ss_generic {F : Type*} [Field F] [Fintype F]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (m : ℕ)
    (hm : m ≠ 0) (hcard : Fintype.card F = p ^ (2 * m)) (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) (hdvd : (p : ℤ) ∣ traceFrob (shortW a b)) :
    traceFrob (shortW a b) = 2 * (p : ℤ) ^ m ∨ traceFrob (shortW a b) = -(2 * (p : ℤ) ^ m) := by
  classical
  have : (shortW a b).IsElliptic := shortW_isElliptic h2 a b h
  have : ExpChar F p := ExpChar.prime hp.out
  have : Finite F := inferInstance
  set W := shortW a b with hW
  have hss : W.IsSupersingular p := by
    rw [WeierstrassCurve.isSupersingular_iff_dvd_frobeniusTrace, ← traceFrob_eq_frobeniusTrace]
    exact hdvd
  have hne : ((p : ℤ) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  set φ := mulByIntIsogenyOfNeZero W.toAffine hne with hφ
  have hsep : φ.separableDegree = 1 :=
    (WeierstrassCurve.isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one
      (p := p) (W := W) hm).1 hss
  have hpi := (separableDegree_eq_one_iff_isPurelyInseparable φ).1 hsep
  have hdeg : φ.degree = Nat.card F := by
    rw [hφ, degree_mulByIntIsogenyOfNeZero, Nat.card_eq_fintype_card, hcard]
    rw [Int.natAbs_pow, Int.natAbs_natCast, ← pow_mul, mul_comm]
  obtain ⟨ι, hι1, hι⟩ := SS.exists_comp_frobenius_eq_of_purelyInseparable p W φ hpi hdeg
  set π : Hom W.toAffine W.toAffine := Hom.ofIsogeny (frobeniusIsogeny W.toAffine) with hπ
  set e : Hom W.toAffine W.toAffine := Hom.ofIsogeny ι with he
  have hep : e * π = ((p : ℤ) ^ m) • (1 : Hom W.toAffine W.toAffine) := by
    rw [he, hπ, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny, hι, hφ]
    change Hom.ofIsogeny (mulByIntIsogeny _ _) = _
    rw [ofIsogeny_mulByIntIsogeny, Hom.one_def]
  have heu : IsUnit e := by
    rw [he, Hom.isUnit_iff_degree_eq_one, Hom.degree_ofIsogeny]; exact hι1
  have hgeA : 2 ≤ autCard (a, b) := by
    have : ({1, -1} : Finset Fˣ) ⊆
        Finset.univ.filter (fun u : Fˣ => scaleAB u (a, b) = (a, b)) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hu with rfl | rfl
      · simp [scaleAB]
      · simp only [scaleAB, Prod.mk.injEq]
        exact ⟨by norm_num, by norm_num⟩
    have hne : (1 : Fˣ) ≠ -1 := by
      intro h1
      have := congrArg Units.val h1
      simp only [Units.val_one, Units.val_neg] at this
      apply h2
      linear_combination this
    have hc := Finset.card_le_card this
    rw [Finset.card_pair hne] at hc
    exact hc
  have hleA : autCard (a, b) ≤ 2 := by
    have := autCard_le (a, b) (Or.inl ha)
    simpa [ha, hb] using this
  have hcardU : Nat.card (Hom W.toAffine W.toAffine)ˣ = 2 := by
    rw [← autCard_eq_card_units h2 h3 (a, b) h]; omega
  have hunits : ∀ u : (Hom W.toAffine W.toAffine)ˣ, u = 1 ∨ u = -1 := by
    intro u
    have hfin : Finite (Hom W.toAffine W.toAffine)ˣ := Nat.finite_of_card_ne_zero (by omega)
    let := Fintype.ofFinite (Hom W.toAffine W.toAffine)ˣ
    have h1 : (1 : (Hom W.toAffine W.toAffine)ˣ) ≠ -1 := by
      intro h1
      have := congrArg Units.val h1
      simp only [Units.val_one, Units.val_neg] at this
      rw [eq_neg_iff_add_eq_zero, one_add_one_eq_two] at this
      exact two_ne_zero this
    by_contra hcon
    push Not at hcon
    have h3 : ({u, 1, -1} : Finset (Hom W.toAffine W.toAffine)ˣ).card = 3 := by
      rw [Finset.card_eq_three]
      exact ⟨u, 1, -1, hcon.1, hcon.2, h1, rfl⟩
    have := Finset.card_le_univ ({u, 1, -1} : Finset (Hom W.toAffine W.toAffine)ˣ)
    rw [h3, ← Nat.card_eq_fintype_card, hcardU] at this
    omega
  obtain ⟨u, hu⟩ := heu
  set r : ℤ := (p : ℤ) ^ m with hr
  have hr0 : r ≠ 0 := hne
  have hcardr : (Nat.card F : ℤ) = r * r := by
    rw [Nat.card_eq_fintype_card, hcard, hr, ← pow_add, ← two_mul]; push_cast; ring
  have ht : traceFrob W = W.frobeniusTrace := traceFrob_eq_frobeniusTrace W
  rcases hunits u with rfl | rfl
  · have hπr : π = r • (1 : Hom W.toAffine W.toAffine) := by
      have := hep
      rw [← hu] at this
      simpa using this
    have h := scalar_charpoly W r hπr
    rw [hcardr, ← ht] at h
    left
    have : r * (2 * r - traceFrob W) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left hr0
    linear_combination -this
  · have hπr : π = (-r) • (1 : Hom W.toAffine W.toAffine) := by
      have := hep
      rw [← hu] at this
      simp only [Units.val_neg, Units.val_one, neg_mul, one_mul] at this
      rw [neg_smul]
      exact neg_eq_iff_eq_neg.1 this
    have h := scalar_charpoly W (-r) hπr
    rw [hcardr, ← ht] at h
    right
    have : r * (2 * r + traceFrob W) = 0 := by linear_combination h
    have := (mul_eq_zero.1 this).resolve_left hr0
    linear_combination this

end RamanujanPetersson.SS3
