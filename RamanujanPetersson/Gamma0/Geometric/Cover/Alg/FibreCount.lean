module

public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.Roots
public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.Defs
public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.Arith
public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.Coprime
public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.InvSq

/-!
# Level points of a Tate normal form = good roots of `Φ_M`

Over a field `K`, let `tnf a b` be elliptic with `Q = (0,0)` of prime order `N₀ ≠ 2`, `N₀ ∣ N`, `N`
invertible in `K`, and `M = N / N₀`. The points `P` with `ord P = N` and `M P = Q` correspond (via
`x`) to the roots `x ∈ K` of `Φ_M` at which no `g_ℓ = Φ_{M/ℓ} - x(ℓ' Q) ΨSq_{M/ℓ}` vanishes (`ℓ` a
prime factor of `M`, `ℓ ≠ N₀`, `ℓ ℓ' ≡ 1 mod N₀`).

## Main definitions

* `badPrimes`: the primes `ℓ ∣ M` with `ℓ ≠ N₀`.
* `GoodRoot`: a root of `Φ_M` at which no `g_ℓ` vanishes.

## Main results

* `card_levelPoints_eq_card_goodRoots`: the number of points `P` with `ord P = N` and `M P = Q` is
  the number of good roots of `Φ_M`.
* `separable_Φ_level`: `Φ_M` is separable.
* `levG_dvd_Φ_level`: `g_ℓ ∣ Φ_M`.
* `exists_goodRoot`: over an algebraically closed field, `Φ_M` has a good root.
-/

@[expose] public noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace RamanujanPeterssonGeneral

/-- The primes `ℓ` dividing `M = N / N₀` with `ℓ ≠ N₀`. -/
def badPrimes (N₀ N : ℕ) : Finset ℕ := (N / N₀).primeFactors.erase N₀

/-- `x` is a root of `Φ_M`, `M = N / N₀`, at which no `Φ_{M/ℓ} - c ℓ · ΨSq_{M/ℓ}` with
`ℓ ∈ badPrimes N₀ N` vanishes. -/
def GoodRoot {K : Type} [Field K] (a b : K) (N₀ N : ℕ) (c : ℕ → K) (x : K) : Prop :=
  ((tnf a b).Φ ((N / N₀ : ℕ) : ℤ)).eval x = 0 ∧
    ∀ ℓ ∈ badPrimes N₀ N, (((tnf a b).Φ ((N / N₀ / ℓ : ℕ) : ℤ)) -
      C (c ℓ) * (tnf a b).ΨSq ((N / N₀ / ℓ : ℕ) : ℤ)).eval x ≠ 0

variable {K : Type} [Field K] [DecidableEq K] (a b : K) (h : (tnf a b).Δ ≠ 0)

/-- If `N ≠ 0` in `K` and `d ∣ N`, then `d ≠ 0` in `K`. -/
theorem cast_ne_zero_of_dvd' {K : Type} [Field K] {N d : ℕ} (hN : (N : K) ≠ 0) (hd : d ∣ N) :
    (d : K) ≠ 0 := by
  rintro h
  obtain ⟨e, rfl⟩ := hd
  apply hN
  rw [Nat.cast_mul, h, zero_mul]

/-- If `N₀ ∣ N`, an element `ℓ` of `badPrimes N₀ N` is a prime, different from `N₀`, dividing
`N / N₀`. -/
theorem mem_badPrimes {N₀ N ℓ : ℕ} (hN : N₀ ∣ N) (hℓ : ℓ ∈ badPrimes N₀ N) :
    ℓ.Prime ∧ ℓ ≠ N₀ ∧ ℓ ∣ N / N₀ := by
  simp only [badPrimes, Finset.mem_erase, Nat.mem_primeFactors] at hℓ
  exact ⟨hℓ.2.1, hℓ.1, hℓ.2.2.1⟩

/-- `tnf a b` with nonzero discriminant is elliptic. -/
theorem tnf_isElliptic' {K : Type} [Field K] (a b : K) (h : (tnf a b).Δ ≠ 0) :
    (tnf a b).IsElliptic := ⟨isUnit_iff_ne_zero.mpr h⟩

/-- For `ℓ ∈ badPrimes`, the point `R₀ = ℓ'Q` is an affine point with `2 R₀ ≠ 0` and `ℓ R₀ = Q`. -/
theorem exists_ellPoint (N₀ : ℕ) (hN₀ : N₀.Prime) (h2 : N₀ ≠ 2)
    (hord : addOrderOf (tnfOrigin a b h) = N₀) {N ℓ : ℕ} (hN : N₀ ∣ N) (hℓ : ℓ ∈ badPrimes N₀ N) :
    ∃ (x₀ y₀ : K) (h₀ : (tnf a b).toAffine.Nonsingular x₀ y₀),
      invMod ℓ N₀ • tnfOrigin a b h = Point.some x₀ y₀ h₀ ∧
      2 • (Point.some x₀ y₀ h₀ : (tnf a b).toAffine.Point) ≠ 0 ∧
      ℓ • (Point.some x₀ y₀ h₀ : (tnf a b).toAffine.Point) = tnfOrigin a b h := by
  obtain ⟨hp, hne, -⟩ := mem_badPrimes hN hℓ
  have hk : ¬ N₀ ∣ invMod ℓ N₀ := not_dvd_invMod hN₀ hp hne
  have hR : invMod ℓ N₀ • tnfOrigin a b h ≠ 0 := by
    rw [Ne, nsmul_eq_zero_iff_of_addOrderOf hord]; exact hk
  rcases hRR : invMod ℓ N₀ • tnfOrigin a b h with _ | ⟨x₀, y₀, h₀⟩
  · exact absurd hRR hR
  · refine ⟨x₀, y₀, h₀, rfl, ?_, ?_⟩
    · rw [← hRR]; exact two_nsmul_nsmul_ne_zero hN₀ h2 hord hk
    · rw [← hRR, ← mul_nsmul']
      exact mul_invMod_nsmul hN₀ hp hne _ ((nsmul_eq_zero_iff_of_addOrderOf hord N₀).mpr dvd_rfl)

section Link

variable (N₀ : ℕ) (hN₀ : N₀.Prime) (h2 : N₀ ≠ 2) (hord : addOrderOf (tnfOrigin a b h) = N₀)
  {N : ℕ} (hN : N₀ ∣ N) (hNK : (N : K) ≠ 0)

include hN₀ h2 hord hN hNK

/-- If `Q = (0, 0)` has prime order `N₀ ≠ 2`, then `2 • Q ≠ 0`. -/
theorem Q_two_ne : 2 • (tnfOrigin a b h) ≠ 0 := by
  simpa using two_nsmul_nsmul_ne_zero hN₀ h2 hord (k := 1)
    (fun hd => hN₀.one_lt.ne' (Nat.dvd_one.mp hd))

/-- If `Q = (0, 0)` has prime order `N₀`, then `Q ≠ 0`. -/
theorem Q_ne : tnfOrigin a b h ≠ 0 := by
  intro h0
  have := (nsmul_eq_zero_iff_of_addOrderOf hord 1).mp (by rw [one_nsmul]; exact h0)
  exact hN₀.one_lt.ne' (Nat.dvd_one.mp this)

/-- If `Q = (0, 0)` has order `N₀`, then `N₀ • Q = 0`. -/
theorem Q_nsmul : N₀ • (tnfOrigin a b h) = 0 := (nsmul_eq_zero_iff_of_addOrderOf hord N₀).mpr dvd_rfl

/-- `g_ℓ(x) = 0` iff `(M/ℓ) P = ℓ' Q`, for `P = (x, y)` with `M P = Q`. -/
theorem link (ℓ : ℕ) (hℓ : ℓ ∈ badPrimes N₀ N) (c : K)
    (hc : c = Point.xCoord (invMod ℓ N₀ • tnfOrigin a b h)) {x y : K}
    (hxy : (tnf a b).toAffine.Nonsingular x y)
    (hMP : (N / N₀) • (Point.some x y hxy : (tnf a b).toAffine.Point) = tnfOrigin a b h) :
    (((tnf a b).Φ ((N / N₀ / ℓ : ℕ) : ℤ)) - C c * (tnf a b).ΨSq ((N / N₀ / ℓ : ℕ) : ℤ)).eval x = 0 ↔
      (N / N₀ / ℓ) • (Point.some x y hxy : (tnf a b).toAffine.Point) = invMod ℓ N₀ • tnfOrigin a b h := by
  haveI := tnf_isElliptic' a b h
  obtain ⟨hp, hne, hℓM⟩ := mem_badPrimes hN hℓ
  obtain ⟨x₀, y₀, h₀, hR, h2R, hℓR⟩ := exists_ellPoint a b h N₀ hN₀ h2 hord hN hℓ
  have hc' : c = x₀ := by rw [hc, hR, Point.xCoord_some]
  subst hc'
  have hmul : ℓ * (N / N₀ / ℓ) = N / N₀ := Nat.mul_div_cancel' hℓM
  constructor
  · intro hz
    have hm : ((N / N₀ / ℓ : ℕ) : K) ≠ 0 :=
      cast_ne_zero_of_dvd' hNK ((Nat.div_dvd_of_dvd hℓM).trans (Nat.div_dvd_of_dvd hN))
    obtain ⟨y', hy', hP'⟩ := (eval_Φ_sub_eq_zero_iff (tnf a b) hm h₀ h2R x).mp hz
    have hMP' : (N / N₀) • (Point.some x y' hy' : (tnf a b).toAffine.Point) = tnfOrigin a b h := by
      rw [← hmul, mul_smul, hP', hℓR]
    have heq := eq_of_xCoord_eq (tnf a b) (m := N / N₀) (tnf_nonsingular_zero a b h)
      (Q_two_ne a b h N₀ hN₀ h2 hord hN hNK) hMP hMP' (by simp [Point.xCoord_some])
    rw [heq, hP', hR]
  · intro hP
    rw [hR] at hP
    exact eval_Φ_sub_eq_zero_of_nsmul (tnf a b) hxy h₀ _ hP

/-- For `P` with `M • P = Q`, `P` has exact order `N` iff `(M / ℓ) • P ≠ ℓ' • Q` for every
`ℓ ∈ badPrimes N₀ N`, where `ℓ' = invMod ℓ N₀`. -/
theorem addOrderOf_eq_iff (P : (tnf a b).toAffine.Point) (hMP : (N / N₀) • P = tnfOrigin a b h) :
    addOrderOf P = N ↔ ∀ ℓ ∈ badPrimes N₀ N, ¬ ((N / N₀ / ℓ) • P = invMod ℓ N₀ • tnfOrigin a b h) := by
  have hNM : N = N₀ * (N / N₀) := (Nat.mul_div_cancel' hN).symm
  have hN0 : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hNK)
  have hQ0 := Q_ne a b h N₀ hN₀ h2 hord hN hNK
  have hQN : N₀ • (tnfOrigin a b h) = 0 := Q_nsmul a b h N₀ hN₀ h2 hord hN hNK
  have hNP : N • P = 0 := by
    conv_lhs => rw [hNM, mul_nsmul', hMP]
    exact hQN
  constructor
  · intro hP ℓ hℓ hbad
    obtain ⟨hp, hne, hℓM⟩ := mem_badPrimes hN hℓ
    have hdiv : N / ℓ = N₀ * (N / N₀ / ℓ) := by
      rw [← Nat.mul_div_assoc _ hℓM, Nat.mul_div_cancel' hN]
    have hℓN : ℓ ∣ N := hℓM.trans (Nat.div_dvd_of_dvd hN)
    have hz : (N / ℓ) • P = 0 := by
      rw [hdiv, mul_nsmul', hbad, smul_comm, hQN, smul_zero]
    have hdvd : N ∣ N / ℓ := by
      have := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
      rwa [hP] at this
    have hpos : 0 < N / ℓ := Nat.div_pos (Nat.le_of_dvd hN0 hℓN) hp.pos
    exact absurd (Nat.le_of_dvd hpos hdvd) (not_le.mpr (Nat.div_lt_self hN0 hp.one_lt))
  · intro hall
    refine addOrderOf_eq_of_nsmul_and_div_prime_nsmul hN0 hNP fun ℓ hℓ hℓN hz => ?_
    by_cases hℓ0 : ℓ = N₀
    · subst hℓ0
      rw [hMP] at hz
      exact hQ0 hz
    · have hM0 : N / N₀ ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hNM; omega
      have hℓM : ℓ ∣ N / N₀ := by
        have h' : ℓ ∣ N₀ * (N / N₀) := by rwa [Nat.mul_div_cancel' hN]
        rcases (Nat.Prime.dvd_mul hℓ).mp h' with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ hN₀).mp h) hℓ0
        · exact h
      have hmem : ℓ ∈ badPrimes N₀ N :=
        Finset.mem_erase.mpr ⟨hℓ0, Nat.mem_primeFactors.mpr ⟨hℓ, hℓM, hM0⟩⟩
      apply hall ℓ hmem
      have hdiv : N / ℓ = N₀ * (N / N₀ / ℓ) := by
        rw [← Nat.mul_div_assoc _ hℓM, Nat.mul_div_cancel' hN]
      have hT : N₀ • ((N / N₀ / ℓ) • P) = 0 := by rw [← mul_nsmul', ← hdiv]; exact hz
      have hℓT : ℓ • ((N / N₀ / ℓ) • P) = tnfOrigin a b h := by
        rw [← mul_nsmul', Nat.mul_div_cancel' hℓM, hMP]
      have := mul_invMod_nsmul hN₀ hℓ hℓ0 ((N / N₀ / ℓ) • P) hT
      rw [mul_comm ℓ (invMod ℓ N₀), mul_nsmul', hℓT] at this
      exact this.symm

end Link

/-- If `Q = (0, 0)` on the elliptic `tnf a b` has prime order `N₀ ≠ 2`, `N₀ ∣ N`, `N ≠ 0` in `K`,
and `c ℓ = x(ℓ' • Q)` for `ℓ ∈ badPrimes N₀ N`, then the number of points `P` with `ord P = N` and
`M • P = Q` equals the number of good roots of `Φ_M`. -/
theorem card_levelPoints_eq_card_goodRoots (N₀ : ℕ) (hN₀ : N₀.Prime) (h2 : N₀ ≠ 2)
    (hord : addOrderOf (tnfOrigin a b h) = N₀) (N : ℕ) (hN : N₀ ∣ N) (hNK : (N : K) ≠ 0)
    (c : ℕ → K) (hc : ∀ ℓ ∈ badPrimes N₀ N, c ℓ = Point.xCoord (invMod ℓ N₀ • tnfOrigin a b h)) :
    Nat.card {P : (tnf a b).toAffine.Point // addOrderOf P = N ∧ (N / N₀) • P = tnfOrigin a b h} =
      Nat.card {x : K // GoodRoot a b N₀ N c x} := by
  haveI := tnf_isElliptic' a b h
  classical
  have hQ0 := Q_ne a b h N₀ hN₀ h2 hord hN hNK
  have hQ2 := Q_two_ne a b h N₀ hN₀ h2 hord hN hNK
  have hMK : ((N / N₀ : ℕ) : K) ≠ 0 := cast_ne_zero_of_dvd' hNK (Nat.div_dvd_of_dvd hN)
  have hΦ : ∀ x : K, ((tnf a b).Φ ((N / N₀ : ℕ) : ℤ) - C (0 : K) * (tnf a b).ΨSq ((N / N₀ : ℕ) : ℤ)).eval x =
      ((tnf a b).Φ ((N / N₀ : ℕ) : ℤ)).eval x := fun x => by simp
  have hgood : ∀ P : {P : (tnf a b).toAffine.Point // addOrderOf P = N ∧ (N / N₀) • P = tnfOrigin a b h},
      GoodRoot a b N₀ N c (Point.xCoord P.1) := by
    rintro ⟨P, hP, hMP⟩
    show GoodRoot a b N₀ N c (Point.xCoord P)
    rcases P with _ | ⟨x, y, hxy⟩
    · exfalso
      have h0 : (N / N₀) • (0 : (tnf a b).toAffine.Point) = tnfOrigin a b h := hMP
      rw [smul_zero] at h0
      exact hQ0 h0.symm
    · rw [Point.xCoord_some]
      refine ⟨?_, fun ℓ hℓ hz => ?_⟩
      · rw [← hΦ]
        exact eval_Φ_sub_eq_zero_of_nsmul (tnf a b) hxy (tnf_nonsingular_zero a b h) _ hMP
      · have := (link a b h N₀ hN₀ h2 hord hN hNK ℓ hℓ (c ℓ) (hc ℓ hℓ) hxy hMP).mp hz
        exact (addOrderOf_eq_iff a b h N₀ hN₀ h2 hord hN hNK _ hMP).mp hP ℓ hℓ this
  refine Nat.card_congr (Equiv.ofBijective (fun P => ⟨Point.xCoord P.1, hgood P⟩) ⟨?_, ?_⟩)
  · rintro ⟨P₁, hP₁, hM₁⟩ ⟨P₂, hP₂, hM₂⟩ hPQ
    exact Subtype.ext (eq_of_xCoord_eq (tnf a b) (m := N / N₀) (tnf_nonsingular_zero a b h) hQ2 hM₁ hM₂
      (congrArg Subtype.val hPQ))
  · rintro ⟨x, hx1, hx2⟩
    rw [← hΦ] at hx1
    obtain ⟨y, hxy, hP⟩ := (eval_Φ_sub_eq_zero_iff (tnf a b) hMK (tnf_nonsingular_zero a b h) hQ2 x).mp hx1
    refine ⟨⟨Point.some x y hxy, ?_, hP⟩, ?_⟩
    · refine (addOrderOf_eq_iff a b h N₀ hN₀ h2 hord hN hNK _ hP).mpr fun ℓ hℓ hbad => hx2 ℓ hℓ ?_
      exact (link a b h N₀ hN₀ h2 hord hN hNK ℓ hℓ (c ℓ) (hc ℓ hℓ) hxy hP).mpr hbad
    · exact Subtype.ext (Point.xCoord_some hxy)

/-- If `Q = (0, 0)` on the elliptic `tnf a b` has prime order `N₀ ≠ 2`, `N₀ ∣ N` and `N ≠ 0` in
`K`, then `Φ_M` is separable, `M = N / N₀`. -/
theorem separable_Φ_level (N₀ : ℕ) (hN₀ : N₀.Prime) (h2 : N₀ ≠ 2)
    (hord : addOrderOf (tnfOrigin a b h) = N₀) (N : ℕ) (hN : N₀ ∣ N) (hNK : (N : K) ≠ 0) :
    ((tnf a b).Φ ((N / N₀ : ℕ) : ℤ)).Separable := by
  haveI := tnf_isElliptic' a b h
  have hdvd : N / N₀ ∣ N := Nat.div_dvd_of_dvd hN
  have hQ : 2 • (tnfOrigin a b h) ≠ 0 := by
    simpa using two_nsmul_nsmul_ne_zero hN₀ h2 hord (k := 1) (fun hd => hN₀.one_lt.ne' (Nat.dvd_one.mp hd))
  have := separable_Φ_sub (tnf a b) (m := N / N₀) (cast_ne_zero_of_dvd' hNK hdvd)
    (tnf_nonsingular_zero a b h) hQ
  simpa using this

/-- Under the hypotheses of `separable_Φ_level`, for `ℓ ∈ badPrimes N₀ N` and `c = x(ℓ' • Q)`,
`Φ_{M/ℓ} - c ΨSq_{M/ℓ}` divides `Φ_M`. -/
theorem levG_dvd_Φ_level (N₀ : ℕ) (hN₀ : N₀.Prime) (h2 : N₀ ≠ 2)
    (hord : addOrderOf (tnfOrigin a b h) = N₀) (N : ℕ) (hN : N₀ ∣ N) (hNK : (N : K) ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ ∈ badPrimes N₀ N) (c : K)
    (hc : c = Point.xCoord (invMod ℓ N₀ • tnfOrigin a b h)) :
    ((tnf a b).Φ ((N / N₀ / ℓ : ℕ) : ℤ) - C c * (tnf a b).ΨSq ((N / N₀ / ℓ : ℕ) : ℤ)) ∣
      (tnf a b).Φ ((N / N₀ : ℕ) : ℤ) := by
  haveI := tnf_isElliptic' a b h
  obtain ⟨hp, hne, hℓM⟩ := mem_badPrimes hN hℓ
  obtain ⟨x₀, y₀, h₀, hR, h2R, hℓR⟩ := exists_ellPoint a b h N₀ hN₀ h2 hord hN hℓ
  have hQ : 2 • (tnfOrigin a b h) ≠ 0 := by
    simpa using two_nsmul_nsmul_ne_zero hN₀ h2 hord (k := 1) (fun hd => hN₀.one_lt.ne' (Nat.dvd_one.mp hd))
  have hMdvd : N / N₀ ∣ N := Nat.div_dvd_of_dvd hN
  have hmul : ℓ * (N / N₀ / ℓ) = N / N₀ := Nat.mul_div_cancel' hℓM
  have := Φ_sub_dvd (tnf a b) (m := N / N₀ / ℓ) (ℓ := ℓ) (by rw [hmul]; exact cast_ne_zero_of_dvd' hNK hMdvd)
    h₀ (tnf_nonsingular_zero a b h) h2R hQ hℓR
  rw [hmul] at this
  have hc' : c = x₀ := by
    rw [hc, hR, Point.xCoord_some]
  subst hc'
  simpa using this

/-- Over an algebraically closed field, under the hypotheses of `separable_Φ_level`, `Φ_M` has a
good root for every choice of `c`. -/
theorem exists_goodRoot [IsAlgClosed K] (N₀ : ℕ) (hN₀ : N₀.Prime) (h2 : N₀ ≠ 2)
    (hord : addOrderOf (tnfOrigin a b h) = N₀) (N : ℕ) (hN : N₀ ∣ N) (hNK : (N : K) ≠ 0)
    (c : ℕ → K) : ∃ x, GoodRoot a b N₀ N c x := by
  classical
  haveI := tnf_isElliptic' a b h
  have hN0 : N ≠ 0 := by rintro rfl; simp at hNK
  have hNM : N = N₀ * (N / N₀) := (Nat.mul_div_cancel' hN).symm
  have hM0 : N / N₀ ≠ 0 := by intro h0; rw [h0, mul_zero] at hNM; exact hN0 hNM
  have hMK : ((N / N₀ : ℕ) : K) ≠ 0 := cast_ne_zero_of_dvd' hNK (Nat.div_dvd_of_dvd hN)
  have hsep := separable_Φ_level a b h N₀ hN₀ h2 hord N hN hNK
  have hmon := (tnf a b).monic_Φ_sub_C_mul_ΨSq ((N / N₀ : ℕ) : ℤ) 0
  have hφ : (tnf a b).Φ ((N / N₀ : ℕ) : ℤ) = (tnf a b).Φ ((N / N₀ : ℕ) : ℤ) - C 0 * (tnf a b).ΨSq ((N / N₀ : ℕ) : ℤ) := by simp
  have hφ0 : (tnf a b).Φ ((N / N₀ : ℕ) : ℤ) ≠ 0 := by rw [hφ]; exact hmon.ne_zero
  have hdeg : ((tnf a b).Φ ((N / N₀ : ℕ) : ℤ)).natDegree = (N / N₀) ^ 2 := by
    have := natDegree_Φ_sub' (tnf a b) hM0 (0 : K)
    simpa using this
  have hcard : (((tnf a b).Φ ((N / N₀ : ℕ) : ℤ)).roots.toFinset).card = (N / N₀) ^ 2 := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), IsAlgClosed.card_roots_eq_natDegree, hdeg]
  let g : ℕ → K[X] := fun ℓ => (tnf a b).Φ ((N / N₀ / ℓ : ℕ) : ℤ) - C (c ℓ) * (tnf a b).ΨSq ((N / N₀ / ℓ : ℕ) : ℤ)
  have hg0 : ∀ ℓ ∈ badPrimes N₀ N, g ℓ ≠ 0 := fun ℓ _ => ((tnf a b).monic_Φ_sub_C_mul_ΨSq _ _).ne_zero
  have hgdeg : ∀ ℓ ∈ badPrimes N₀ N, (g ℓ).natDegree = (N / N₀ / ℓ) ^ 2 := by
    intro ℓ hℓ
    obtain ⟨hp, hne, hℓM⟩ := mem_badPrimes hN hℓ
    have : N / N₀ / ℓ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hℓM) hp.pos).ne'
    exact natDegree_Φ_sub' (tnf a b) this (c ℓ)
  let B : Finset K := (badPrimes N₀ N).biUnion fun ℓ => (g ℓ).roots.toFinset
  have hB : B.card < (((tnf a b).Φ ((N / N₀ : ℕ) : ℤ)).roots.toFinset).card := by
    rw [hcard]
    have h1 : B.card ≤ ∑ ℓ ∈ badPrimes N₀ N, (g ℓ).roots.toFinset.card := Finset.card_biUnion_le
    have h2' : ∀ ℓ ∈ badPrimes N₀ N, (g ℓ).roots.toFinset.card ≤ (N / N₀ / ℓ) ^ 2 := fun ℓ hℓ =>
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (hgdeg ℓ hℓ).le)
    have h3 : ∑ ℓ ∈ badPrimes N₀ N, (N / N₀ / ℓ) ^ 2 < (N / N₀) ^ 2 :=
      sum_sq_div_lt (N / N₀) (Nat.one_le_iff_ne_zero.mpr hM0) _
        (fun ℓ hℓ => ⟨(mem_badPrimes hN hℓ).1, (mem_badPrimes hN hℓ).2.2⟩)
    exact lt_of_le_of_lt (h1.trans (Finset.sum_le_sum h2')) h3
  obtain ⟨x, hx, hxB⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
  refine ⟨x, ?_, fun ℓ hℓ hz => hxB ?_⟩
  · rwa [Multiset.mem_toFinset, mem_roots hφ0, IsRoot.def] at hx
  · exact Finset.mem_biUnion.mpr ⟨ℓ, hℓ, by rw [Multiset.mem_toFinset, mem_roots (hg0 ℓ hℓ), IsRoot.def]; exact hz⟩

/-- For `F = five` or `F = seven`, the point `(0, 0)` of the fibre at every field-valued point has
exact order `N₀`. -/
theorem _root_.RamanujanPeterssonGeneral.TateFamily.addOrderOf_originAt {p : ℕ} [Fact p.Prime]
    (F : TateFamily p) [Fact (F.disc ≠ 0)] (hF : F = five ∨ F = seven)
    {L : Type} [Field L] [DecidableEq L] (ν : baseRing F.disc →+* L) : addOrderOf (F.originAt ν) = F.N₀ := by
  classical
  have hΔ : (tnf (ν (algebraMap _ _ F.a)) (ν (algebraMap _ _ F.b))).Δ ≠ 0 := F.fibreAt_Δ ν
  have hb0 : ∀ a : L, (tnf a (0 : L)).Δ = 0 := fun a => by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, tnf]
  rcases hF with rfl | rfl
  · show addOrderOf (tnfOrigin _ _ hΔ) = 5
    rw [addOrderOf_tnfOrigin_eq_five_iff]
    have : (five : TateFamily p).b = (five : TateFamily p).a - 1 := by simp [five]
    simp only [this, map_sub, map_one]
  · show addOrderOf (tnfOrigin _ _ hΔ) = 7
    rw [addOrderOf_tnfOrigin_eq_seven_iff]
    set t : L := ν (algebraMap _ _ (Polynomial.X : (ZMod p)[X])) with ht
    have hA : ν (algebraMap _ _ (seven : TateFamily p).a) = 1 + t - t ^ 2 := by
      rw [show (seven : TateFamily p).a = 1 + Polynomial.X - Polynomial.X ^ 2 from rfl]
      simp only [map_add, map_sub, map_one, map_pow, ht]
    have hB : ν (algebraMap _ _ (seven : TateFamily p).b) = t ^ 2 - t ^ 3 := by
      rw [show (seven : TateFamily p).b = Polynomial.X ^ 2 - Polynomial.X ^ 3 from rfl]
      simp only [map_add, map_sub, map_one, map_pow, ht]
    refine ⟨t, ⟨hA, hB⟩, fun t' ⟨ha, hb⟩ => ?_⟩
    have hbne : t ^ 2 - t ^ 3 ≠ 0 := fun h0 => hΔ (by
      show (tnf _ _).Δ = 0
      rw [hB, h0]; exact hb0 _)
    have e1 : 1 + t - t ^ 2 = 1 + t' - t' ^ 2 := hA.symm.trans ha
    have e2 : t ^ 2 - t ^ 3 = t' ^ 2 - t' ^ 3 := hB.symm.trans hb
    have hq : (t - t') * (1 - t - t') = 0 := by linear_combination e1
    rcases mul_eq_zero.mp hq with h1 | h1
    · linear_combination -h1
    · have ht' : t' = 1 - t := by linear_combination -h1
      subst ht'
      have : t * (1 - t) * (2 * t - 1) = 0 := by linear_combination e2
      have hne : t * (1 - t) ≠ 0 := by
        intro h0; apply hbne; linear_combination t * h0
      have := (mul_eq_zero.mp this).resolve_left hne
      linear_combination -this

/-- For `F = five` or `F = seven` and `N₀ ∤ k`, there is `c ∈ F_p[T][1/Δ]` with
`ν c = x(k • (0, 0))` on the fibre at every field-valued point `ν`. -/
theorem _root_.RamanujanPeterssonGeneral.TateFamily.exists_xcoord_elem {p : ℕ} [Fact p.Prime]
    (F : TateFamily p) [Fact (F.disc ≠ 0)] (hF : F = five ∨ F = seven) (k : ℕ) (hk : ¬ F.N₀ ∣ k) :
    ∃ c : baseRing F.disc, ∀ (L : Type) [Field L] [DecidableEq L] (ν : baseRing F.disc →+* L),
      ν c = Point.xCoord (k • F.originAt ν) := by
  classical
  let X0 : baseRing F.disc := (F.curve.Φ (k : ℤ)).eval 0
  let D0 : baseRing F.disc := (F.curve.ΨSq (k : ℤ)).eval 0
  have hX : ∀ (L : Type) [Field L] (ν : baseRing F.disc →+* L),
      ν X0 = ((F.fibreAt ν).Φ (k : ℤ)).eval 0 := fun L _ ν => by
    rw [← F.curve_map_eq ν, WeierstrassCurve.map_Φ, eval_zero_map]
  have hD : ∀ (L : Type) [Field L] (ν : baseRing F.disc →+* L),
      ν D0 = ((F.fibreAt ν).ΨSq (k : ℤ)).eval 0 := fun L _ ν => by
    rw [← F.curve_map_eq ν, WeierstrassCurve.map_ΨSq, eval_zero_map]
  have hnsAll : ∀ (L : Type) [Field L] (ν : baseRing F.disc →+* L),
      (F.fibreAt ν).toAffine.Nonsingular 0 0 := fun L _ ν =>
    tnf_nonsingular_zero (ν (algebraMap _ _ F.a)) (ν (algebraMap _ _ F.b)) (F.fibreAt_Δ ν)
  have hDne : ∀ (L : Type) [Field L] (ν : baseRing F.disc →+* L), ν D0 ≠ 0 := by
    intro L _ ν
    classical
    have e : (k • (Point.some 0 0 (hnsAll L ν) : (F.fibreAt ν).toAffine.Point) = 0) ↔ F.N₀ ∣ k :=
      nsmul_eq_zero_iff_of_addOrderOf (F.addOrderOf_originAt hF ν) k
    haveI : (F.fibreAt ν).IsElliptic := tnf_isElliptic' _ _ (F.fibreAt_Δ ν)
    rw [hD, Ne, eval_ΨSq_eq_zero_iff_nsmul (F.fibreAt ν) (hnsAll L ν) k, e]
    exact hk
  obtain ⟨u, hu⟩ := isUnit_of_forall_field D0 hDne
  refine ⟨X0 * ↑u⁻¹, fun L _ _ ν => ?_⟩
  have hne := hDne L ν
  have hkne : k • F.originAt ν ≠ 0 := by
    rw [Ne, nsmul_eq_zero_iff_of_addOrderOf (F.addOrderOf_originAt hF ν)]; exact hk
  haveI : (F.fibreAt ν).IsElliptic := tnf_isElliptic' _ _ (F.fibreAt_Δ ν)
  rcases hkk : k • F.originAt ν with _ | ⟨x', y', hns'⟩
  · exact absurd hkk hkne
  · rw [Point.xCoord_some]
    have := mul_eval_ΨSq_eq_eval_Φ_nsmul (F.fibreAt ν) (hnsAll L ν) hns' k hkk
    rw [← hX, ← hD] at this
    have hν : ν ↑u = ν D0 := by rw [hu]
    rw [map_mul, map_units_inv, hν]
    field_simp
    linear_combination -this

end RamanujanPeterssonGeneral
