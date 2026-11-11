module

public import RamanujanPetersson.EllipticCurve.Hasse.ProjHeight
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Height of a symmetric product of two projective points

`sym2 u w = (u₀w₀, u₀w₁ + u₁w₀, u₁w₁)` (up to sign, the coefficients of `(u₁Z - u₀)(w₁Z - w₀)`).
Over `F(T)`, `projHeight (sym2 u w) = projHeight u + projHeight w` (Gauss's lemma for the degree).

## Main definitions

* `sym2`: the symmetric product of two vectors of length `2`.

## Main results

* `sym2_primitive`: the symmetric product of two primitive polynomial pairs is primitive.
* `maxDeg_sym2`: `maxDeg (sym2 a b) = maxDeg a + maxDeg b` for nonzero polynomial pairs.
* `projHeight_sym2`: `projHeight (sym2 u w) = projHeight u + projHeight w`.
-/

@[expose] public section

namespace RamanujanPetersson.Hasse

open Polynomial

variable {F : Type*} [Field F]

/-- `(u₀w₀, u₀w₁ + u₁w₀, u₁w₁)`, projectively `(x y, x + y, 1)` for `x = u₀/u₁`, `y = w₀/w₁`. -/
def sym2 {R : Type*} [CommRing R] (u w : Fin 2 → R) : Fin 3 → R :=
  ![u 0 * w 0, u 0 * w 1 + u 1 * w 0, u 1 * w 1]

/-- `sym2 (l • u) w = l • sym2 u w`. -/
theorem sym2_smul_left {R : Type*} [CommRing R] (l : R) (u w : Fin 2 → R) :
    sym2 (l • u) w = l • sym2 u w := by
  ext i; fin_cases i <;> simp [sym2] <;> ring

/-- `sym2 u (l • w) = l • sym2 u w`. -/
theorem sym2_smul_right {R : Type*} [CommRing R] (l : R) (u w : Fin 2 → R) :
    sym2 u (l • w) = l • sym2 u w := by
  ext i; fin_cases i <;> simp [sym2] <;> ring

/-- Over a field, `sym2 u w ≠ 0` for nonzero `u` and `w`. -/
theorem sym2_ne_zero {K : Type*} [Field K] (u w : Fin 2 → K) (hu : u ≠ 0) (hw : w ≠ 0) :
    sym2 u w ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [sym2, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  have hu' : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra hc; push Not at hc; exact hu (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
  have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 := by
    by_contra hc; push Not at hc; exact hw (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
  rcases h0 with h0 | h0 <;> rcases h2 with h2 | h2 <;> grind

/-- Two polynomials whose common divisors are units are coprime. -/
theorem isCoprime_of_primitive (x y : F[X]) (h : ∀ g : F[X], g ∣ x → g ∣ y → IsUnit g) :
    IsCoprime x y := by
  classical
  have hg := h _ (EuclideanDomain.gcd_dvd_left x y) (EuclideanDomain.gcd_dvd_right x y)
  obtain ⟨u, hu⟩ := hg
  refine ⟨EuclideanDomain.gcdA x y * ↑u⁻¹, EuclideanDomain.gcdB x y * ↑u⁻¹, ?_⟩
  have := EuclideanDomain.gcd_eq_gcd_ab x y
  calc EuclideanDomain.gcdA x y * ↑u⁻¹ * x + EuclideanDomain.gcdB x y * ↑u⁻¹ * y
      = (x * EuclideanDomain.gcdA x y + y * EuclideanDomain.gcdB x y) * ↑u⁻¹ := by ring
    _ = 1 := by rw [← this, ← hu]; simp

/-- If the entries of each of the polynomial pairs `a`, `b` have only units as common divisors,
then so do the entries of `sym2 a b`. -/
theorem sym2_primitive (a b : Fin 2 → F[X])
    (ha : ∀ g : F[X], (∀ i, g ∣ a i) → IsUnit g) (hb : ∀ g : F[X], (∀ i, g ∣ b i) → IsUnit g) :
    ∀ g : F[X], (∀ i, g ∣ sym2 a b i) → IsUnit g := by
  intro g hg
  by_contra hng
  obtain ⟨π, hπ, hπg⟩ : ∃ π : F[X], Prime π ∧ π ∣ g := by
    by_cases hg0 : g = 0
    · exact ⟨X, Polynomial.prime_X, hg0 ▸ dvd_zero _⟩
    · obtain ⟨π, hπ, hπg⟩ := WfDvdMonoid.exists_irreducible_factor hng hg0
      exact ⟨π, hπ.prime, hπg⟩
  have e0 : π ∣ a 0 * b 0 := hπg.trans (hg 0)
  have e1 : π ∣ a 0 * b 1 + a 1 * b 0 := hπg.trans (hg 1)
  have e2 : π ∣ a 1 * b 1 := hπg.trans (hg 2)
  have hA : ¬ (π ∣ a 0 ∧ π ∣ a 1) := fun h =>
    hπ.not_isUnit (ha π fun i => by fin_cases i <;> simp [h.1, h.2])
  have hB : ¬ (π ∣ b 0 ∧ π ∣ b 1) := fun h =>
    hπ.not_isUnit (hb π fun i => by fin_cases i <;> simp [h.1, h.2])
  rcases hπ.dvd_or_dvd e0 with h0 | h0 <;> rcases hπ.dvd_or_dvd e2 with h2 | h2
  · exact hA ⟨h0, h2⟩
  · have : π ∣ a 1 * b 0 := by
      have := (dvd_sub e1 (h0.mul_right (b 1)))
      simpa using this
    rcases hπ.dvd_or_dvd this with h3 | h3
    · exact hA ⟨h0, h3⟩
    · exact hB ⟨h3, h2⟩
  · have : π ∣ a 0 * b 1 := by
      have := (dvd_sub e1 (h2.mul_left (a 1) |> fun _ => (h0.mul_left (a 1))))
      simpa using this
    rcases hπ.dvd_or_dvd this with h3 | h3
    · exact hA ⟨h3, h2⟩
    · exact hB ⟨h0, h3⟩
  · exact hB ⟨h0, h2⟩

/-- Each entry of a polynomial vector has degree at most `maxDeg`. -/
theorem natDegree_le_maxDeg {ι : Type*} [Fintype ι] (a : ι → F[X]) (i : ι) :
    (a i).natDegree ≤ maxDeg a := Finset.le_sup (f := fun i => (a i).natDegree) (Finset.mem_univ i)

/-- A nonzero pair `a` of polynomials has a nonzero entry of degree `maxDeg a`. -/
theorem exists_lead (a : Fin 2 → F[X]) (ha : a ≠ 0) :
    ∃ i, a i ≠ 0 ∧ (a i).natDegree = maxDeg a := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 2))
    Finset.univ_nonempty (fun i => (a i).natDegree)
  by_cases h : a i = 0
  · obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
      by_contra hc; push Not at hc; exact ha (funext hc)
    refine ⟨j, hj, le_antisymm (natDegree_le_maxDeg a j) ?_⟩
    have : maxDeg a = 0 := by simp only [maxDeg]; rw [hi, h]; simp
    omega
  · exact ⟨i, h, hi.symm⟩

/-- For nonzero pairs `a`, `b` of polynomials, `maxDeg (sym2 a b) = maxDeg a + maxDeg b`. -/
theorem maxDeg_sym2 (a b : Fin 2 → F[X]) (ha : a ≠ 0) (hb : b ≠ 0) :
    maxDeg (sym2 a b) = maxDeg a + maxDeg b := by
  set m := maxDeg a
  set n := maxDeg b
  have ham : ∀ i, (a i).natDegree ≤ m := natDegree_le_maxDeg a
  have hbn : ∀ i, (b i).natDegree ≤ n := natDegree_le_maxDeg b
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    fin_cases k
    · simp only [sym2]
      exact (natDegree_mul_le).trans (add_le_add (ham 0) (hbn 0))
    · simp only [sym2]
      exact (natDegree_add_le _ _).trans (max_le
        (natDegree_mul_le.trans (add_le_add (ham 0) (hbn 1)))
        (natDegree_mul_le.trans (add_le_add (ham 1) (hbn 0))))
    · simp only [sym2]
      exact (natDegree_mul_le).trans (add_le_add (ham 1) (hbn 1))
  · obtain ⟨i, hai, hi⟩ := exists_lead a ha
    obtain ⟨j, hbj, hj⟩ := exists_lead b hb
    have hα : (fun i => (a i).coeff m) ≠ 0 := by
      intro h
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      have h' : (a i).coeff (a i).natDegree = 0 := by rw [hi]; exact this
      exact leadingCoeff_ne_zero.mpr hai h'
    have hβ : (fun i => (b i).coeff n) ≠ 0 := by
      intro h
      have := congrFun h j
      simp only [Pi.zero_apply] at this
      have h' : (b j).coeff (b j).natDegree = 0 := by rw [hj]; exact this
      exact leadingCoeff_ne_zero.mpr hbj h'
    have hne := sym2_ne_zero _ _ hα hβ
    obtain ⟨k, hk⟩ : ∃ k, sym2 (fun i => (a i).coeff m) (fun i => (b i).coeff n) k ≠ 0 := by
      by_contra hc; push Not at hc; exact hne (funext hc)
    have hcoeff : (sym2 a b k).coeff (m + n) =
        sym2 (fun i => (a i).coeff m) (fun i => (b i).coeff n) k := by
      fin_cases k
      · simp only [sym2]
        exact coeff_mul_add_eq_of_natDegree_le (ham 0) (hbn 0)
      · change (a 0 * b 1 + a 1 * b 0).coeff (m + n) =
          (a 0).coeff m * (b 1).coeff n + (a 1).coeff m * (b 0).coeff n
        rw [coeff_add, coeff_mul_add_eq_of_natDegree_le (ham 0) (hbn 1),
          coeff_mul_add_eq_of_natDegree_le (ham 1) (hbn 0)]
      · simp only [sym2]
        exact coeff_mul_add_eq_of_natDegree_le (ham 1) (hbn 1)
    rw [← hcoeff] at hk
    exact (le_natDegree_of_ne_zero hk).trans (natDegree_le_maxDeg _ k)

/-- Gauss's lemma for the projective height: for nonzero `u`, `w : Fin 2 → F(T)`,
`projHeight (sym2 u w) = projHeight u + projHeight w`. -/
theorem projHeight_sym2 (u w : Fin 2 → RatFunc F) (hu : u ≠ 0) (hw : w ≠ 0) :
    projHeight (sym2 u w) = projHeight u + projHeight w := by
  obtain ⟨a, ⟨⟨l, hl, hua⟩, hpa⟩⟩ := exists_isProjRep u hu
  obtain ⟨b, ⟨⟨m, hm, hwb⟩, hpb⟩⟩ := exists_isProjRep w hw
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hu
    funext i
    simp [hua i]
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hw
    funext i
    simp [hwb i]
  have hcast : sym2 (fun i => algebraMap F[X] (RatFunc F) (a i))
      (fun i => algebraMap F[X] (RatFunc F) (b i)) =
      fun k => algebraMap F[X] (RatFunc F) (sym2 a b k) := by
    ext k; fin_cases k <;> simp [sym2]
  have hsym : sym2 u w = (l * m) • fun k => algebraMap F[X] (RatFunc F) (sym2 a b k) := by
    have hu' : u = l • fun i => algebraMap F[X] (RatFunc F) (a i) := funext hua
    have hw' : w = m • fun i => algebraMap F[X] (RatFunc F) (b i) := funext hwb
    rw [hu', hw', sym2_smul_left, sym2_smul_right, smul_smul, hcast]
  rw [projHeight_eq hu ⟨⟨l, hl, hua⟩, hpa⟩, projHeight_eq hw ⟨⟨m, hm, hwb⟩, hpb⟩,
    ← maxDeg_sym2 a b ha0 hb0]
  refine projHeight_eq (sym2_ne_zero u w hu hw) ⟨⟨l * m, mul_ne_zero hl hm, fun k => ?_⟩,
    sym2_primitive a b hpa hpb⟩
  rw [hsym]; rfl

end RamanujanPetersson.Hasse
