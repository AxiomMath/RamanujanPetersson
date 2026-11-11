module

public import RamanujanPetersson.Gamma0.Geometric.Family
public import RamanujanPetersson.Gamma0.Geometric.Count.TorsionOrder
public import RamanujanPetersson.Gamma0.Geometric.Count.Sum
public import RamanujanPetersson.EllipticCurve.VariableChangeTrace
public import RamanujanPetersson.EllipticCurve.JLine.VarChange

/-!
# The level point count as a sum over `U = Y₁(N₀)`

For `F ∈ {five, seven}`, `N₀ ∣ N`, `M = N / N₀`, and every finite field `K = F_{p^n}` with `q = pⁿ`
elements:

  `ellSumLevel K N G = (q - 1) q³ · ∑_{t ∈ U(K)} G(a_t) · levelCount F N t`.

A pair `(W, P)` with `ord P = N` gives `Q = M P` of order `N₀ ≥ 5`, hence a unique `(t, C)` with
`C • W = fibre t` and `C` carrying `Q` to `(0, 0)`: on an elliptic `tnf a b` the point `(0, 0)` has
order `N₀` exactly when `(a, b)` is a parameter of the family. This gives a bijection
`VariableChange K × {(t, P') : P' ∈ E_t(K), ord P' = N, M P' = (0,0)} ≃ {(W, P)}`; `traceFrob` and
the order of a point are invariant under changes of variables.

## Main results

* `addOrderOf_tnfOrigin_eq_five_iff`: `(0, 0)` has order `5` on `tnf a b` iff `b = a - 1`.
* `addOrderOf_tnfOrigin_eq_seven_iff`: `(0, 0)` has order `7` on `tnf a b` iff
  `(a, b) = (1 + t - t², t² - t³)` for some `t`.
* `ellSumLevel_eq_sum_levelCount`: the identity above.
-/

@[expose] public noncomputable section

open Polynomial

namespace RamanujanPeterssonGeneral

open RamanujanPetersson

variable {p : ℕ} [Fact p.Prime]

/-- On an elliptic `tnf a b` over a field, `(0,0)` has order `5` iff `b = a - 1`. -/
theorem addOrderOf_tnfOrigin_eq_five_iff {K : Type*} [Field K] [DecidableEq K] (a b : K) (h : (tnf a b).Δ ≠ 0) :
    addOrderOf (tnfOrigin a b h) = 5 ↔ b = a - 1 := by
  exact five_iff h

/-- On an elliptic `tnf a b` over a field, `(0,0)` has order `7` iff
`(a, b) = (1 + t - t², t² - t³)` for some (necessarily unique) `t`. -/
theorem addOrderOf_tnfOrigin_eq_seven_iff {K : Type*} [Field K] [DecidableEq K] (a b : K) (h : (tnf a b).Δ ≠ 0) :
    addOrderOf (tnfOrigin a b h) = 7 ↔ ∃! t : K, a = 1 + t - t ^ 2 ∧ b = t ^ 2 - t ^ 3 := by
  exact seven_iff h

section Param

variable (F : TateFamily p) {n : ℕ}

/-- The discriminant of `tnf (F.a t) (F.b t)` over `F_{pⁿ}` is the value of `F.disc` at `t`. -/
theorem Δ_tnf_eval (t : GaloisField p n) :
    (tnf (F.a.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t)
      (F.b.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t)).Δ =
      F.disc.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t := by
  have : (tnf F.a F.b).map (Polynomial.eval₂RingHom (algebraMap (ZMod p) (GaloisField p n)) t) =
      tnf (F.a.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t)
        (F.b.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t) := by
    ext <;> simp [tnf]
  rw [← this, WeierstrassCurve.map_Δ]
  simp [TateFamily.disc]

/-- Over `F_{p^n}`, a Tate normal form with `(0,0)` of order `N₀` lies on the family, uniquely. -/
theorem exists_unique_param (hF : F = five ∨ F = seven) (a b : GaloisField p n)
    (h : (tnf a b).Δ ≠ 0) (ho : addOrderOf (tnfOrigin a b h) = F.N₀) :
    ∃! t : GaloisField p n, a = F.a.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t ∧
      b = F.b.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t := by
  rcases hF with rfl | rfl
  · have hb := (addOrderOf_tnfOrigin_eq_five_iff a b h).mp ho
    refine ⟨1 - a, ⟨by simp [five], by simp [five, hb]⟩, ?_⟩
    rintro t ⟨ht, -⟩
    simp only [five, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_X] at ht
    rw [ht]; ring
  · have := (addOrderOf_tnfOrigin_eq_seven_iff a b h).mp ho
    simpa [seven] using this

end Param

section Final

open Classical in
/-- For `N ≠ 1`, `levelPointCount W N` is the number of affine points `(x, y)` of `W` of exact
order `N`. -/
theorem levelPointCount_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (W : WeierstrassCurve K) {N : ℕ} (hN1 : N ≠ 1) :
    levelPointCount W N =
      (Finset.univ.filter fun xy : K × K => OrdAt W N xy.1 xy.2).card := by
  unfold levelPointCount
  rw [natCard_point_pred W (fun P => addOrderOf P = N)
    (fun P hP h0 => hN1 (by rw [h0, addOrderOf_zero] at hP; omega))]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => Iff.rfl)

/-- A curve with `Δ ≠ 0` over a finite field has no point of order `0`:
`levelPointCount W 0 = 0`. -/
theorem levelPointCount_zero {K : Type*} [Field K] [Finite K] [DecidableEq K]
    (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) : levelPointCount W 0 = 0 := by
  haveI : Finite W.toAffine.Point := Finite.of_equiv _ (pointEquivOption W hΔ).symm
  unfold levelPointCount
  haveI : IsEmpty {P : W.toAffine.Point // addOrderOf P = 0} :=
    ⟨fun ⟨P, h⟩ => by have := addOrderOf_pos P; omega⟩
  exact Nat.card_of_isEmpty

variable {n : ℕ}

open Classical in
/-- For `N ≠ 1`, `F.levelCount N t` is the number of affine points `(x, y)` of the fibre at `t` of
exact order `N` with `(N / N₀) • (x, y) = (0, 0)`. -/
theorem levelCount_eq (F : TateFamily p) [Fact (F.disc ≠ 0)] {N : ℕ} (hN1 : N ≠ 1)
    (t : BPoint F.disc n) :
    F.levelCount N t = (Finset.univ.filter fun xy : GaloisField p n × GaloisField p n =>
      OrdAt (F.fibre t) N xy.1 xy.2 ∧ MulAt (F.fibre t) (N / F.N₀) xy.1 xy.2 0 0).card := by
  unfold TateFamily.levelCount
  rw [natCard_point_pred _ (fun P => addOrderOf P = N ∧ (N / F.N₀) • P = F.origin t)
    (fun P hP h0 => hN1 (by rw [h0, addOrderOf_zero] at hP; omega))]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  apply Finset.filter_congr
  intro xy _
  constructor
  · rintro ⟨h, ho, hm⟩
    exact ⟨⟨h, ho⟩, h, tnf_nonsingular_zero _ _ (F.fibre_Δ_ne_zero t), hm⟩
  · rintro ⟨⟨h, ho⟩, h2, h', hm⟩
    exact ⟨h, ho, hm⟩

/-- `F.levelCount 0 t = 0`. -/
theorem levelCount_zero (F : TateFamily p) [Fact (F.disc ≠ 0)] (t : BPoint F.disc n) :
    F.levelCount 0 t = 0 := by
  haveI : Finite (F.fibre t).toAffine.Point :=
    Finite.of_equiv _ (pointEquivOption _ (F.fibre_Δ_ne_zero t)).symm
  unfold TateFamily.levelCount
  haveI : IsEmpty {P : (F.fibre t).toAffine.Point //
      addOrderOf P = 0 ∧ (0 / F.N₀) • P = F.origin t} :=
    ⟨fun ⟨P, h, _⟩ => by have := addOrderOf_pos P; omega⟩
  exact Nat.card_of_isEmpty

/-- For `F = five` or `F = seven`, `N₀ ∣ N` and `n ≥ 1`, `ellSumLevel (GaloisField p n) N G` is
`(q - 1) q³` times the sum over `t ∈ BPoint F.disc n` of
`G (traceFrob (F.fibre t)) * F.levelCount N t`, where `q = pⁿ`. -/
theorem ellSumLevel_eq_sum_levelCount (F : TateFamily p) (hF : F = five ∨ F = seven) [Fact (F.disc ≠ 0)]
    (N : ℕ) (hN : F.N₀ ∣ N) (G : ℤ → ℤ) (n : ℕ) (hn : 1 ≤ n) :
    ellSumLevel (GaloisField p n) N G = (variableChangeCard (p ^ n) : ℤ) *
      ∑ t : BPoint F.disc n, G (traceFrob (F.fibre t)) * (F.levelCount N t : ℤ) := by
  have hN₀ : 3 < F.N₀ := by
    rcases hF with rfl | rfl
    exacts [(by show 3 < 5; omega), (by show 3 < 7; omega)]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [Finset.sum_eq_zero (s := Finset.univ), mul_zero]
    · unfold ellSumLevel ellSum
      refine Finset.sum_eq_zero fun a ha => ?_
      have hΔ : (weierstrassOfCoeffs a).Δ ≠ 0 := by simpa using ha
      simp [levelPointCount_zero _ hΔ]
    · intro t _
      simp [levelCount_zero]
  obtain ⟨M, hNM⟩ := hN
  have hM : M ≠ 0 := by rintro rfl; omega
  have hN1 : N ≠ 1 := by
    have : F.N₀ ≤ N := by rw [hNM]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hM)
    omega
  have hdiv : N / F.N₀ = M := by rw [hNM]; exact Nat.mul_div_cancel_left M (by omega)
  have hΔ : ∀ t : BPoint F.disc n, (F.fibre t).Δ ≠ 0 := F.fibre_Δ_ne_zero
  have hE : ∀ t : BPoint F.disc n, ∃ a b, F.fibre t = tnf a b := fun t => ⟨_, _, rfl⟩
  have hinj : ∀ t t' : BPoint F.disc n, F.fibre t = F.fibre t' → OrdAt (F.fibre t) F.N₀ 0 0 →
      t = t' := by
    intro t t' h ho
    have e1 : F.a.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t.1 =
        F.a.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t'.1 := congrArg WeierstrassCurve.a₁ h
    have e2 : F.b.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t.1 =
        F.b.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t'.1 := congrArg WeierstrassCurve.a₂ h
    obtain ⟨hns, hord⟩ := ho
    have hu := exists_unique_param F hF _ _ (hΔ t) (show addOrderOf (tnfOrigin _ _ (hΔ t)) = F.N₀ from hord)
    refine Subtype.ext (hu.unique ⟨rfl, rfl⟩ ⟨e1, e2⟩)
  have hsurj : ∀ a b : GaloisField p n, (tnf a b).Δ ≠ 0 → OrdAt (tnf a b) F.N₀ 0 0 →
      ∃ t : BPoint F.disc n, F.fibre t = tnf a b := by
    intro a b hab ho
    obtain ⟨hns, hord⟩ := ho
    obtain ⟨t, ⟨ha, hb⟩, -⟩ := exists_unique_param F hF a b hab
      (show addOrderOf (tnfOrigin a b hab) = F.N₀ from hord)
    have hne : F.disc.eval₂ (algebraMap (ZMod p) (GaloisField p n)) t ≠ 0 := by
      rw [← Δ_tnf_eval, ← ha, ← hb]; exact hab
    refine ⟨⟨t, hne⟩, ?_⟩
    show tnf _ _ = tnf a b
    rw [← ha, ← hb]
  have hG : ∀ (C : WeierstrassCurve.VariableChange (GaloisField p n)) (W : WeierstrassCurve (GaloisField p n)),
      W.Δ ≠ 0 → G (traceFrob (C • W)) = G (traceFrob W) := by
    intro C W hW
    haveI : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hW⟩
    rw [traceFrob_variableChange W C]
  have hsum := sum_coords (T := BPoint F.disc n) (N₀ := F.N₀) (M := M) (N := N)
    (fun t => F.fibre t) hΔ hE hinj hsurj hN₀ hM hNM (fun W => G (traceFrob W)) hG
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card p n (by omega)
  rw [card_variableChange, hcard] at hsum
  convert hsum using 1
  · unfold ellSumLevel ellSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : (weierstrassOfCoeffs a).Δ ≠ 0
    · simp only [h, ite_true, ne_eq, not_false_eq_true]
      rw [levelPointCount_eq _ hN1]
    · simp only [h, ite_false]
  · congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [levelCount_eq F hN1, hdiv]

end Final

end RamanujanPeterssonGeneral
