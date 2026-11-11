module

public import RamanujanPetersson.EllipticCurve.Complex.CosetSum
public import RamanujanPetersson.EllipticCurve.RationalHom

/-!
# Complex multiplication is rational

Let `L` be a lattice and `α ∈ ℂ` with `α L ⊆ L`. Through the uniformization `z ↦ (℘(z), ℘'(z)/2)`
of `ℂ / L` (`PeriodPair.weierstrassPointEquiv`), multiplication by `α` induces an additive map of
`E_L(ℂ)` given by rational functions.

For `α ≠ 0` and a finite set `S` of representatives of `α⁻¹ L / L`,
`α² ℘(α z) = ∑_{s ∈ S} (℘(z + s) - ℘(s))` and `α³ ℘'(α z) = ∑_{s ∈ S} ℘'(z + s)` for `z ∉ α⁻¹ L`,
and the addition law expresses `℘(z + s)` and `℘'(z + s)/2` as rational functions of
`(℘(z), ℘'(z)/2)` wherever `℘(z) ≠ ℘(s)`.

## Main results

* `PeriodPair.exists_isRationalHom_mul`: if `α L ⊆ L`, there is an additive rational endomorphism
  `f` of `E_L(ℂ)` with `f (P z) = P (α z)` for all `z`, where `P = L.weierstrassPoint`.
-/

@[expose] public noncomputable section

open scoped PeriodPair

namespace PeriodPair

open WeierstrassCurve.Affine

/-- Congruence for `RatFunOn`: only the values at nonsingular points off `B` matter. -/
theorem _root_.WeierstrassCurve.Affine.RatFunOn.congr {k : Type*} [Field k]
    {W : WeierstrassCurve.Affine k} {B : Set k} {f g : k → k → k} (hf : RatFunOn W B f)
    (h : ∀ x y, W.Nonsingular x y → x ∉ B → f x y = g x y) : RatFunOn W B g := by
  obtain ⟨n, d, hnd⟩ := hf
  exact ⟨n, d, fun x y hn hx => ⟨(hnd x y hn hx).1, (h x y hn hx).symm.trans (hnd x y hn hx).2⟩⟩

section translation

variable {k : Type*} [Field k] [DecidableEq k] (W : WeierstrassCurve.Affine k)

/-- The slope of the line through `(x, y)` and a fixed point `Q = (xQ, yQ)` is a rational function
off `{xQ}`. -/
theorem ratFunOn_slope_const (xQ yQ : k) :
    RatFunOn W {xQ} (fun x y ↦ W.slope x xQ y yQ) := by
  refine ((RatFunOn.coordY.sub (RatFunOn.const yQ)).div (RatFunOn.coordX.sub (RatFunOn.const xQ))
    ?_).congr ?_
  · intro x y _ hx
    exact sub_ne_zero.mpr hx
  · intro x y _ hx
    exact (W.slope_of_X_ne hx).symm

/-- The `X`-coordinate of the translate `P + Q` by a fixed point `Q` is rational off `{xQ}`. -/
theorem ratFunOn_addX_const (xQ yQ : k) :
    RatFunOn W {xQ} (fun x y ↦ W.addX x xQ (W.slope x xQ y yQ)) := by
  have hl := ratFunOn_slope_const W xQ yQ
  exact ((((hl.pow 2).add ((RatFunOn.const W.a₁).mul hl)).sub (RatFunOn.const W.a₂)).sub
    RatFunOn.coordX).sub (RatFunOn.const xQ)

/-- The `Y`-coordinate of the translate `P + Q` by a fixed point `Q` is rational off `{xQ}`. -/
theorem ratFunOn_addY_const (xQ yQ : k) :
    RatFunOn W {xQ} (fun x y ↦ W.addY x xQ y (W.slope x xQ y yQ)) := by
  have hl := ratFunOn_slope_const W xQ yQ
  have hX := ratFunOn_addX_const W xQ yQ
  have hn : RatFunOn W {xQ} (fun x y ↦ W.negAddY x xQ y (W.slope x xQ y yQ)) :=
    (hl.mul (hX.sub RatFunOn.coordX)).add RatFunOn.coordY
  exact (((RatFunOn.const 0).sub hn).sub ((RatFunOn.const W.a₁).mul hX)).sub (RatFunOn.const W.a₃)
    |>.congr fun x y _ _ ↦ by simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY]

end translation

variable (L : PeriodPair)

/-- If `α L ⊆ L`, there is an additive endomorphism `φ` of `E_L(ℂ)` with `φ (P z) = P (α z)` for
all `z`, where `P = L.weierstrassPoint`. -/
theorem exists_hom_mul {α : ℂ} (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) :
    ∃ φ : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point,
      ∀ z, φ (L.weierstrassPoint z) = L.weierstrassPoint (α * z) := by
  let m : ℂ →+ ℂ := AddMonoidHom.mulLeft α
  have hm : L.lattice.toAddSubgroup ≤ L.lattice.toAddSubgroup.comap m := fun l hl ↦ hα l hl
  refine ⟨L.weierstrassPointEquiv.toAddMonoidHom.comp
    ((QuotientAddGroup.map _ _ m hm).comp L.weierstrassPointEquiv.symm.toAddMonoidHom), fun z ↦ ?_⟩
  simp [m]


/-- For `z, s, z + s ∉ Λ` with `℘(z) ≠ ℘(s)`, `℘(z + s)` and `℘'(z + s) / 2` are the coordinates
`addX` and `addY` of the sum of the points `(℘(z), ℘'(z) / 2)` and `(℘(s), ℘'(s) / 2)`. -/
theorem weierstrassP_add_eq_addX {z s : ℂ} (hz : z ∉ L.lattice) (hs : s ∉ L.lattice)
    (hzs : z + s ∉ L.lattice) (hne : ℘[L] z ≠ ℘[L] s) :
    ℘[L] (z + s) = L.weierstrassCurve.toAffine.addX (℘[L] z) (℘[L] s)
        (L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] s) (℘'[L] z / 2) (℘'[L] s / 2)) ∧
    ℘'[L] (z + s) / 2 = L.weierstrassCurve.toAffine.addY (℘[L] z) (℘[L] s) (℘'[L] z / 2)
        (L.weierstrassCurve.toAffine.slope (℘[L] z) (℘[L] s) (℘'[L] z / 2) (℘'[L] s / 2)) := by
  have h := L.weierstrassPoint_add z s
  rw [L.weierstrassPoint_of_notMem hz, L.weierstrassPoint_of_notMem hs,
    L.weierstrassPoint_of_notMem hzs, Point.add_of_X_ne hne, Point.some.injEq] at h
  exact h

/-- For `α ≠ 0` with `α L ⊆ L`, there is an additive rational endomorphism `f` of `E_L(ℂ)` with
`f (P z) = P (α z)` for all `z`, where `P = L.weierstrassPoint`. -/
theorem exists_isRationalHom_mul_of_ne_zero {α : ℂ} (h0 : α ≠ 0)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) :
    ∃ f : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point,
      WeierstrassCurve.Affine.IsRationalHom f ∧
        ∀ z, f (L.weierstrassPoint z) = L.weierstrassPoint (α * z) := by
  let c : ℂˣ := (Units.mk0 α h0)⁻¹
  have hcα' : (c : ℂ) = α⁻¹ := by simp [c]
  have hcα : (c : ℂ) * α = 1 := by rw [hcα']; exact inv_mul_cancel₀ h0
  have hmem : ∀ z, z ∈ (c • L).lattice ↔ α * z ∈ L.lattice := by
    intro z
    have := mul_mem_lattice_smul_iff (L := L) (c := c) (x := α * z)
    rwa [← mul_assoc, hcα, one_mul] at this
  have hle : L.lattice ≤ (c • L).lattice := fun l hl ↦ (hmem l).2 (hα l hl)
  have hP : ∀ z, ℘[c • L] z = α ^ 2 * ℘[L] (α * z) := by
    intro z
    have := weierstrassP_smul (c := c) L (α * z)
    rw [← mul_assoc, hcα, one_mul, hcα'] at this
    rw [this]; field_simp
  have hP' : ∀ z, ℘'[c • L] z = α ^ 3 * ℘'[L] (α * z) := by
    intro z
    have := derivWeierstrassP_smul (c := c) L (α * z)
    rw [← mul_assoc, hcα, one_mul, hcα'] at this
    rw [this]; field_simp
  have : DecidablePred (· ∈ L.lattice) := Classical.decPred _
  obtain ⟨S, hS, hrep⟩ := exists_finset_reps_of_le hle
  obtain ⟨f, hf⟩ := exists_hom_mul L hα
  let B : Set ℂ := (fun s ↦ ℘[L] s) '' (S : Set ℂ)
  let X : ℂ → ℂ → ℂ → ℂ := fun s x y ↦
    if s ∈ L.lattice then x else L.weierstrassCurve.toAffine.addX x (℘[L] s)
      (L.weierstrassCurve.toAffine.slope x (℘[L] s) y (℘'[L] s / 2))
  let Y : ℂ → ℂ → ℂ → ℂ := fun s x y ↦
    if s ∈ L.lattice then y else L.weierstrassCurve.toAffine.addY x (℘[L] s) y
      (L.weierstrassCurve.toAffine.slope x (℘[L] s) y (℘'[L] s / 2))
  have hXs : ∀ s ∈ S, RatFunOn L.weierstrassCurve.toAffine B (X s) := by
    intro s hs
    by_cases hsL : s ∈ L.lattice
    · simpa [X, hsL] using (RatFunOn.coordX (W := L.weierstrassCurve.toAffine) (B := B))
    · have hsub : ({℘[L] s} : Set ℂ) ⊆ B := by
        simpa using ⟨s, hs, rfl⟩
      exact ((ratFunOn_addX_const L.weierstrassCurve.toAffine (℘[L] s) (℘'[L] s / 2)).mono
        hsub).congr fun x y _ _ ↦ by simp [X, hsL]
  have hYs : ∀ s ∈ S, RatFunOn L.weierstrassCurve.toAffine B (Y s) := by
    intro s hs
    by_cases hsL : s ∈ L.lattice
    · simpa [Y, hsL] using (RatFunOn.coordY (W := L.weierstrassCurve.toAffine) (B := B))
    · have hsub : ({℘[L] s} : Set ℂ) ⊆ B := by
        simpa using ⟨s, hs, rfl⟩
      exact ((ratFunOn_addY_const L.weierstrassCurve.toAffine (℘[L] s) (℘'[L] s / 2)).mono
        hsub).congr fun x y _ _ ↦ by simp [Y, hsL]
  have hX : RatFunOn L.weierstrassCurve.toAffine B
      (fun x y ↦ (α ^ 2)⁻¹ * ∑ s ∈ S, (X s x y - ℘[L] s)) :=
    (RatFunOn.const _).mul (RatFunOn.finset_sum S fun s hs ↦ (hXs s hs).sub (RatFunOn.const _))
  have hY : RatFunOn L.weierstrassCurve.toAffine B (fun x y ↦ (α ^ 3)⁻¹ * ∑ s ∈ S, Y s x y) :=
    (RatFunOn.const _).mul (RatFunOn.finset_sum S fun s hs ↦ hYs s hs)
  refine ⟨f, IsRationalHom.of_ratFunOn (S.finite_toSet.image _) hX hY ?_, hf⟩
  intro x y h hx
  obtain ⟨z, hz⟩ := L.weierstrassPoint_surjective (.some x y h)
  have hzL : z ∉ L.lattice := by
    intro hzl
    rw [L.weierstrassPoint_of_mem hzl] at hz
    exact Point.some_ne_zero _ hz.symm
  have hz' := hz
  rw [L.weierstrassPoint_of_notMem hzL, Point.some.injEq] at hz'
  obtain ⟨hxz, hyz⟩ := hz'
  have hzL' : z ∉ (c • L).lattice := by
    intro hz'
    obtain ⟨s, ⟨hsS, hsl⟩, -⟩ := hrep z hz'
    have hsL : s ∉ L.lattice := fun hsL ↦ hzL (by simpa using add_mem hsl hsL)
    apply hx
    have := L.weierstrassP_add_coe s ⟨z - s, hsl⟩
    simp only [add_sub_cancel] at this
    rw [← hxz, this]
    exact ⟨s, hsS, rfl⟩
  have hαz : α * z ∉ L.lattice := fun h' ↦ hzL' ((hmem z).2 h')
  have hterm : ∀ s ∈ S, X s x y = ℘[L] (z + s) ∧ Y s x y = ℘'[L] (z + s) / 2 := by
    intro s hs
    by_cases hsL : s ∈ L.lattice
    · have h1 := L.weierstrassP_add_coe z ⟨s, hsL⟩
      have h2 := L.derivWeierstrassP_add_coe z ⟨s, hsL⟩
      simp only [X, Y, hsL, ite_true]
      simp only at h1 h2
      rw [h1, h2, hxz, hyz]; exact ⟨rfl, rfl⟩
    · have hzs : z + s ∉ (L.lattice) := fun hzs ↦ hzL' (by
        have := add_mem (hle hzs) (neg_mem (hS s hs))
        simpa using this)
      have hne : ℘[L] z ≠ ℘[L] s := by
        rw [hxz]; intro e; exact hx ⟨s, hs, e.symm⟩
      obtain ⟨e1, e2⟩ := weierstrassP_add_eq_addX L hzL hsL hzs hne
      simp only [X, Y, hsL, ite_false]
      rw [e1, e2, hxz, hyz]; exact ⟨rfl, rfl⟩
  have hfX : (α ^ 2)⁻¹ * ∑ s ∈ S, (X s x y - ℘[L] s) = ℘[L] (α * z) := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [(hterm s hs).1],
      ← weierstrassP_eq_sum_of_le hle S hS hrep hzL', hP]
    field_simp
  have hfY : (α ^ 3)⁻¹ * ∑ s ∈ S, Y s x y = ℘'[L] (α * z) / 2 := by
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [(hterm s hs).2], ← Finset.sum_div,
      ← derivWeierstrassP_eq_sum_of_le hle S hS hrep hzL', hP']
    field_simp
  have hn := L.nonsingular_weierstrassP hαz
  rw [← hfX, ← hfY] at hn
  refine ⟨hn, ?_⟩
  rw [← hz, hf, L.weierstrassPoint_of_notMem hαz, Point.some.injEq]
  exact ⟨hfX.symm, hfY.symm⟩

/-- For `α ∈ ℂ` with `α L ⊆ L`, there is an additive rational endomorphism `f` of `E_L(ℂ)` with
`f (P z) = P (α z)` for all `z`, where `P = L.weierstrassPoint`. -/
theorem exists_isRationalHom_mul {α : ℂ}
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) :
    ∃ f : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point,
      WeierstrassCurve.Affine.IsRationalHom f ∧
        ∀ z, f (L.weierstrassPoint z) = L.weierstrassPoint (α * z) := by
  by_cases h0 : α = 0
  · subst h0
    exact ⟨0, WeierstrassCurve.Affine.isRationalHom_zero, fun z ↦ by simp⟩
  · exact exists_isRationalHom_mul_of_ne_zero L h0 hα

end PeriodPair
