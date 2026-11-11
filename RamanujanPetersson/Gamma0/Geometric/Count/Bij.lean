module

public import RamanujanPetersson.Gamma0.Geometric.Count.Units

/-!
# The fine-moduli bijection, in coordinates

For a family `E : T → WeierstrassCurve K` of Tate normal forms such that every Tate normal form
with a point of order `N₀` is some `E t`, the map `(C, t, x, y) ↦ (C⁻¹ • E t, vcX C x, vcY C x y)`
is a bijection from `{(C, t, x, y) : (x, y) ∈ E t of order N with M • (x, y) = (0, 0)}` onto
`{(W, x, y) : Δ W ≠ 0, (x, y) ∈ W of order N}`, where `N = N₀ M`.

## Main definitions

* `Dom`, `Tgt`: the domain and the target of the bijection.
* `Phi`: the map `(C, t, x, y) ↦ (C⁻¹ • E t, vcX C x, vcY C x y)`.

## Main results

* `Phi_tgt`: `Phi E` maps the domain into the target.
* `Phi_inj`: `Phi E` is injective on the domain.
* `Phi_surj`: `Phi E` maps the domain onto the target.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open WeierstrassCurve WeierstrassCurve.Affine

variable {K : Type*} [Field K] [DecidableEq K]

/-- `tnf a b` is the Tate normal form `tateNormalForm a b`. -/
theorem tnf_eq_tateNormalForm (a b : K) : tnf a b = tateNormalForm a b := by
  ext <;> simp [tnf]

/-- `(x, y)` has exact order `N` on `V` iff `(vcX C x, vcY C x y)` has exact order `N` on
`C⁻¹ • V`. -/
theorem ordAt_inv_smul (C : VariableChange K) (V : WeierstrassCurve K) (N : ℕ) (x y : K) :
    OrdAt V N x y ↔ OrdAt (C⁻¹ • V) N (vcX C x) (vcY C x y) := by
  rw [← ordAt_smul, smul_inv_smul]

/-- `M • (x, y) = (u, v)` on `V` iff `M • (vcX C x, vcY C x y) = (vcX C u, vcY C u v)` on
`C⁻¹ • V`. -/
theorem mulAt_inv_smul (C : VariableChange K) (V : WeierstrassCurve K) (M : ℕ) (x y u v : K) :
    MulAt V M x y u v ↔ MulAt (C⁻¹ • V) M (vcX C x) (vcY C x y) (vcX C u) (vcY C u v) := by
  rw [← mulAt_smul, smul_inv_smul]

/-- The affine point `M • (x, y)` is unique: `MulAt W M x y u v` and `MulAt W M x y u' v'` imply
`u = u'` and `v = v'`. -/
theorem mulAt_unique {W : WeierstrassCurve K} {M : ℕ} {x y u v u' v' : K}
    (h : MulAt W M x y u v) (h' : MulAt W M x y u' v') : u = u' ∧ v = v' := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨a', b', e'⟩ := h'
  have := e.symm.trans e'
  simpa using this

/-- If `(x, y)` has exact order `N₀ * M` with `M ≠ 0` and `M • (x, y) = (u, v)`, then `(u, v)` has
exact order `N₀`. -/
theorem ordAt_of_mulAt {W : WeierstrassCurve K} {N₀ M : ℕ} (hM : M ≠ 0) {x y u v : K}
    (h : OrdAt W (N₀ * M) x y) (hm : MulAt W M x y u v) : OrdAt W N₀ u v := by
  obtain ⟨hns, ho⟩ := h
  obtain ⟨_, hns', e⟩ := hm
  refine ⟨hns', ?_⟩
  rw [← e, addOrderOf_nsmul_of_dvd hM (by rw [ho]; exact Dvd.intro_left _ rfl), ho]
  exact Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hM)

/-- If `(x, y)` has exact order `N₀ * M` with `M ≠ 0` and `1 < N₀`, then `M • (x, y)` is an affine
point. -/
theorem exists_mulAt {W : WeierstrassCurve K} {N₀ M : ℕ} (hM : M ≠ 0) (h1 : 1 < N₀) {x y : K}
    (h : OrdAt W (N₀ * M) x y) : ∃ u v, MulAt W M x y u v := by
  obtain ⟨hns, ho⟩ := h
  cases hQ : M • Point.some x y hns with
  | zero =>
    have h0 := addOrderOf_nsmul_of_dvd (x := Point.some x y hns) hM
      (by rw [ho]; exact Dvd.intro_left _ rfl)
    rw [hQ, ← Point.zero_def, addOrderOf_zero, ho, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hM)] at h0
    omega
  | some u v hq => exact ⟨u, v, hns, hq, hQ⟩

variable {T : Type*}

/-- `(C, t, x, y)` lies in the domain: `(x, y)` has exact order `N` on `E t` and
`M • (x, y) = (0, 0)`. -/
def Dom (E : T → WeierstrassCurve K) (N M : ℕ) (d : VariableChange K × T × K × K) : Prop :=
  OrdAt (E d.2.1) N d.2.2.1 d.2.2.2 ∧ MulAt (E d.2.1) M d.2.2.1 d.2.2.2 0 0

/-- `(W, x, y)` lies in the target: `Δ W ≠ 0` and `(x, y)` has exact order `N` on `W`. -/
def Tgt (N : ℕ) (z : WeierstrassCurve K × K × K) : Prop :=
  z.1.Δ ≠ 0 ∧ OrdAt z.1 N z.2.1 z.2.2

/-- The map `(C, t, x, y) ↦ (C⁻¹ • E t, vcX C x, vcY C x y)`. -/
def Phi (E : T → WeierstrassCurve K) (d : VariableChange K × T × K × K) :
    WeierstrassCurve K × K × K :=
  (d.1⁻¹ • E d.2.1, vcX d.1 d.2.2.1, vcY d.1 d.2.2.1 d.2.2.2)

/-- If every `E t` has `Δ ≠ 0`, then `Phi E` maps the domain into the target. -/
theorem Phi_tgt (E : T → WeierstrassCurve K) (hΔ : ∀ t, (E t).Δ ≠ 0) (N M : ℕ)
    {d : VariableChange K × T × K × K} (hd : Dom E N M d) : Tgt N (Phi E d) := by
  refine ⟨?_, (ordAt_inv_smul d.1 _ N _ _).mp hd.1⟩
  show (d.1⁻¹ • E d.2.1).Δ ≠ 0
  rw [variableChange_Δ]
  exact mul_ne_zero (pow_ne_zero _ (by simp)) (hΔ _)

variable {N₀ M N : ℕ}

/-- Let `N = N₀ * M` with `3 < N₀` and `M ≠ 0`, let every `E t` be a Tate normal form, and let `t`
be determined by `E t` whenever `(0, 0)` has order `N₀` on `E t`. Then `Phi E` is injective on the
domain. -/
theorem Phi_inj (E : T → WeierstrassCurve K) (hE : ∀ t, ∃ a b, E t = tnf a b)
    (hinj : ∀ t t', E t = E t' → OrdAt (E t) N₀ 0 0 → t = t')
    (h3 : 3 < N₀) (hM : M ≠ 0) (hN : N = N₀ * M)
    {d d' : VariableChange K × T × K × K} (hd : Dom E N M d) (hd' : Dom E N M d')
    (h : Phi E d = Phi E d') : d = d' := by
  obtain ⟨C, t, x, y⟩ := d
  obtain ⟨C', t', x', y'⟩ := d'
  simp only [Phi, Prod.mk.injEq] at h
  obtain ⟨hW, hx, hy⟩ := h
  obtain ⟨ho, hm⟩ := hd
  obtain ⟨ho', hm'⟩ := hd'
  simp only at ho hm ho' hm'
  subst hN
  have hm1 := (mulAt_inv_smul C _ M _ _ _ _).mp hm
  have hm2 := (mulAt_inv_smul C' _ M _ _ _ _).mp hm'
  rw [← hW, ← hx, ← hy] at hm2
  have hr0 : vcX C 0 = C.r := by simp [vcX]
  have ht0 : vcY C 0 0 = C.t := by simp [vcY]
  have hr0' : vcX C' 0 = C'.r := by simp [vcX]
  have ht0' : vcY C' 0 0 = C'.t := by simp [vcY]
  rw [hr0, ht0] at hm1
  rw [hr0', ht0'] at hm2
  obtain ⟨hrr, htt⟩ := mulAt_unique hm1 hm2
  have ho1 := (ordAt_inv_smul C _ _ _ _).mp ho
  have hQ : OrdAt (C⁻¹ • E t) N₀ C.r C.t := ordAt_of_mulAt hM ho1 hm1
  obtain ⟨hψ₂, hΨ₃⟩ := isUnit_of_ordAt _ h3 hQ
  obtain ⟨a, b, hab⟩ := hE t
  obtain ⟨a', b', hab'⟩ := hE t'
  have hC : C • (C⁻¹ • E t) = tateNormalForm a b := by rw [smul_inv_smul, hab, tnf_eq_tateNormalForm]
  have hC' : C' • (C⁻¹ • E t) = tateNormalForm a' b' := by
    rw [hW, smul_inv_smul, hab', tnf_eq_tateNormalForm]
  have e1 := eq_toTateNormalForm hψ₂ hΨ₃ rfl rfl hC
  have e2 := eq_toTateNormalForm hψ₂ hΨ₃ hrr.symm htt.symm hC'
  have hCC : C = C' := e1.trans e2.symm
  subst hCC
  have hEt : E t = E t' := by
    rw [← smul_inv_smul C (E t), hW, smul_inv_smul]
  have ht : t = t' := by
    refine hinj t t' hEt ?_
    exact (ordAt_inv_smul C (E t) N₀ 0 0).mpr (by rw [hr0, ht0]; exact hQ)
  subst ht
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hx2 : x = x' := by
    simp only [vcX] at hx
    have : (C.u : K) ^ 2 * (x - x') = 0 := by linear_combination hx
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hu)
    exact sub_eq_zero.mp this
  subst hx2
  have hy2 : y = y' := by
    simp only [vcY] at hy
    have : (C.u : K) ^ 3 * (y - y') = 0 := by linear_combination hy
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero 3 hu)
    exact sub_eq_zero.mp this
  subst hy2
  rfl

/-- Let `N = N₀ * M` with `3 < N₀` and `M ≠ 0`, and let every elliptic Tate normal form on which
`(0, 0)` has order `N₀` be some `E t`. Then every point of the target is `Phi E d` for some `d` in
the domain. -/
theorem Phi_surj (E : T → WeierstrassCurve K) (hE : ∀ t, ∃ a b, E t = tnf a b)
    (hsurj : ∀ a b, (tnf a b).Δ ≠ 0 → OrdAt (tnf a b) N₀ 0 0 → ∃ t, E t = tnf a b)
    (h3 : 3 < N₀) (hM : M ≠ 0) (hN : N = N₀ * M)
    {z : WeierstrassCurve K × K × K} (hz : Tgt N z) : ∃ d, Dom E N M d ∧ Phi E d = z := by
  obtain ⟨W, X, Y⟩ := z
  obtain ⟨hΔ, ho⟩ := hz
  simp only at hΔ ho
  subst hN
  obtain ⟨xq, yq, hm⟩ := exists_mulAt hM (by omega) ho
  have hQ := ordAt_of_mulAt hM ho hm
  obtain ⟨hψ₂, hΨ₃⟩ := isUnit_of_ordAt _ h3 hQ
  have hns : W.toAffine.Nonsingular xq yq := hQ.1
  set C := toTateNormalForm hψ₂ hΨ₃ with hCdef
  have hC := toTateNormalForm_smul hψ₂ hΨ₃ hns.1
  rw [← hCdef] at hC
  set a := W.Ψ₃.eval xq * ↑hψ₂.unit⁻¹ ^ 3 * (W.a₁ + 2 * C.s)
  set b := W.Ψ₃.eval xq ^ 3 * ↑hψ₂.unit⁻¹ ^ 8
  have hCt : C • W = tnf a b := by rw [tnf_eq_tateNormalForm]; exact hC
  have hr : C.r = xq := toTateNormalForm_r hψ₂ hΨ₃
  have ht : C.t = yq := toTateNormalForm_t hψ₂ hΨ₃
  have hΔ' : (tnf a b).Δ ≠ 0 := by
    have : (tnf a b) = C • W := hCt.symm
    rw [this, variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) hΔ
  have hQ0 : OrdAt (tnf a b) N₀ 0 0 := by
    have : tnf a b = C • W := hCt.symm
    rw [this, ordAt_smul]
    have h1 : vcX C 0 = xq := by simp [vcX, hr]
    have h2 : vcY C 0 0 = yq := by simp [vcY, ht]
    rw [h1, h2]; exact hQ
  obtain ⟨t, hEt⟩ := hsurj a b hΔ' hQ0
  have hEt' : E t = C • W := by rw [hEt]; exact hCt.symm
  have hX : vcX C (vcXInv C X) = X := vcX_vcXInv X
  have hY : vcY C (vcXInv C X) (vcYInv C X Y) = Y := vcY_vcYInv X Y
  refine ⟨(C, t, vcXInv C X, vcYInv C X Y), ⟨?_, ?_⟩, ?_⟩
  · show OrdAt (E t) (N₀ * M) _ _
    rw [hEt', ordAt_smul, hX, hY]; exact ho
  · show MulAt (E t) M _ _ 0 0
    rw [hEt', mulAt_smul, hX, hY]
    have h1 : vcX C 0 = xq := by simp [vcX, hr]
    have h2 : vcY C 0 0 = yq := by simp [vcY, ht]
    rw [h1, h2]; exact hm
  · simp only [Phi, hEt', inv_smul_smul, hX, hY]

end RamanujanPeterssonGeneral
