module

public import RamanujanPetersson.Modular.Deuring.Bridge.QuadOrder

/-!
# A rank-two order has a basis `{1, ω}`

For a commutative domain `R` of characteristic `0`, finite free of rank `2` over `ℤ`, the element
`1` is primitive (`R` is integral over `ℤ`, and `ℤ` is integrally closed), so `1` extends to a
`ℤ`-basis `{1, ω}`.

## Main definitions

* `coordAdd`: the coordinate map `(x, y) ↦ x + yω` as an additive map `ℤ × ℤ →+ R`.

## Main results

* `dvd_of_mul_eq`: `1` is primitive: `k r = n` with `k ≠ 0` forces `k ∣ n`.
* `exists_omega`: a rank-two `R` is `ℤ ⊕ ℤω` for some `ω`.
* `quad_data`: if `π² = tπ - q` with `t² < 4q`, then `π = a + cω` with `ω² = sω - m`,
  `4q - t² = c² (4m - s²)` and `[R : ℤ[π]] = |c|`.
* `index_adjoin_ringEquiv`: the index of `ℤ[π]` is invariant under ring isomorphisms.
-/

@[expose] public noncomputable section

namespace RamanujanPetersson

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Module.Finite ℤ R]

/-- `1` is primitive in `R`: if `k ≠ 0` and `k r = n` for some `r ∈ R`, then `k ∣ n` in `ℤ`. -/
lemma dvd_of_mul_eq (k n : ℤ) (hk : k ≠ 0) (r : R) (h : (k : R) * r = n) : k ∣ n := by
  let : Algebra ℤ (FractionRing R) := Ring.toIntAlgebra _
  have hr : IsIntegral ℤ r := (Algebra.IsIntegral.of_finite ℤ R).isIntegral r
  have hK : IsIntegral ℤ (algebraMap R (FractionRing R) r) :=
    hr.map (algebraMap R (FractionRing R)).toIntAlgHom
  have hkK : (k : FractionRing R) ≠ 0 := by exact_mod_cast hk
  have e : algebraMap R (FractionRing R) r = ((n / k : ℚ) : FractionRing R) := by
    have : (k : FractionRing R) * algebraMap R (FractionRing R) r = n := by
      have := congrArg (algebraMap R (FractionRing R)) h
      simpa using this
    push_cast
    rw [eq_div_iff hkK, mul_comm]; exact this
  rw [e] at hK
  have hQ : IsIntegral ℤ (n / k : ℚ) :=
    (isIntegral_algHom_iff (algebraMap ℚ (FractionRing R)).toIntAlgHom
      (algebraMap ℚ (FractionRing R)).injective).1 hK
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := ℤ) (K := ℚ) hQ
  refine ⟨z, ?_⟩
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have : (n : ℚ) = k * z := by
    simp only [eq_intCast] at hz
    rw [hz]; field_simp
  exact_mod_cast this

omit [IsDomain R] [CharZero R] [Module.Finite ℤ R] in
/-- `(x + yω) - (x' + y'ω) = (x - x') + (y - y')ω`. -/
lemma coordMap_sub (ω : R) (p p' : ℤ × ℤ) :
    coordMap ω p - coordMap ω p' = coordMap ω (p.1 - p'.1, p.2 - p'.2) := by
  simp only [coordMap]; push_cast; ring

/-- A rank-two order has a basis `{1, ω}`: if `R` has rank `2` over `ℤ`, there is `ω ∈ R` such that
`(x, y) ↦ x + yω` is a bijection `ℤ × ℤ → R`. -/
lemma exists_omega (hrank : Module.finrank ℤ R = 2) :
    ∃ ω : R, Function.Bijective (coordMap ω) := by
  have : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  obtain ⟨L, hL⟩ : ∃ L : Submodule ℤ R, L = Submodule.span ℤ {(1 : R)} := ⟨_, rfl⟩
  have hmemL : ∀ r : R, r ∈ L ↔ ∃ n : ℤ, (n : R) = r := by
    intro r
    rw [hL, Submodule.mem_span_singleton]
    simp
  have : NoZeroSMulDivisors ℤ (R ⧸ L) := by
    refine ⟨fun {k x} h => ?_⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    right
    induction x using Submodule.Quotient.induction_on with
    | H r =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hmemL] at h
      obtain ⟨n, hn⟩ := h
      have hkn : (k : R) * r = n := by rw [← zsmul_eq_mul] at *; simpa [zsmul_eq_mul] using hn.symm
      obtain ⟨z, rfl⟩ := dvd_of_mul_eq k n hk r hkn
      have : r = z := by
        have : (k : R) * (r - z) = 0 := by rw [mul_sub, hkn]; push_cast; ring
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by exact_mod_cast h) hk
        · exact sub_eq_zero.1 h
      rw [Submodule.Quotient.mk_eq_zero, hmemL]
      exact ⟨z, this.symm⟩
  have : Module.Finite ℤ (R ⧸ L) := inferInstance
  have : Module.Free ℤ (R ⧸ L) := Module.free_of_finite_type_torsion_free'
  have hL1 : Module.finrank ℤ L = 1 := by
    rw [hL]
    exact (LinearEquiv.toSpanNonzeroSingleton ℤ R (1 : R) one_ne_zero).finrank_eq.symm.trans
      (Module.finrank_self ℤ)
  have hQ1 : Module.finrank ℤ (R ⧸ L) = 1 := by
    have := Submodule.finrank_quotient_add_finrank L
    omega
  let b := Module.finBasisOfFinrankEq ℤ (R ⧸ L) hQ1
  obtain ⟨ω, hω⟩ := Submodule.mkQ_surjective L (b 0)
  refine ⟨ω, ?_, ?_⟩
  · intro p p' h
    have h0 : coordMap ω (p.1 - p'.1, p.2 - p'.2) = 0 := by
      rw [← coordMap_sub, h, sub_self]
    have h1 := congrArg (Submodule.mkQ L) h0
    have h2 : (p.2 - p'.2) • b 0 = 0 := by
      rw [← hω]
      have : Submodule.mkQ L (coordMap ω (p.1 - p'.1, p.2 - p'.2)) =
          (p.2 - p'.2) • Submodule.mkQ L ω := by
        simp only [coordMap]
        rw [map_add, show (((p.1 - p'.1 : ℤ)) : R) = ((p.1 - p'.1 : ℤ) • (1 : R)) by simp,
          show (((p.2 - p'.2 : ℤ) : R) * ω) = (p.2 - p'.2 : ℤ) • ω by simp [zsmul_eq_mul],
          map_zsmul, map_zsmul]
        have : Submodule.mkQ L (1 : R) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [hmemL]; exact ⟨1, by simp⟩
        simp [this]
      rw [← this]; simpa using h1
    have hy : p.2 - p'.2 = 0 := by
      rcases smul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h (b.ne_zero 0)
    have hx : ((p.1 - p'.1 : ℤ) : R) = 0 := by
      have := h0
      simp only [coordMap, hy] at this
      simpa using this
    have hx' : p.1 - p'.1 = 0 := by exact_mod_cast hx
    exact Prod.ext (by omega) (by omega)
  · intro r
    have hr : Submodule.mkQ L r = ((b.repr (Submodule.mkQ L r)) 0) • b 0 := by
      conv_lhs => rw [← b.sum_repr (Submodule.mkQ L r)]
      simp []
    set c := (b.repr (Submodule.mkQ L r)) 0
    have : r - c • ω ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      have : Submodule.Quotient.mk (p := L) ω = b 0 := hω
      rw [this]
      have := hr
      rw [Submodule.mkQ_apply] at this
      rw [this, sub_self]
    obtain ⟨n, hn⟩ := (hmemL _).1 this
    refine ⟨(n, c), ?_⟩
    simp only [coordMap]
    rw [hn, zsmul_eq_mul]; ring

/-- The coordinate map `(x, y) ↦ x + yω` as an additive map `ℤ × ℤ →+ R`. -/
def coordAdd (ω : R) : ℤ × ℤ →+ R where
  toFun := coordMap ω
  map_zero' := by simp [coordMap]
  map_add' p p' := by simp only [coordMap, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- Structure of the order `ℤ[π] ⊆ R`: if `R` has rank `2`, `π² = tπ - q` and `t² < 4q`, there are
`a, c, s, m ∈ ℤ` and a basis `{1, ω}` of `R` with `ω² = sω - m`, `π = a + cω`, `c ≠ 0`,
`4q - t² = c² (4m - s²)`, `0 < 4m - s²`, and `[R : ℤ[π]] = |c|`. -/
theorem quad_data (hrank : Module.finrank ℤ R = 2) (π : R) (t q : ℤ)
    (hπ : π ^ 2 = t * π - q) (hdisc : t ^ 2 < 4 * q) :
    ∃ (a c s m : ℤ) (ω : R), Function.Bijective (coordMap ω) ∧ ω ^ 2 = s * ω - m ∧
      π = a + c * ω ∧ c ≠ 0 ∧ 4 * q - t ^ 2 = c ^ 2 * (4 * m - s ^ 2) ∧ 0 < 4 * m - s ^ 2 ∧
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index = c.natAbs := by
  obtain ⟨ω, hb⟩ := exists_omega (R := R) hrank
  obtain ⟨⟨x, y⟩, hxy⟩ := hb.2 (ω ^ 2)
  have hω : ω ^ 2 = y * ω - (-x : ℤ) := by
    rw [← hxy]; simp only [coordMap]; push_cast; ring
  obtain ⟨⟨a, c⟩, hac⟩ := hb.2 π
  have hπ' : π = a + c * ω := by rw [← hac]; rfl
  set s : ℤ := y
  set m : ℤ := -x
  have hc : c ≠ 0 := by
    rintro rfl
    have h1 : π = a := by simpa using hπ'
    rw [h1] at hπ
    have : ((a : ℤ) ^ 2 : R) = (t * a - q : ℤ) := by push_cast; exact_mod_cast hπ
    have h2 : (a : ℤ) ^ 2 = t * a - q := by exact_mod_cast this
    nlinarith [sq_nonneg (2 * a - t)]
  have hcoord : coordMap ω (a ^ 2 - c ^ 2 * m, 2 * a * c + c ^ 2 * s) =
      coordMap ω (t * a - q, t * c) := by
    simp only [coordMap]
    push_cast
    have : π ^ 2 = t * π - q := hπ
    rw [hπ'] at this
    linear_combination this - (c : R) ^ 2 * hω
  have hpair := hb.1 hcoord
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨e1, e2⟩ := hpair
  have ht : t = 2 * a + c * s := by
    have : c * (2 * a + c * s) = c * t := by linarith
    exact (mul_left_cancel₀ hc this).symm
  have hq : q = a ^ 2 + c * s * a + c ^ 2 * m := by
    rw [ht] at e1; nlinarith
  have hdiscq : 4 * q - t ^ 2 = c ^ 2 * (4 * m - s ^ 2) := by
    rw [ht, hq]; ring
  have hNpos : 0 < 4 * m - s ^ 2 := by
    have h0 : 0 < c ^ 2 * (4 * m - s ^ 2) := by rw [← hdiscq]; linarith
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hneg
    linarith
  refine ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdiscq, hNpos, ?_⟩
  let e : ℤ × ℤ ≃+ R := AddEquiv.ofBijective (coordAdd ω) hb
  have he : ∀ p, (e : ℤ × ℤ →+ R) p = coordMap ω p := fun p => rfl
  have hsub : (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup =
      AddSubgroup.map (e : ℤ × ℤ →+ R) ((⊤ : AddSubgroup ℤ).prod (AddSubgroup.zmultiples c)) := by
    ext r
    simp only [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, AddSubgroup.mem_map,
      AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hr
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨(a, c), ⟨1, by simp⟩, by rw [he]; simpa [coordMap] using hπ'.symm⟩
      | algebraMap z =>
        exact ⟨(z, 0), ⟨0, by simp⟩, by rw [he]; simp [coordMap]⟩
      | add x y _ _ hx hy =>
        obtain ⟨⟨x1, x2⟩, ⟨k, hk⟩, rfl⟩ := hx
        obtain ⟨⟨y1, y2⟩, ⟨l, hl⟩, rfl⟩ := hy
        refine ⟨(x1 + y1, x2 + y2), ⟨k + l, ?_⟩, by rw [← map_add]; rfl⟩
        simp only at hk hl ⊢; rw [add_smul, hk, hl]
      | mul x y _ _ hx hy =>
        obtain ⟨⟨x1, x2⟩, ⟨k, hk⟩, rfl⟩ := hx
        obtain ⟨⟨y1, y2⟩, ⟨l, hl⟩, rfl⟩ := hy
        simp only [smul_eq_mul] at hk hl
        subst hk hl
        refine ⟨(x1 * y1 - k * l * c ^ 2 * m, c * (x1 * l + y1 * k + k * l * c * s)),
          ⟨x1 * l + y1 * k + k * l * c * s, by simp [mul_comm]⟩, ?_⟩
        simp only [he, coordMap]
        push_cast
        linear_combination (-(k : R) * l * c ^ 2) * hω
    · rintro ⟨⟨u, w⟩, ⟨k, hk⟩, rfl⟩
      simp only [smul_eq_mul] at hk
      subst hk
      have : (e : ℤ × ℤ →+ R) (u, k * c) = algebraMap ℤ R (u - k * a) + (k : ℤ) • π := by
        rw [he]
        simp only [coordMap, hπ']
        simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
        push_cast; ring
      rw [this]
      have h1 : algebraMap ℤ R (u - k * a) ∈ Algebra.adjoin ℤ {π} := Subalgebra.algebraMap_mem _ _
      have h2 : π ∈ Algebra.adjoin ℤ {π} := Algebra.self_mem_adjoin_singleton ℤ π
      exact add_mem h1 (zsmul_mem h2 k)
  rw [hsub, AddSubgroup.index_map_equiv, AddSubgroup.index_prod, AddSubgroup.index_top, one_mul,
    Int.index_zmultiples]

/-- The index of `ℤ[π]` is invariant under ring isomorphisms: for `ε : A ≃+* B`, the index of
`ℤ[ε π]` in `B` equals the index of `ℤ[π]` in `A`. -/
lemma index_adjoin_ringEquiv {A B : Type*} [Ring A] [Ring B] (ε : A ≃+* B) (π : A) :
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ {ε π})).toAddSubgroup.index =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index := by
  let e : A ≃ₐ[ℤ] B := ε.toIntAlgEquiv
  have hmap : (Algebra.adjoin ℤ {π}).map (e : A →ₐ[ℤ] B) = Algebra.adjoin ℤ {ε π} := by
    rw [AlgHom.map_adjoin]; simp [e]
  have : (Subalgebra.toSubmodule (Algebra.adjoin ℤ {ε π})).toAddSubgroup =
      AddSubgroup.map (ε.toAddEquiv : A →+ B)
        (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup := by
    ext r
    rw [← hmap]
    simp only [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, Subalgebra.mem_map,
      AddSubgroup.mem_map]
    rfl
  rw [this, AddSubgroup.index_map_equiv]

end RamanujanPetersson
