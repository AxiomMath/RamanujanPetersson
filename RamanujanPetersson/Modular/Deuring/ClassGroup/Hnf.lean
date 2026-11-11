module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Injective
public import RamanujanPetersson.Modular.Deuring.ClassGroup.ExistsInvt

/-!
# Class groups: Hermite normal form of an ideal

Every nonzero ideal `I` of an imaginary quadratic order `O = ℤ[ω]` (`ω² = sω - m`) is
`(g) (a, ω - t)` with `g, a > 0` and `a c = t² - st + m` for some `c`.

## Main definitions

* `QOrd.yIdeal`: the ideal of `ℤ` formed by the `ω`-coordinates of the elements of `I`.
* `QOrd.zIdeal`: the ideal of `ℤ` of the integers lying in `I`.

## Main results

* `QOrd.nf_pos`: the norm form `x² + sxy + my²` is positive definite.
* `QOrd.exists_int_mem`: a nonzero ideal contains a nonzero integer.
* `QOrd.exists_hnf`: `I = (g) (a, ω - t)` with `g, a > 0` and `a c = t² - st + m`.
-/

@[expose] public section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}

omit [IsDomain O] in
/-- `x n = n` for `n ∈ ℤ`. -/
theorem x_cast (n : ℤ) : Q.x (n : O) = n := by
  have := Q.x_add n 0
  simpa using this

omit [IsDomain O] in
/-- `y n = 0` for `n ∈ ℤ`. -/
theorem y_cast (n : ℤ) : Q.y (n : O) = 0 := by
  have := Q.y_add n 0
  simpa using this

omit [IsDomain O] in
/-- `y (z + w) = y z + y w`. -/
theorem y_add' (z w : O) : Q.y (z + w) = Q.y z + Q.y w := by
  have h : z + w = ((Q.x z + Q.x w : ℤ) : O) + ((Q.y z + Q.y w : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z, Q.eq_xy w]
    push_cast; ring
  exact (Q.coord_unique h).2

omit [IsDomain O] in
/-- `y (n z) = n y z` for `n ∈ ℤ`. -/
theorem y_mul_int (n : ℤ) (z : O) : Q.y ((n : O) * z) = n * Q.y z := by
  have h : (n : O) * z = ((n * Q.x z : ℤ) : O) + ((n * Q.y z : ℤ) : O) * Q.ω := by
    conv_lhs => rw [Q.eq_xy z]
    push_cast; ring
  exact (Q.coord_unique h).2

omit [IsDomain O] in
/-- `y (n ω) = n` for `n ∈ ℤ`. -/
theorem y_omega_mul (n : ℤ) : Q.y ((n : O) * Q.ω) = n := by
  have := Q.y_add 0 n
  simpa using this

/-- The `ω`-coordinates of the elements of an ideal form an ideal of `ℤ`. -/
def yIdeal (Q : QOrd O) (I : Ideal O) : Ideal ℤ where
  carrier := {n | ∃ z ∈ I, Q.y z = n}
  add_mem' := by
    rintro _ _ ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩
    exact ⟨z + w, I.add_mem hz hw, Q.y_add' z w⟩
  zero_mem' := ⟨0, I.zero_mem, by simpa using Q.y_cast 0⟩
  smul_mem' := by
    rintro c _ ⟨z, hz, rfl⟩
    exact ⟨(c : O) * z, I.mul_mem_left _ hz, by simpa using Q.y_mul_int c z⟩

/-- The ideal of `ℤ` of the integers lying in the ideal `I`. -/
def zIdeal (I : Ideal O) : Ideal ℤ := I.comap (Int.castRingHom O)

omit [IsDomain O] in
/-- The norm form is positive definite: `x² + sxy + my² > 0` unless `x = y = 0`. -/
theorem nf_pos (Q : QOrd O) {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < Q.nf a b := by
  have h4 : 4 * Q.nf a b = (2 * a + Q.s * b) ^ 2 + (4 * Q.m - Q.s ^ 2) * b ^ 2 := by
    unfold nf; ring
  have hΔ : 0 < 4 * Q.m - Q.s ^ 2 := by have := Q.neg; omega
  rcases eq_or_ne b 0 with rfl | hb
  · have ha : a ≠ 0 := by simpa using h
    have : 0 < (2 * a) ^ 2 := by positivity
    nlinarith
  · have : 0 < b ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * a + Q.s * b)]

omit [IsDomain O] in
/-- A nonzero ideal of `O` contains a nonzero integer. -/
theorem exists_int_mem (Q : QOrd O) {I : Ideal O} (hI : I ≠ ⊥) : ∃ n : ℤ, n ≠ 0 ∧ (n : O) ∈ I := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  refine ⟨Q.nf (Q.x z) (Q.y z), (Q.nf_pos ?_).ne', ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hz0
    rw [Q.eq_xy z, hcon.1, hcon.2]; simp
  · rw [← Q.mul_cj z]
    exact I.mul_mem_right _ hz

/-- The Hermite normal form of a nonzero ideal: `I = (g) (a, ω - t)` for some `g, a > 0` and `t, c`
with `a c = t² - st + m`. -/
theorem exists_hnf (Q : QOrd O) {I : Ideal O} (hI : I ≠ ⊥) :
    ∃ g a t c : ℤ, 0 < g ∧ 0 < a ∧ Q.NormEq a t c ∧ I = Ideal.span {(g : O)} * Q.Iq a t := by
  obtain ⟨n0, hn0, hn0I⟩ := exists_int_mem Q hI
  obtain ⟨a0', ha0'⟩ := (IsPrincipalIdealRing.principal (zIdeal I)).principal
  obtain ⟨g', hg'⟩ := (IsPrincipalIdealRing.principal (yIdeal Q I)).principal
  have ha0'' : zIdeal I = Ideal.span {a0'} := ha0'
  have hg'' : yIdeal Q I = Ideal.span {g'} := hg'
  have hzI : ∀ n : ℤ, (n : O) ∈ I ↔ |a0'| ∣ n := fun n => by
    rw [abs_dvd, ← Ideal.mem_span_singleton, ← ha0'']
    simp [zIdeal]
  have hyI : ∀ n : ℤ, (∃ z ∈ I, Q.y z = n) ↔ |g'| ∣ n := fun n => by
    rw [abs_dvd, ← Ideal.mem_span_singleton, ← hg'']
    rfl
  set a0 := |a0'| with ha0def
  set g := |g'| with hgdef
  have ha0ne : a0 ≠ 0 := by
    intro h
    have := (hzI n0).1 hn0I
    rw [h] at this
    exact hn0 (zero_dvd_iff.1 this)
  have ha0pos : 0 < a0 := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ha0ne)
  have ha0I : (a0 : O) ∈ I := (hzI a0).2 dvd_rfl
  have hay : (∃ z ∈ I, Q.y z = a0) := ⟨(a0 : O) * Q.ω, I.mul_mem_right _ ha0I, Q.y_omega_mul a0⟩
  have hg_a0 : g ∣ a0 := (hyI a0).1 hay
  have hgne : g ≠ 0 := by
    intro h; rw [h] at hg_a0; exact ha0ne (zero_dvd_iff.1 hg_a0)
  have hgpos : 0 < g := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hgne)
  obtain ⟨z0, hz0I, hz0y⟩ := (hyI g).2 dvd_rfl
  set r := Q.x z0 with hr
  have hz0 : z0 = (r : O) + (g : O) * Q.ω := by rw [hr, ← hz0y]; exact Q.eq_xy z0
  have F1 : ∀ z ∈ I, ∃ k m : ℤ, z = (k : O) * z0 + (m : O) * a0 := by
    intro z hz
    obtain ⟨k, hk⟩ := (hyI (Q.y z)).1 ⟨z, hz, rfl⟩
    have hmem : z - (k : O) * z0 ∈ I := I.sub_mem hz (I.mul_mem_left _ hz0I)
    have hy0 : Q.y (z - (k : O) * z0) = 0 := by
      have e1 : z = (z - (k : O) * z0) + (k : O) * z0 := by ring
      have := Q.y_add' (z - (k : O) * z0) ((k : O) * z0)
      rw [← e1, Q.y_mul_int, hz0y, hk] at this
      linarith
    have hcast : z - (k : O) * z0 = ((Q.x (z - (k : O) * z0) : ℤ) : O) := by
      have := Q.eq_xy (z - (k : O) * z0)
      rw [hy0] at this; simpa using this
    rw [hcast] at hmem
    obtain ⟨m, hm⟩ := (hzI _).1 hmem
    refine ⟨k, m, ?_⟩
    have : z - (k : O) * z0 = ((a0 * m : ℤ) : O) := by rw [hcast, hm]
    push_cast at this
    linear_combination this
  have hωz0 : Q.ω * z0 = ((-(g * Q.m) : ℤ) : O) + ((r + g * Q.s : ℤ) : O) * Q.ω := by
    rw [hz0]; push_cast
    linear_combination (g : O) * Q.rel
  have hg_r : g ∣ r + g * Q.s := by
    apply (hyI _).1
    refine ⟨Q.ω * z0, I.mul_mem_left _ hz0I, ?_⟩
    rw [hωz0]; exact (Q.coord_unique rfl).2
  have hg_r' : g ∣ r := by
    have : g ∣ g * Q.s := dvd_mul_right _ _
    exact (dvd_add_left this).1 hg_r
  obtain ⟨a1, ha1⟩ := hg_a0
  obtain ⟨t', ht'⟩ := hg_r'
  set t := -t' with htdef
  have hz0' : z0 = (g : O) * (Q.ω - t) := by
    rw [hz0, ht']; push_cast [htdef]; ring
  have ha0' : (a0 : O) = (g : O) * a1 := by rw [ha1]; push_cast; ring
  have hgO : (g : O) ≠ 0 := QOrd.cast_ne Q hgne
  obtain ⟨k, m, hkm⟩ := F1 (Q.ω * z0) (I.mul_mem_left _ hz0I)
  have key : Q.ω * (Q.ω - (t : O)) = (k : O) * (Q.ω - t) + (m : O) * a1 := by
    apply mul_left_cancel₀ hgO
    rw [hz0', ha0'] at hkm
    linear_combination hkm
  have hrel := Q.rel
  have hk : k = Q.s - t ∧ m * a1 = k * t - Q.m := by
    have h0 : ((m * a1 - k * t + Q.m : ℤ) : O) + ((k - (Q.s - t) : ℤ) : O) * Q.ω = 0 := by
      push_cast
      linear_combination -key + hrel
    have := Q.lin_indep h0
    omega
  have ha1pos : 0 < a1 := by
    by_contra hneg
    push Not at hneg
    nlinarith
  refine ⟨g, a1, t, -m, hgpos, ha1pos, ?_, ?_⟩
  · change a1 * -m = t ^ 2 - Q.s * t + Q.m
    obtain ⟨hk1, hk2⟩ := hk
    rw [hk1] at hk2
    nlinarith
  · have hn : Q.NormEq a1 t (-m) := by
      change a1 * -m = t ^ 2 - Q.s * t + Q.m
      obtain ⟨hk1, hk2⟩ := hk
      rw [hk1] at hk2
      nlinarith
    ext z
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · intro hz
      obtain ⟨k', m', hz'⟩ := F1 z hz
      refine ⟨(k' : O) * (Q.ω - t) + (m' : O) * a1, ?_, ?_⟩
      · rw [Q.mem_Iq_iff hn]
        exact ⟨m', k', by ring⟩
      · rw [hz', hz0', ha0']; ring
    · rintro ⟨w, hw, rfl⟩
      rw [Q.mem_Iq_iff hn] at hw
      obtain ⟨p, q, rfl⟩ := hw
      have : (g : O) * ((p : O) * a1 + (q : O) * (Q.ω - t)) = (p : O) * a0 + (q : O) * z0 := by
        rw [hz0', ha0']; ring
      rw [this]
      exact I.add_mem (I.mul_mem_left _ ha0I) (I.mul_mem_left _ hz0I)

end QOrd

end RamanujanPetersson
