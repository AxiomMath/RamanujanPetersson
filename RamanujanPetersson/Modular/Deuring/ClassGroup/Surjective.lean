module

public import RamanujanPetersson.Modular.Deuring.ClassGroup.Hnf

/-!
# Class groups: every class comes from a primitive form

Every class in `ClassGroup O` of an imaginary quadratic order `O = ℤ[ω]` is the class of the ideal
`(a, ω - (s - b)/2)` of a primitive positive definite form `[a, b, c]` with `4ac - b² = 4m - s²`.

## Main results

* `QOrd.prim_of_invt`: if `(a, ω - t)` is invertible, then `gcd(a, s - 2t, c) = 1`.
* `QOrd.exists_form_cls`: every ideal class is the class of a primitive form.
-/

@[expose] public section

namespace RamanujanPetersson

namespace QOrd

variable {O : Type*} [CommRing O] [IsDomain O] {Q : QOrd O}

omit [IsDomain O] in
/-- If `a c = t² - st + m` and `e` divides `a`, `c` and `s - 2t`, then
`(ω - t) (a, ω - t) ⊆ (e) (a, ω - t)`. -/
theorem u_mul_Iq_le {a t c e : ℤ} (hb : ∀ b, 2 * t = Q.s - b → e ∣ b) (hea : e ∣ a) (hec : e ∣ c)
    (h : Q.NormEq a t c) :
    Ideal.span {Q.ω - (t : O)} * Q.Iq a t ≤ Ideal.span {(e : O)} * Q.Iq a t := by
  rw [Ideal.mul_le]
  intro r hr z hz
  rw [Ideal.mem_span_singleton'] at hr
  obtain ⟨ρ, rfl⟩ := hr
  rw [Q.mem_Iq_iff h] at hz
  obtain ⟨p, q, rfl⟩ := hz
  obtain ⟨a', ha'⟩ := hea
  obtain ⟨c', hc'⟩ := hec
  obtain ⟨b', hb'⟩ := hb (Q.s - 2 * t) (by ring)
  have hsq := Q.u_sq (a := a) (b := Q.s - 2 * t) (c := c) (t := t) (by ring) h
  have hmem : (e : O) * (((-q * c' : ℤ) : O) * a + ((p * a' + q * b' : ℤ) : O) * (Q.ω - t)) ∈
      Ideal.span {(e : O)} * Q.Iq a t := by
    refine Ideal.mul_mem_mul (Ideal.subset_span (by simp)) ?_
    rw [Q.mem_Iq_iff h]
    exact ⟨-q * c', p * a' + q * b', rfl⟩
  have : (Q.ω - (t : O)) * ((p : O) * a + (q : O) * (Q.ω - t)) =
      (e : O) * (((-q * c' : ℤ) : O) * a + ((p * a' + q * b' : ℤ) : O) * (Q.ω - t)) := by
    have zc : ∀ {x y : ℤ}, x = y → (x : O) = y := fun h => by rw [h]
    have ha'O : (a : O) = e * a' := by have := zc ha'; push_cast at this; exact this
    have hc'O : (c : O) = e * c' := by have := zc hc'; push_cast at this; exact this
    have hb'O : (Q.s : O) - 2 * t = e * b' := by have := zc hb'; push_cast at this; exact this
    push_cast at hsq ⊢
    linear_combination (q : O) * hsq + (p : O) * (Q.ω - t) * ha'O + (q : O) * (Q.ω - t) * hb'O -
      (q : O) * a * hc'O
  have e2 : ρ * (Q.ω - (t : O)) * ((p : O) * a + (q : O) * (Q.ω - t)) =
      ρ * ((Q.ω - (t : O)) * ((p : O) * a + (q : O) * (Q.ω - t))) := by ring
  rw [e2, this]
  exact Ideal.mul_mem_left _ ρ hmem

/-- If `a > 0`, `a c = t² - st + m` and `(a, ω - t)` is invertible, then `gcd(a, s - 2t, c) = 1`.
-/
theorem prim_of_invt {a t c : ℤ} (ha : 0 < a) (h : Q.NormEq a t c) (hinv : Invt (Q.Iq a t)) :
    Int.gcd (Int.gcd a (Q.s - 2 * t)) c = 1 := by
  set e : ℤ := ((Int.gcd (Int.gcd a (Q.s - 2 * t)) c : ℕ) : ℤ) with hedef
  have d1 : e ∣ ((Int.gcd a (Q.s - 2 * t) : ℕ) : ℤ) := Int.gcd_dvd_left _ _
  have d2 : e ∣ c := Int.gcd_dvd_right _ _
  have d3 : ((Int.gcd a (Q.s - 2 * t) : ℕ) : ℤ) ∣ a := Int.gcd_dvd_left _ _
  have d4 : ((Int.gcd a (Q.s - 2 * t) : ℕ) : ℤ) ∣ Q.s - 2 * t := Int.gcd_dvd_right _ _
  have hepos : 0 < e := by
    have : Int.gcd a (Q.s - 2 * t) ≠ 0 := by
      have := Int.gcd_pos_of_ne_zero_left (Q.s - 2 * t) ha.ne'
      omega
    have : 0 < Int.gcd (Int.gcd a (Q.s - 2 * t)) c := by
      apply Int.gcd_pos_of_ne_zero_left
      exact_mod_cast this
    exact Nat.cast_pos.2 this
  have hle := Q.u_mul_Iq_le (a := a) (t := t) (c := c) (e := e) (fun b hb => by
    have : b = Q.s - 2 * t := by omega
    rw [this]; exact d1.trans d4) (d1.trans d3) d2 h
  obtain ⟨J, n, hn, hIJ⟩ := hinv
  have hle2 : Ideal.span {Q.ω - (t : O)} * Ideal.span {n} ≤
      Ideal.span {(e : O)} * Ideal.span {n} := by
    calc Ideal.span {Q.ω - (t : O)} * Ideal.span {n}
        = Ideal.span {Q.ω - (t : O)} * (Q.Iq a t * J) := by rw [hIJ]
      _ = (Ideal.span {Q.ω - (t : O)} * Q.Iq a t) * J := by rw [mul_assoc]
      _ ≤ (Ideal.span {(e : O)} * Q.Iq a t) * J := Ideal.mul_mono_left hle
      _ = Ideal.span {(e : O)} * (Q.Iq a t * J) := by rw [mul_assoc]
      _ = Ideal.span {(e : O)} * Ideal.span {n} := by rw [hIJ]
  have hmem : (Q.ω - (t : O)) * n ∈ Ideal.span {(e : O)} * Ideal.span {n} :=
    hle2 (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  rw [Ideal.span_singleton_mul_span_singleton, Ideal.mem_span_singleton'] at hmem
  obtain ⟨w, hw⟩ := hmem
  have hwe : w * e = Q.ω - (t : O) := by
    apply mul_right_cancel₀ hn
    linear_combination hw
  have hy : Q.y (Q.ω - (t : O)) = 1 := by
    have : Q.ω - (t : O) = ((-t : ℤ) : O) + ((1 : ℤ) : O) * Q.ω := by push_cast; ring
    rw [this]; exact Q.y_add _ _
  have hy2 : Q.y (w * e) = e * Q.y w := by
    rw [mul_comm]; exact Q.y_mul_int e w
  rw [hwe, hy] at hy2
  have he1 : e = 1 := Int.eq_one_of_dvd_one hepos.le ⟨Q.y w, hy2⟩
  have h' : ((Int.gcd (Int.gcd a (Q.s - 2 * t)) c : ℕ) : ℤ) = 1 := he1
  exact_mod_cast h'

/-- Every class `c ∈ ClassGroup O` is `Q.Phi h` for a primitive positive definite form `[a, b, c']`
with `4ac' - b² = 4m - s²`. -/
theorem exists_form_cls (c : ClassGroup O) :
    ∃ a b c' : ℤ, ∃ h : Q.IsPF a b c', Q.Phi h = c := by
  refine ClassGroup.induction (FractionRing O) (fun J => ?_) c
  obtain ⟨I, hI, hJ⟩ := exists_invt_cls J
  rw [hJ]
  obtain ⟨J', x, hx, hIJ⟩ := hI
  have hIne : I ≠ ⊥ := by
    rintro rfl
    rw [Ideal.bot_mul] at hIJ
    have : x ∈ Ideal.span {x} := Ideal.subset_span (by simp)
    rw [← hIJ] at this
    exact hx (by simpa using this)
  obtain ⟨g, a, t, c, hg, ha, hn, hIeq⟩ := exists_hnf Q hIne
  have hinv : Invt (Q.Iq a t) := by
    refine ⟨Ideal.span {(g : O)} * J', x, hx, ?_⟩
    rw [hIeq] at hIJ
    rw [← hIJ]; ring
  have hprim := prim_of_invt ha hn hinv
  have hpf : Q.IsPF a (Q.s - 2 * t) c := by
    refine ⟨ha, ?_, hprim⟩
    have h0 : a * c = t ^ 2 - Q.s * t + Q.m := hn
    nlinarith
  refine ⟨a, Q.s - 2 * t, c, hpf, ?_⟩
  symm
  have hI' : Invt I := ⟨J', x, hx, by rw [hIeq] at hIJ ⊢; exact hIJ⟩
  refine (Invt.cls_eq_iff hI' hpf.invt).2 ⟨1, g, one_ne_zero, QOrd.cast_ne Q hg.ne', ?_⟩
  have htof : Q.tOf (Q.s - 2 * t) = t := by unfold tOf; omega
  rw [Iform, htof, hIeq, Ideal.span_singleton_one, Ideal.top_mul]

end QOrd

end RamanujanPetersson
