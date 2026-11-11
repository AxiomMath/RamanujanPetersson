module

public import RamanujanPetersson.Gamma0.Modular.Level.BoundMuAux

/-!
# Counting solutions of linear equations in `ZMod N`

For `x ∈ ZMod N` let `g = gcd(N, x.val)`. Then `b x = 0` if and only if `N / g ∣ b.val`, and the
equation `b x = c` has `g` solutions `b` if `g ∣ c.val` and none otherwise. A vector
`v ∈ (ZMod N)²` is primitive (`addOrderOf v = N`) if and only if `gcd(N, (v 0).val)` and
`(v 1).val` are coprime, and for `g ∣ N` exactly `φ(N / g)` elements `x ∈ ZMod N` have
`gcd(N, x.val) = g` (`φ` is Euler's totient function). The number `Tcnt_bdmu N a d` of triples
`(x₀, x₁, b)` with `(x₀, x₁)` primitive, `a x₀ = 0` and `b x₀ = d x₁` is
`N ∑_{g ∣ N, (N/g) ∣ a.val, g ∣ d.val} φ(N/g) φ(g)`, which is symmetric in `a` and `d`.

## Main definitions

* `Tcnt_bdmu N a d`: the number of triples `(x₀, x₁, b) ∈ (ZMod N)³` with `(x₀, x₁)` primitive,
  `a x₀ = 0` and `b x₀ = d x₁`.

## Main results

* `cnt_sol_bdmu`: `b x = c` has `gcd(N, x.val)` solutions `b ∈ ZMod N` if `gcd(N, x.val) ∣ c.val`,
  and none otherwise.
* `prim_iff_bdmu`: `addOrderOf v = N` if and only if `gcd(gcd(N, (v 0).val), (v 1).val) = 1`.
* `cnt_gcd_bdmu`: for `g ∣ N`, `#{x : ZMod N | gcd(N, x.val) = g} = φ(N / g)`.
* `Tcnt_formula_bdmu`: `Tcnt_bdmu N a d = N ∑_{g ∣ N, (N/g) ∣ a.val, g ∣ d.val} φ(N/g) φ(g)`.
* `Tcnt_symm_bdmu`: `Tcnt_bdmu N a d = Tcnt_bdmu N d a`.
-/

@[expose] public noncomputable section

namespace RamanujanPeterssonGeneral

open Finset

section

variable {N : ℕ} [NeZero N]

/-- For `g ∣ N` and a predicate `P` on `ℕ` with period `g`, the number of `x : ZMod N` with
`P x.val` is `N / g` times the number of `k < g` with `P k`. -/
theorem cnt_periodic_bdmu (P : ℕ → Prop) [DecidablePred P] (g : ℕ) (hg : g ∣ N)
    (hper : ∀ n, P (n + g) ↔ P n) :
    ∑ x : ZMod N, (if P x.val then (1 : ℚ) else 0) =
      ((N / g : ℕ) : ℚ) * ∑ k ∈ Finset.range g, (if P k then (1 : ℚ) else 0) := by
  have hN := NeZero.ne N
  obtain ⟨t, ht⟩ := hg
  have htN : N / g = t := by
    have : g ≠ 0 := by rintro rfl; simp at ht; exact hN ht
    rw [ht]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero this)
  rw [← sum_range_zmod_bdmu N (fun x => if P x.val then (1 : ℚ) else 0)]
  have h1 : ∑ b ∈ Finset.range N, (if P (b : ZMod N).val then (1 : ℚ) else 0) =
      ∑ b ∈ Finset.range N, (if P b then (1 : ℚ) else 0) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hb)]
  rw [h1, htN, ht, mul_comm g t]
  exact sum_range_mul_periodic_bdmu (fun k => if P k then (1 : ℚ) else 0) g
    (fun n => by simp only [hper]) t

/-- For `m ∣ N`, the number of `x : ZMod N` with `m ∣ x.val` is `N / m`. -/
theorem cnt_dvd_bdmu (m : ℕ) (hm : m ∣ N) :
    ∑ x : ZMod N, (if m ∣ x.val then (1 : ℚ) else 0) = ((N / m : ℕ) : ℚ) := by
  have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [cnt_periodic_bdmu (fun k => m ∣ k) m hm (fun n => by simp)]
  have : ∑ k ∈ Finset.range m, (if m ∣ k then (1 : ℚ) else 0) = 1 := by
    rw [Finset.sum_boole]
    have : Finset.filter (fun k => m ∣ k) (Finset.range m) = {0} := by
      ext k; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; exact Nat.eq_zero_of_dvd_of_lt h2 h1
      · rintro rfl; exact ⟨hm0, dvd_zero _⟩
    rw [this]; simp
  rw [this, mul_one]

/-- For `g ∣ N`, the number of `x : ZMod N` with `x.val` coprime to `g` is `(N / g) φ(g)`. -/
theorem cnt_coprime_bdmu (g : ℕ) (hg : g ∣ N) :
    ∑ x : ZMod N, (if Nat.Coprime g x.val then (1 : ℚ) else 0) =
      ((N / g : ℕ) : ℚ) * (g.totient : ℚ) := by
  rw [cnt_periodic_bdmu (fun k => Nat.Coprime g k) g hg (fun n => by simp [Nat.coprime_add_self_right])]
  congr 1
  rw [Finset.sum_boole, Nat.totient]

/-- `0 < gcd(N, x.val)` for `x : ZMod N`. -/
theorem gcd_pos_bdmu (x : ZMod N) : 0 < N.gcd x.val :=
  Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne N))

/-- `x` and `gcd(N, x.val)` divide each other in `ZMod N`: `gcd(N, x.val) = x s` and
`x = gcd(N, x.val) m` for some `s`, `m`. -/
theorem ideal_bdmu (x : ZMod N) : ∃ s m : ZMod N,
    ((N.gcd x.val : ℕ) : ZMod N) = x * s ∧ x = ((N.gcd x.val : ℕ) : ZMod N) * m := by
  refine ⟨((Nat.gcdB N x.val : ℤ) : ZMod N), ((x.val / N.gcd x.val : ℕ) : ZMod N), ?_, ?_⟩
  · have h := Nat.gcd_eq_gcd_ab N x.val
    have := congrArg (Int.cast : ℤ → ZMod N) h
    push_cast at this
    simpa using this
  · have h : x.val = N.gcd x.val * (x.val / N.gcd x.val) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    conv_lhs => rw [← ZMod.natCast_zmod_val x, h]
    push_cast; rfl

/-- In `ZMod N`, `b x = 0` if and only if `N / gcd(N, x.val)` divides `b.val`. -/
theorem mul_eq_zero_iff_bdmu (b x : ZMod N) : b * x = 0 ↔ (N / N.gcd x.val) ∣ b.val := by
  obtain ⟨s, m, h1, h2⟩ := ideal_bdmu x
  set g := N.gcd x.val with hg
  have hgN : g ∣ N := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := gcd_pos_bdmu x
  have e1 : b * x = 0 ↔ b * (g : ZMod N) = 0 := by
    constructor
    · intro h; rw [h1, ← mul_assoc, h]; simp
    · intro h
      have : b * x = (b * g) * m := by rw [mul_assoc, ← h2]
      rw [this, h]; simp
  have e2 : b * (g : ZMod N) = 0 ↔ (N / g) ∣ b.val := by
    have : b * (g : ZMod N) = ((g * b.val : ℕ) : ZMod N) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [this, ZMod.natCast_eq_zero_iff]
    have := Nat.mul_dvd_mul_iff_left (a := g) (b := N / g) (c := b.val) hg0
    rwa [Nat.mul_div_cancel' hgN] at this
  rw [e1, e2]

/-- In `ZMod N`, `b x = c` has a solution `b` if and only if `gcd(N, x.val) ∣ c.val`. -/
theorem solvable_bdmu (x c : ZMod N) : (∃ b, b * x = c) ↔ N.gcd x.val ∣ c.val := by
  obtain ⟨s, m, h1, h2⟩ := ideal_bdmu x
  set g := N.gcd x.val with hg
  have hgN : g ∣ N := Nat.gcd_dvd_left _ _
  constructor
  · rintro ⟨b, rfl⟩
    have : b * x = ((g * (b * m).val : ℕ) : ZMod N) := by
      push_cast; rw [ZMod.natCast_zmod_val]
      conv_lhs => rw [h2]
      ring
    rw [this, ZMod.val_natCast]
    exact (Nat.dvd_mod_iff hgN).2 (dvd_mul_right _ _)
  · rintro ⟨t, ht⟩
    refine ⟨(t : ZMod N) * s, ?_⟩
    have : c = (c.val : ZMod N) := (ZMod.natCast_zmod_val c).symm
    rw [this, ht]; push_cast
    rw [h1]; ring

/-- The number of `b : ZMod N` with `b x = c` is `gcd(N, x.val)` if `gcd(N, x.val) ∣ c.val`, and
`0` otherwise. -/
theorem cnt_sol_bdmu (x c : ZMod N) :
    ∑ b : ZMod N, (if b * x = c then (1 : ℚ) else 0) =
      if N.gcd x.val ∣ c.val then (N.gcd x.val : ℚ) else 0 := by
  have hg0 : 0 < N.gcd x.val := gcd_pos_bdmu x
  have hgN : N.gcd x.val ∣ N := Nat.gcd_dvd_left _ _
  split_ifs with h
  · obtain ⟨b0, hb0⟩ := (solvable_bdmu x c).2 h
    have : ∑ b : ZMod N, (if b * x = c then (1 : ℚ) else 0) =
        ∑ b : ZMod N, (if b * x = 0 then (1 : ℚ) else 0) := by
      refine Fintype.sum_equiv (Equiv.subRight b0) _ _ fun b => ?_
      simp only [Equiv.subRight_apply, sub_mul, hb0]
      simp [sub_eq_zero]
    rw [this]
    simp only [mul_eq_zero_iff_bdmu]
    rw [cnt_dvd_bdmu _ (Nat.div_dvd_of_dvd hgN), Nat.div_div_self hgN (NeZero.ne N)]
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right]
    intro hb
    exact h ((solvable_bdmu x c).1 ⟨b, hb⟩)

/-- In `ZMod N`, `n • x = 0` if and only if `N ∣ n x.val`. -/
theorem nsmul_val_bdmu (n : ℕ) (x : ZMod N) : n • x = 0 ↔ N ∣ n * x.val := by
  rw [nsmul_eq_mul]
  have : (n : ZMod N) * x = ((n * x.val : ℕ) : ZMod N) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [this, ZMod.natCast_eq_zero_iff]

/-- For `v : Fin 2 → ZMod N`, `n • v = 0` if and only if `n • v 0 = 0` and `n • v 1 = 0`. -/
theorem nsmul_vec_zero_bdmu (n : ℕ) (v : Fin 2 → ZMod N) :
    n • v = 0 ↔ n • v 0 = 0 ∧ n • v 1 = 0 := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1

/-- `v ∈ (ZMod N)²` has additive order `N` if and only if `gcd(N, (v 0).val)` and `(v 1).val` are
coprime. -/
theorem prim_iff_bdmu (v : Fin 2 → ZMod N) :
    addOrderOf v = N ↔ Nat.Coprime (N.gcd (v 0).val) (v 1).val := by
  set g0 := N.gcd (v 0).val with hg0
  have hg0N : g0 ∣ N := Nat.gcd_dvd_left _ _
  have hg0x : g0 ∣ (v 0).val := Nat.gcd_dvd_right _ _
  have hN0 := NeZero.ne N
  constructor
  · intro hv
    set e := Nat.gcd g0 (v 1).val with he
    have heg : e ∣ g0 := Nat.gcd_dvd_left _ _
    have hex1 : e ∣ (v 1).val := Nat.gcd_dvd_right _ _
    have heN : e ∣ N := heg.trans hg0N
    have hex0 : e ∣ (v 0).val := heg.trans hg0x
    have he0 : 0 < e := Nat.pos_of_dvd_of_pos heN (Nat.pos_of_ne_zero hN0)
    have key : ∀ x : ZMod N, e ∣ x.val → (N / e) • x = 0 := by
      intro x ⟨t, ht⟩
      rw [nsmul_val_bdmu, ht, ← mul_assoc, Nat.div_mul_cancel heN]
      exact dvd_mul_right _ _
    have h0 : (N / e) • v = 0 := (nsmul_vec_zero_bdmu _ _).2 ⟨key _ hex0, key _ hex1⟩
    have hd : addOrderOf v ∣ N / e := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hv] at hd
    have hpos : 0 < N / e := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) heN) he0
    have : N / e = N := Nat.le_antisymm (Nat.div_le_self _ _) (Nat.le_of_dvd hpos hd)
    rcases Nat.div_eq_self.1 this with h | h
    · exact absurd h hN0
    · exact h
  · intro hc
    have hN : N • v = 0 := by
      rw [nsmul_vec_zero_bdmu]
      constructor <;> simp [nsmul_val_bdmu]
    refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero hN) ?_
    set o := addOrderOf v
    have ho : o • v = 0 := addOrderOf_nsmul_eq_zero v
    rw [nsmul_vec_zero_bdmu, nsmul_val_bdmu, nsmul_val_bdmu] at ho
    obtain ⟨ho0, ho1⟩ := ho
    have hb1 := Nat.gcd_eq_gcd_ab g0 (v 1).val
    have hb2 := Nat.gcd_eq_gcd_ab N (v 0).val
    rw [hc] at hb1
    rw [← hg0] at hb2
    have : (N : ℤ) ∣ (o : ℤ) := by
      have e : (o : ℤ) = N * (o * Nat.gcdA N (v 0).val * Nat.gcdA g0 (v 1).val) +
          ((o * (v 0).val : ℕ) : ℤ) * (Nat.gcdB N (v 0).val * Nat.gcdA g0 (v 1).val) +
          ((o * (v 1).val : ℕ) : ℤ) * Nat.gcdB g0 (v 1).val := by
        push_cast
        calc (o : ℤ) = o * (1 : ℕ) := by simp
          _ = _ := by rw [hb1, hb2]; push_cast; ring
      rw [e]
      exact dvd_add (dvd_add (dvd_mul_right _ _) (Dvd.dvd.mul_right (by exact_mod_cast ho0) _))
        (Dvd.dvd.mul_right (by exact_mod_cast ho1) _)
    exact_mod_cast this

/-- For `g ∣ N`, the number of `x : ZMod N` with `gcd(N, x.val) = g` is `φ(N / g)`. -/
theorem cnt_gcd_bdmu (g : ℕ) (hg : g ∣ N) :
    (Finset.univ.filter (fun x : ZMod N => N.gcd x.val = g)).card = (N / g).totient := by
  have hN := NeZero.ne N
  have hg0 : 0 < g := Nat.pos_of_dvd_of_pos hg (Nat.pos_of_ne_zero hN)
  have h := IsAddCyclic.card_addOrderOf_eq_totient (α := ZMod N) (d := N / g)
    (by rw [ZMod.card]; exact Nat.div_dvd_of_dvd hg)
  rw [← h]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  have hx : addOrderOf x = N / N.gcd x.val := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact ZMod.addOrderOf_coe _ hN
  rw [hx]
  have hgx : N.gcd x.val ∣ N := Nat.gcd_dvd_left _ _
  constructor
  · rintro rfl; rfl
  · intro h2
    have := congrArg (fun m => N / m) h2
    simpa [Nat.div_div_self hgx hN, Nat.div_div_self hg hN] using this

/-- `∑_{x : ZMod N} F (gcd(N, x.val)) = ∑_{g ∣ N} φ(N / g) F g`. -/
theorem sum_gcd_fiber_bdmu (F : ℕ → ℚ) :
    ∑ x : ZMod N, F (N.gcd x.val) = ∑ g ∈ N.divisors, ((N / g).totient : ℚ) * F g := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := N.divisors)
    (g := fun x : ZMod N => N.gcd x.val) (f := fun x => F (N.gcd x.val))]
  · refine Finset.sum_congr rfl fun g hg => ?_
    have hgN : g ∣ N := Nat.dvd_of_mem_divisors hg
    rw [Finset.sum_congr rfl (g := fun _ => F g) (fun x hx => by rw [(mem_filter.1 hx).2]),
      Finset.sum_const, cnt_gcd_bdmu g hgN]
    simp
  · intro x _
    simp [Nat.mem_divisors, NeZero.ne N, Nat.gcd_dvd_left]

/-- The number of triples `(x₀, x₁, b) ∈ (ZMod N)³` with `gcd(N, x₀.val)` coprime to `x₁.val` (that
is, `(x₀, x₁)` primitive), `a x₀ = 0` and `b x₀ = d x₁`, as an element of `ℚ`. -/
def Tcnt_bdmu (N : ℕ) [NeZero N] (a d : ZMod N) : ℚ :=
  ∑ x0 : ZMod N, ∑ x1 : ZMod N, ∑ b : ZMod N,
    if (Nat.Coprime (N.gcd x0.val) x1.val ∧ a * x0 = 0 ∧ b * x0 = d * x1) then (1 : ℚ) else 0

/-- For fixed `x₀`, with `g = gcd(N, x₀.val)`: the number of pairs `(x₁, b)` counted in
`Tcnt_bdmu N a d` is `N φ(g)` if `a x₀ = 0` and `g ∣ d.val`, and `0` otherwise. -/
theorem inner_bdmu (a d x0 : ZMod N) :
    ∑ x1 : ZMod N, ∑ b : ZMod N,
      (if (Nat.Coprime (N.gcd x0.val) x1.val ∧ a * x0 = 0 ∧ b * x0 = d * x1) then (1 : ℚ) else 0) =
    (if a * x0 = 0 then (1 : ℚ) else 0) * (if N.gcd x0.val ∣ d.val then (1 : ℚ) else 0) *
      (N * (N.gcd x0.val).totient) := by
  set g := N.gcd x0.val with hg
  have hgN : g ∣ N := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := gcd_pos_bdmu x0
  have step1 : ∀ x1 : ZMod N, ∑ b : ZMod N,
      (if (Nat.Coprime g x1.val ∧ a * x0 = 0 ∧ b * x0 = d * x1) then (1 : ℚ) else 0) =
      (if Nat.Coprime g x1.val then (1 : ℚ) else 0) * (if a * x0 = 0 then (1 : ℚ) else 0) *
        (if g ∣ d.val then (g : ℚ) else 0) := by
    intro x1
    have : ∑ b : ZMod N,
      (if (Nat.Coprime g x1.val ∧ a * x0 = 0 ∧ b * x0 = d * x1) then (1 : ℚ) else 0) =
      (if Nat.Coprime g x1.val then (1 : ℚ) else 0) * (if a * x0 = 0 then (1 : ℚ) else 0) *
        ∑ b : ZMod N, (if b * x0 = d * x1 then (1 : ℚ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp_all
    rw [this, cnt_sol_bdmu, ← hg]
    by_cases hc : Nat.Coprime g x1.val
    · have : g ∣ (d * x1).val ↔ g ∣ d.val := by
        rw [ZMod.val_mul, Nat.dvd_mod_iff hgN]
        exact ⟨fun h => hc.dvd_of_dvd_mul_right h, fun h => h.mul_right _⟩
      simp only [this]
    · simp [hc]
  simp only [step1]
  rw [← Finset.sum_mul, ← Finset.sum_mul, cnt_coprime_bdmu g hgN]
  have hq : ((N / g : ℕ) : ℚ) * g = N := by
    exact_mod_cast Nat.div_mul_cancel hgN
  split_ifs <;> simp <;> nlinarith [hq]

/-- `Tcnt_bdmu N a d = N ∑_{g ∣ N, (N/g) ∣ a.val, g ∣ d.val} φ(N/g) φ(g)`, where `φ` is Euler's
totient function. -/
theorem Tcnt_formula_bdmu (a d : ZMod N) :
    Tcnt_bdmu N a d = N * ∑ g ∈ N.divisors, ((N / g).totient : ℚ) * (g.totient : ℚ) *
      ((if (N / g) ∣ a.val then (1 : ℚ) else 0) * (if g ∣ d.val then (1 : ℚ) else 0)) := by
  unfold Tcnt_bdmu
  simp only [inner_bdmu]
  simp only [mul_eq_zero_iff_bdmu]
  rw [sum_gcd_fiber_bdmu (N := N) (fun g => (if (N / g) ∣ a.val then (1 : ℚ) else 0) *
    (if g ∣ d.val then (1 : ℚ) else 0) * (N * g.totient)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => by ring

/-- `Tcnt_bdmu N a d = Tcnt_bdmu N d a`. -/
theorem Tcnt_symm_bdmu (a d : ZMod N) : Tcnt_bdmu N a d = Tcnt_bdmu N d a := by
  rw [Tcnt_formula_bdmu, Tcnt_formula_bdmu]
  congr 1
  rw [← Nat.sum_div_divisors N]
  refine Finset.sum_congr rfl fun g hg => ?_
  have hgN : g ∣ N := Nat.dvd_of_mem_divisors hg
  rw [Nat.div_div_self hgN (NeZero.ne N)]
  ring

end

end RamanujanPeterssonGeneral
