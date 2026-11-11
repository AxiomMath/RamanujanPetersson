module

public import RamanujanPetersson.Gamma0.Modular.Level.ClassGlueG
public import RamanujanPetersson.Gamma0.Modular.Level.ClassRepEll
public import RamanujanPetersson.Gamma0.Modular.Level.ClassRepHyp
public import RamanujanPetersson.Modular.ES.ClassNumberHD

/-!
# The class sum over a trace fibre

Let `S` be a finite set of integer matrices of determinant `n ≥ 1`, let `c : Mat2 → ℂ` satisfy
property (C) on `S` (for every `M₀` of determinant `n`, the sum of `c M` over the `M ∈ S` that are
`±SL₂(ℤ)`-conjugate to `M₀` is the Popa–Zagier weight `pzWeight M₀`), and let `g` be constant on
`PMConj`-classes. For each `t`, the sum `∑_{M ∈ S, |tr M| = t} c M g M` is the sum of an elliptic
term (a sum over the reduced forms of discriminant `t² - 4n`), a split hyperbolic term (over the
factorisations `n = d e` with `d < e` and `d + e = t`) and a scalar term (present only when `n` is
a square and `t = 2√n`).

## Main definitions

* `hypSet n t`: the divisors `d` of `n` with `d² < n` and `n / d + d = t`.
* `scalRep s`: the scalar matrix `[[s, 0], [0, s]]`.

## Main results

* `hyp_params`: for `n ≥ 1`, if `t² - 4n` is the square of a positive integer, then `hypSet n t` is
  nonempty.
* `fiber_of_R`: the sum over the fibre `|tr M| = t` is `∑ r ∈ R, pzWeight r * g r` for any set `R`
  of pairwise non-conjugate matrices of determinant `n` and `|trace| = t` meeting every class of
  nonzero weight in the fibre.
* `fiber_sum`: the decomposition of the sum over the fibre into the elliptic, split hyperbolic and
  scalar terms.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- `redForms D` is empty for `D ≤ 0`. -/
lemma redForms_eq_empty (D : ℤ) (hD : D ≤ 0) : redForms D = ∅ := by
  unfold redForms
  simp [Finset.Icc_eq_empty_of_lt (show D < 1 by omega)]

/-- The divisors `d` of `n` with `d² < n` and `n / d + d = t`. -/
def hypSet (n t : ℕ) : Finset ℕ := n.divisors.filter fun d => d * d < n ∧ n / d + d = t

/-- Every `d ∈ hypSet n t` satisfies `0 < d < n / d`, `d * (n / d) = n` and `n / d + d = t`. -/
lemma hypSet_facts {n t d : ℕ} (hd : d ∈ hypSet n t) :
    0 < d ∧ d < n / d ∧ d * (n / d) = n ∧ n / d + d = t := by
  simp only [hypSet, Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, hn⟩, hlt, ht⟩ := hd
  have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
  refine ⟨hdpos, ?_, hmul, ht⟩
  by_contra hcon
  push Not at hcon
  have : d * (n / d) ≤ d * d := Nat.mul_le_mul_left d hcon
  omega

/-- `hypSet n t` has at most one element. -/
lemma hypSet_subsingleton {n t d d' : ℕ} (hd : d ∈ hypSet n t) (hd' : d' ∈ hypSet n t) :
    d = d' := by
  obtain ⟨h0, h1, h2, h3⟩ := hypSet_facts hd
  obtain ⟨h0', h1', h2', h3'⟩ := hypSet_facts hd'
  set e := n / d
  set e' := n / d'
  have a1 : (e : ℤ) + d = e' + d' := by exact_mod_cast h3.trans h3'.symm
  have a2 : (d : ℤ) * e = d' * e' := by exact_mod_cast h2.trans h2'.symm
  have a3 : (d : ℤ) < e := by exact_mod_cast h1
  have a4 : (d' : ℤ) < e' := by exact_mod_cast h1'
  have : (d : ℤ) = d' := by nlinarith
  exact_mod_cast this

/-- For `1 ≤ n` and `t² ≤ 4n`, `hypSet n t` is empty. -/
lemma hypSet_eq_empty_of_le (n t : ℕ) (hn : 1 ≤ n) (h : (t : ℤ) ^ 2 ≤ 4 * n) :
    hypSet n t = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨h0, h1, h2, h3⟩ := hypSet_facts hd
  set e := n / d
  have a1 : (e : ℤ) + d = t := by exact_mod_cast h3
  have a2 : (d : ℤ) * e = n := by exact_mod_cast h2
  have a3 : (d : ℤ) < e := by exact_mod_cast h1
  nlinarith

/-- For `1 ≤ n` and `0 < u` with `t² - 4n = u²`, `hypSet n t` is nonempty. -/
lemma hyp_params (n t u : ℕ) (hn : 1 ≤ n) (hu : 0 < u)
    (h : (t : ℤ) ^ 2 - 4 * n = (u : ℤ) ^ 2) : (hypSet n t).Nonempty := by
  have hab : ((t : ℤ) - u) * ((t : ℤ) + u) = 4 * n := by linear_combination h
  have heven : Even ((t : ℤ) - u) := by
    by_contra hodd
    rw [Int.not_even_iff_odd] at hodd
    have h2 : Odd ((t : ℤ) + u) := by
      have : (t : ℤ) + u = ((t : ℤ) - u) + 2 * u := by ring
      rw [this]; exact hodd.add_even (even_two_mul _)
    have h3 := hodd.mul h2
    rw [hab] at h3
    exact (Int.not_even_iff_odd.2 h3) ⟨2 * n, by ring⟩
  obtain ⟨m, hm⟩ := heven
  set l : ℤ := m + u with hl
  have htlm : (t : ℤ) = l + m := by omega
  have hlmn : l * m = n := by
    have : (t : ℤ) = 2 * m + u := by omega
    rw [this] at h
    nlinarith
  have hmpos : 0 < m := by
    by_contra hm0
    push Not at hm0
    have : (0 : ℤ) ≤ l + m := by rw [← htlm]; positivity
    have : 0 < l * m := by rw [hlmn]; exact_mod_cast hn
    nlinarith
  have hupos : (0 : ℤ) < u := by exact_mod_cast hu
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = m := ⟨m.toNat, Int.toNat_of_nonneg hmpos.le⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = l := ⟨l.toNat, Int.toNat_of_nonneg (by omega)⟩
  have hde : d * e = n := by
    have : (d : ℤ) * e = n := by rw [hd, he, mul_comm]; exact hlmn
    exact_mod_cast this
  have hte : e + d = t := by
    have : (e : ℤ) + d = t := by rw [hd, he, htlm]
    exact_mod_cast this
  have hdlt : d < e := by
    have : (d : ℤ) < e := by rw [hd, he]; omega
    exact_mod_cast this
  have hdpos : 0 < d := by exact_mod_cast (hd ▸ hmpos)
  refine ⟨d, ?_⟩
  simp only [hypSet, Finset.mem_filter, Nat.mem_divisors]
  have hnd : n / d = e := by rw [← hde]; exact Nat.mul_div_cancel_left e hdpos
  refine ⟨⟨⟨e, hde.symm⟩, by omega⟩, ?_, by rw [hnd]; exact hte⟩
  calc d * d < d * e := Nat.mul_lt_mul_of_pos_left hdlt hdpos
    _ = n := hde

open Classical in
/-- Let `S` consist of matrices of determinant `n`, let
`∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀` for every `M₀` of determinant `n`, and let `g` be
constant on `PMConj`-classes. If `R` is a set of pairwise non-conjugate matrices of determinant `n`
and `|trace| = t` that meets the `PMConj`-class of every such matrix `M` with `pzWeight M ≠ 0`,
then `∑ M ∈ S with |tr M| = t, c M * g M = ∑ r ∈ R, pzWeight r * g r`. -/
lemma fiber_of_R (n : ℕ) (S : Finset Mat2) (c g : Mat2 → ℂ) (hS : ∀ M ∈ S, M.det = n)
    (hg : ∀ M N, PMConj M N → g N = g M)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = (pzWeight M₀ : ℂ))
    (t : ℕ) (R : Finset Mat2) (h1 : ∀ r ∈ R, r.det = n ∧ r.trace.natAbs = t)
    (h2 : ∀ M : Mat2, M.det = n → M.trace.natAbs = t → pzWeight M ≠ 0 → ∃ r ∈ R, PMConj r M)
    (h3 : ∀ r ∈ R, ∀ r' ∈ R, PMConj r r' → r = r') :
    ∑ M ∈ S with M.trace.natAbs = t, c M * g M = ∑ r ∈ R, (pzWeight r : ℂ) * g r := by
  have hfilt : S.filter (fun M => M.trace.natAbs = t) =
      S.filter (fun M => M.det = (n : ℤ) ∧ M.trace.natAbs = t) := by
    ext M
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1, hS M h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  rw [hfilt]
  convert glue_sum_g n S c g hS hg hC (fun M => M.det = (n : ℤ) ∧ M.trace.natAbs = t) (fun M hM => hM.1)
    (fun M N hM hMN => ⟨by rw [hMN.det_eq, hM.1], by rw [hMN.trace_natAbs_eq, hM.2]⟩) R h1
    (fun M hM hw => h2 M hM.1 hM.2 hw) h3

/-- If `det M = n` and `|tr M| = t`, then `(tr M)² - 4 det M = t² - 4n`. -/
lemma discr_of_fiber {n t : ℕ} {M : Mat2} (hdet : M.det = n) (htr : M.trace.natAbs = t) :
    M.trace ^ 2 - 4 * M.det = (t : ℤ) ^ 2 - 4 * n := by
  rw [hdet, ← htr, Int.natAbs_sq]

/-- The scalar matrix `[[s, 0], [0, s]]`. -/
def scalRep (s : ℤ) : Mat2 := !![s, 0; 0, s]

/-- If `n = s²`, every scalar matrix `M` (`M 0 1 = M 1 0 = 0`, `M 0 0 = M 1 1`) of determinant `n`
satisfies `PMConj (scalRep s) M`. -/
lemma scalar_fiber_cls {n : ℕ} {s : ℕ} (hns : (n : ℤ) = s * s) (M : Mat2)
    (hdet : M.det = n) (hsc : M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 = M 1 1) :
    PMConj (scalRep s) M := by
  obtain ⟨h01, h10, h00⟩ := hsc
  have hM' : M = !![M 0 0, 0; 0, M 0 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, h00]
  rw [Matrix.det_fin_two, h01, h10] at hdet
  have hm : M 0 0 * M 0 0 = (s : ℤ) * s := by
    rw [← hns, ← hdet, ← h00]; ring
  generalize M 0 0 = m at hM' hm
  subst hM'
  rcases mul_self_eq_mul_self_iff.1 hm with hm | hm
  · exact ⟨1, Or.inl (by simp [scalRep, hm])⟩
  · refine ⟨1, Or.inr ?_⟩
    simp [scalRep, hm]

open Classical in
/-- Let `S` consist of matrices of determinant `n ≥ 1`, let
`∑ M ∈ S with PMConj M₀ M, c M = pzWeight M₀` for every `M₀` of determinant `n`, and let `g` be
constant on `PMConj`-classes. Then `∑ M ∈ S with |tr M| = t, c M * g M` is the sum of three terms:
`-∑ hurwitzWeight a b c * (g (matOf t x) + g (matOf t (negF x)))` over
`x = [a, b, c] ∈ redForms (4n - t²)`, the `negF` term only for `t ≠ 0`; the sum of
`g (hypRep (n / d) d b)` over `d ∈ hypSet n t` and `0 ≤ b < n / d - d`; and `g (scalRep √n) / 6` if
`n` is a square and `t = 2√n` (`√n = Nat.sqrt n`), `0` otherwise. -/
theorem fiber_sum (n : ℕ) (hn : 1 ≤ n) (S : Finset Mat2) (c g : Mat2 → ℂ)
    (hS : ∀ M ∈ S, M.det = n) (hg : ∀ M N, PMConj M N → g N = g M)
    (hC : ∀ M₀ : Mat2, M₀.det = n → ∑ M ∈ S with PMConj M₀ M, c M = (pzWeight M₀ : ℂ))
    (t : ℕ) :
    ∑ M ∈ S with M.trace.natAbs = t, c M * g M =
      -(∑ x ∈ redForms (4 * n - (t : ℤ) ^ 2), (hurwitzWeight x.1 x.2.1 x.2.2 : ℂ) *
          (g (matOf t x) + if t = 0 then 0 else g (matOf t (negF x)))) +
        ∑ d ∈ hypSet n t, ∑ b ∈ Finset.range (n / d - d), g (hypRep ((n / d : ℕ) : ℤ) (d : ℤ) b) +
        (if t = 2 * Nat.sqrt n ∧ IsSquare n then
          (1 / 6 : ℂ) * g (scalRep (Nat.sqrt n : ℤ)) else 0) := by
  have hsc0 : t = 2 * Nat.sqrt n ∧ IsSquare n → (t : ℤ) ^ 2 = 4 * n := by
    rintro ⟨h1, ⟨r, hr⟩⟩
    have : Nat.sqrt n = r := by rw [hr]; exact Nat.sqrt_eq r
    rw [h1, this]
    have : (n : ℤ) = r * r := by exact_mod_cast hr
    push_cast; rw [this]; ring
  rcases lt_trichotomy ((t : ℤ) ^ 2) (4 * n) with hlt | heq | hgt
  · obtain ⟨e1, e2, e3⟩ := ellR_spec n t hn hlt
    rw [fiber_of_R n S c g hS hg hC t (ellR n t) e1 (fun M a b _ => e2 M a b) e3,
      ellR_sum n t hlt, hypSet_eq_empty_of_le n t hn hlt.le, ite_eq_right (fun h => by
        have := hsc0 h; omega)]
    simp
  · have ht0 : t ≠ 0 := by
      rintro rfl
      have : (n : ℤ) = 0 := by simpa using heq
      omega
    have h2 : (2 : ℕ) ∣ t := by
      apply Nat.Prime.dvd_of_dvd_pow Nat.prime_two (n := 2)
      have : t ^ 2 = 4 * n := by exact_mod_cast heq
      rw [this]; exact ⟨2 * n, by ring⟩
    obtain ⟨s, rfl⟩ := h2
    have hns : (n : ℤ) = (s : ℤ) * s := by push_cast at heq; nlinarith
    have hnsq : n = s * s := by exact_mod_cast hns
    have hsq : Nat.sqrt n = s := by rw [hnsq]; exact Nat.sqrt_eq s
    have hD : redForms (4 * n - ((2 * s : ℕ) : ℤ) ^ 2) = ∅ :=
      redForms_eq_empty _ (by linarith)
    have hrT : (scalRep s).det = n ∧ (scalRep s).trace.natAbs = 2 * s := by
      refine ⟨by simp [scalRep, Matrix.det_fin_two, hns], ?_⟩
      simp [scalRep, Matrix.trace_fin_two]; omega
    have hrw : pzWeight (scalRep s) = 1 / 6 := by simp [pzWeight, scalRep]
    rw [fiber_of_R n S c g hS hg hC (2 * s) {scalRep s} (by simpa using hrT) (by
        intro M hdet htr hw
        refine ⟨scalRep s, by simp, ?_⟩
        rcases pzWeight_ne_zero_cases M hw with hsc | hlt | hgt
        · exact scalar_fiber_cls hns M hdet hsc
        · rw [discr_of_fiber hdet htr] at hlt; omega
        · rw [discr_of_fiber hdet htr] at hgt; omega) (by simp), hD,
      hypSet_eq_empty_of_le n _ hn heq.le, hsq, ite_eq_left ⟨rfl, ⟨s, hnsq⟩⟩]
    simp [hrw]
  · have hD : redForms (4 * n - (t : ℤ) ^ 2) = ∅ := redForms_eq_empty _ (by linarith)
    rw [hD, ite_eq_right (fun h => by have := hsc0 h; omega)]
    by_cases hne : (hypSet n t).Nonempty
    · obtain ⟨d0, hd0⟩ := hne
      obtain ⟨f0, f1, f2, f3⟩ := hypSet_facts hd0
      have hset : hypSet n t = {d0} := by
        ext d
        simp only [Finset.mem_singleton]
        exact ⟨fun h => hypSet_subsingleton h hd0, fun h => h ▸ hd0⟩
      obtain ⟨e1, e2, e3⟩ := hypR_spec n d0 (n / d0) f0 f1 f2
      rw [fiber_of_R n S c g hS hg hC t (hypR d0 (n / d0)) (by rw [← f3]; exact e1)
        (fun M a b _ => by rw [← f3] at b; exact e2 M a b) e3, hypR_sum d0 _ f1, hset]
      simp
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [fiber_of_R n S c g hS hg hC t ∅ (by simp) (by
        intro M hdet htr hw
        exfalso
        rcases pzWeight_ne_zero_cases M hw with hsc | hlt | hgt'
        · obtain ⟨h01, h10, h00⟩ := hsc
          have : M.trace ^ 2 - 4 * M.det = 0 := by
            rw [Matrix.trace_fin_two, Matrix.det_fin_two, h01, h10, h00]; ring
          rw [discr_of_fiber hdet htr] at this; omega
        · rw [discr_of_fiber hdet htr] at hlt; omega
        · rw [discr_of_fiber hdet htr] at hgt'
          obtain ⟨r, hr⟩ := hgt'.2
          have hu : 0 < r.natAbs := by
            rcases Nat.eq_zero_or_pos r.natAbs with h | h
            · exfalso
              have : r = 0 := Int.natAbs_eq_zero.1 h
              subst this; simp at hr; have := hgt'.1; omega
            · exact h
          have hu2 : (t : ℤ) ^ 2 - 4 * n = (r.natAbs : ℤ) ^ 2 := by
            rw [Int.natAbs_sq, hr]; ring
          obtain ⟨d, hd⟩ := hyp_params n t r.natAbs hn hu hu2
          rw [hne] at hd
          simp at hd) (by simp), hne]
      simp

end RamanujanPeterssonGeneral
