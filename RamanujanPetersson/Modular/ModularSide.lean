module

public import RamanujanPetersson.Modular.Combination
public import RamanujanPetersson.Modular.Deuring
public import RamanujanPetersson.Modular.ShortWeierstrass
public import RamanujanPetersson.Modular.TraceCount

/-!
# The modular side: the Eichler–Selberg trace formula counted on elliptic curves

For `q = pⁿ` (`p ≥ 5`), with `α + β = τ(p)`, `α β = p¹¹` (Ihara; Birch; Kaplan–Petrow, *Elliptic
curves over a finite field and the trace formula*, Proc. LMS 2017):

  `∑_{E/F_q} h₁₀(a_E, q) / #Aut(E) = -(αⁿ + βⁿ) - 1`,

stated with `∑_{E} 1/#Aut(E) ⋯ = ellSum ⋯ / ((q-1)q³)`.

## Main results

* `ellSum_symTrace_ten`: `ellSum F_q (h₁₀(a_W, q)) = -(q - 1) q³ (αⁿ + βⁿ + 1)`.
-/

@[expose] public section

namespace RamanujanPetersson

/-- **The modular side.** For a prime `p ≥ 5`, `n ≥ 1`, `q = pⁿ` and `α + β = τ(p)`, `α β = p¹¹`,
the sum of `symTrace 10 a_W q` over all elliptic Weierstrass curves `W` over `F_q` is
`-(q - 1) q³ (αⁿ + βⁿ + 1)`. -/
theorem ellSum_symTrace_ten (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n)
    (α β : ℂ) (hs : α + β = tau p) (hprod : α * β = (p : ℂ) ^ 11) :
    (ellSum (GaloisField p n) (fun W => symTrace 10 (traceFrob W) (p ^ n)) : ℂ) =
      -(variableChangeCard (p ^ n) : ℂ) * (α ^ n + β ^ n + 1) := by
  have hn0 : n ≠ 0 := by omega
  have hcard : Fintype.card (GaloisField p n) = p ^ n := by
    rw [Fintype.card_eq_nat_card]; exact GaloisField.card p n hn0
  have hchar : ringChar (GaloisField p n) = p := ringChar.eq (GaloisField p n) p
  have h2 : (2 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 2).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have h3 : (3 : GaloisField p n) ≠ 0 := by
    intro h
    have := (CharP.cast_eq_zero_iff (GaloisField p n) p 3).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd (by norm_num) this; omega
  have key := sum_symTrace_hurwitzP p hp.out hp5 n hn α β hs hprod
  have e : (ellSum (GaloisField p n) (fun W => (symTrace 10 (traceFrob W) (p ^ n) : ℂ))) =
      ((ellSum (GaloisField p n) (fun W => symTrace 10 (traceFrob W) (p ^ n)) : ℤ) : ℂ) := by
    simp [ellSum, Int.cast_sum]
  have e2 := shortSum_eq_sum_traceCount (F := GaloisField p n) (fun a => symTrace 10 a (p ^ n))
  rw [e, ellSum_eq_shortSum h2 h3 (fun a => symTrace 10 a (p ^ n))]
  rw [e2, hcard]
  have hq : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.out.pos
  have hC : ∀ t : ℤ, (traceCount (GaloisField p n) t : ℂ) =
      (((p : ℂ) ^ n - 1) / 2) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) := by
    intro t
    have := traceCount_eq_hurwitzP p hp5 n hn t
    have h' := congrArg (fun x : ℚ => (x : ℂ)) this
    push_cast at h' ⊢
    exact h'
  push_cast
  simp_rw [hC]
  have : ∀ t ∈ Finset.Icc (-(2 * (p : ℤ) ^ n)) (2 * (p : ℤ) ^ n),
      ((p : ℂ) ^ n - 1) / 2 * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ) *
        (symTrace 10 t (p ^ n) : ℂ) = ((p : ℂ) ^ n - 1) / 2 *
        ((symTrace 10 t (p ^ n) : ℂ) * (hurwitzP p (4 * (p : ℤ) ^ n - t ^ 2) : ℂ)) :=
    fun t _ => by ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  have key' := key
  push_cast at key'
  rw [key']
  simp only [variableChangeCard]
  push_cast [Nat.cast_sub hq]
  ring

end RamanujanPetersson
