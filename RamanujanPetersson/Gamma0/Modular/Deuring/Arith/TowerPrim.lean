module

public import RamanujanPetersson.Gamma0.Modular.Deuring.Defs
public import RamanujanPetersson.Modular.Deuring.HurwitzPrimeSq
public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.TowerPrimAux
public import RamanujanPetersson.Gamma0.Modular.Deuring.Arith.TowerPrimTwo

/-!
# `H'(p² Z) = (p - (-Z/p)) H'(Z)` for every prime `p`

For the primitive Hurwitz class number `H' = hurwitzPrim`, a prime `p` and `Z > 0` with
`Z ≡ 0, 3 mod 4`, `H'(p² Z) = (p - (-Z/p)) H'(Z)`, where `(-Z/p) = kronSym (-Z) p` is the Kronecker
symbol, also at `p = 2`; equivalently `h(O_{pf}) = h(O_f) (p - χ(p)) / [O_f^× : O_{pf}^×]`, with
`H' = 2h/w`. It follows by Möbius inversion over square divisors (`H(X) = ∑_{f² ∣ X} H'(X/f²)`)
from the Hecke relation `HeckeRel p`: `H(p² N) = (p + 1 - (-N/p)) H(N) - p H(N/p²)`.

## Main results

* `heckeRel_of_ne_two`: the Hecke relation for odd primes `p`.
* `hurwitzPrim_prime_sq_mul`: `H'(p² Z) = (p - (-Z/p)) H'(Z)`.
-/

@[expose] public section

namespace RamanujanPeterssonGeneral

open RamanujanPetersson Finset

/-- For an odd prime `p`, the Hecke relation `HeckeRel p` holds:
`H(p² N) = (p + 1 - (-N/p)) H(N) - p H(N / p²)` for `N > 0`, `N ≡ 0, 3 mod 4`, the last term only
when `p² ∣ N`. -/
theorem heckeRel_of_ne_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : HeckeRel p := by
  intro N hN _
  have := hurwitz_prime_sq_mul p hp hp2 N hN
  simpa [kronSym, hp2] using this

/-- For a prime `p` and `Z > 0` with `Z ≡ 0` or `3 mod 4`,
`hurwitzPrim (p² Z) = (p - kronSym (-Z) p) * hurwitzPrim Z`. -/
theorem hurwitzPrim_prime_sq_mul (p : ℕ) (hp : p.Prime) (Z : ℤ) (hZ : 0 < Z)
    (hmod : Z % 4 = 0 ∨ Z % 4 = 3) :
    hurwitzPrim ((p : ℤ) ^ 2 * Z) = ((p : ℚ) - kronSym (-Z) p) * hurwitzPrim Z := by
  have hH : HeckeRel p := by
    by_cases h2 : p = 2
    · subst h2; exact heckeRel_two
    · exact heckeRel_of_ne_two p hp h2
  exact prim_sq_mul_of_hecke p hp hH Z.toNat Z hZ (by omega) (Or.inr hmod)

end RamanujanPeterssonGeneral
