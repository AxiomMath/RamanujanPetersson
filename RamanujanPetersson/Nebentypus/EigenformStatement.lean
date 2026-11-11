module

public import RamanujanPetersson.Nebentypus.Statement

/-!
# The Ramanujan–Petersson bound for normalized Hecke eigenforms with nebentypus

## Main definitions

* `HolomorphicHeckeEigenform`: a normalized cusp form of weight `k` for `Γ₁(N)` with nebentypus `χ`
  that is a `T_p`-eigenform for every prime `p ∤ N`.

## Main results

* `ramanujan_petersson_eigenform`: `|a_p(f)| ≤ 2 p^((k-1)/2)` for every prime `p ∤ N`.
-/

@[expose] public section

namespace RamanujanPeterssonNebentypus

open ModularForm UpperHalfPlane CongruenceSubgroup

/--
A normalized holomorphic Hecke eigenform with nebentypus: a cusp form of weight `k` for `Γ₁(N)`
with nebentypus `χ` and `a₁ = 1` that is a `T_p`-eigenform for every prime `p ∤ N`.

No newform, primitivity or minimal-level condition is imposed, so oldforms with these properties
are included. The type is `HolomorphicNewform N k χ`.
-/
abbrev HolomorphicHeckeEigenform
    (N : ℕ) (k : ℤ) (χ : DirichletCharacter ℂ N) :=
  HolomorphicNewform N k χ

/-- **Ramanujan–Petersson** at good primes for normalized holomorphic Hecke eigenforms with
arbitrary nebentypus: for `k ≥ 2` and every prime `p ∤ N`, `|a_p(f)| ≤ 2 p^((k-1)/2)`. -/
theorem ramanujan_petersson_eigenform
    (N : ℕ) [NeZero N]
    (k : ℤ) (hk : 2 ≤ k)
    (χ : DirichletCharacter ℂ N)
    (f : HolomorphicHeckeEigenform N k χ) :
    ∀ p : ℕ, p.Prime → ¬ p ∣ N →
      ‖coeff f.toCuspForm p‖ ≤
        2 * (p : ℝ) ^ (((k : ℝ) - 1) / 2) :=
  RamanujanPeterssonNebentypus.ramanujan_petersson N k hk χ f

end RamanujanPeterssonNebentypus
