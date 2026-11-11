module

public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.RLevel
public import RamanujanPetersson.Gamma0.Geometric.Cover.Alg.Cut

/-!
# A finite étale algebra whose points are the level-`N` points of the Tate family

Let `F` be the Tate family `five` or `seven` over `R = baseRing F.disc = F_p[T][1/Δ]`, let `N` be a
level with `N₀ ∣ N` and `p ∤ N`, and write `M = N / N₀` and `Q = (0, 0)`. Over a field under `R`,
the roots of the division polynomial `φ = Φ_M` (`WeierstrassCurve.Φ`, monic of degree `M²`) are the
`x`-coordinates of the points `P` with `M P = ±Q`, and `φ` is separable, so `R[X]/φ` is finite
étale over `R`. For a prime `ℓ ∣ M` with `ℓ ≠ N₀`, the points with `M P = Q` that are killed by
`N / ℓ` are those with `(M / ℓ) P = ℓ' Q`, where `ℓ ℓ' ≡ 1 mod N₀`; their `x`-coordinates are the
roots of `g_ℓ = Φ_{M/ℓ} - x(ℓ' Q) ΨSq_{M/ℓ}`, which divides `φ` in `R[X]`. The algebra `A` of the
roots of `φ` at which no `g_ℓ` vanishes is finite étale over `R`, and its `F_{p^n}`-points over `t`
correspond to the points of exact order `N` of the fibre `E_t` with `(N / N₀) P = Q`.

## Main results

* `exists_levelAlgebra`: there is a nontrivial finite étale `R`-algebra `A` whose ring
  homomorphisms to `F_{p^n}` over the evaluation at `t ∈ U(F_{p^n})` number `F.levelCount N t`.
-/

@[expose] public noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine

namespace RamanujanPeterssonGeneral

open TateFamily

variable {p : ℕ} [Fact p.Prime]

/-- For `F = five` or `F = seven` and a level `N` with `F.N₀ ∣ N` and `p ∤ N`, there is a
nontrivial finite étale `baseRing F.disc`-algebra `A` such that, for every `n ≥ 1` and every
`t : BPoint F.disc n`, the ring homomorphisms `A →+* GaloisField p n` whose restriction to
`baseRing F.disc` is `baseEval t` number `F.levelCount N t`. -/
theorem exists_levelAlgebra (F : TateFamily p) (hF : F = five ∨ F = seven) [Fact (F.disc ≠ 0)]
    (N : ℕ) (hN : F.N₀ ∣ N) (hpN : ¬ p ∣ N) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (baseRing F.disc) A),
      Module.Finite (baseRing F.disc) A ∧ Algebra.Etale (baseRing F.disc) A ∧ Nontrivial A ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ t : BPoint F.disc n,
        Nat.card {φ : A →+* GaloisField p n // φ.comp (algebraMap (baseRing F.disc) A) = baseEval t} =
          F.levelCount N t := by
  classical
  have hN₀ : F.N₀.Prime := by rcases hF with rfl | rfl <;> norm_num [five, seven]
  have hN0 : N ≠ 0 := by rintro rfl; exact hpN (dvd_zero p)
  have hM0 : N / F.N₀ ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hN) hN₀.pos).ne'
  have hcex : ∀ ℓ : ℕ, ∃ c : baseRing F.disc, ℓ ∈ badPrimes F.N₀ N →
      ∀ (L : Type) [Field L] [DecidableEq L] (ν : baseRing F.disc →+* L),
        ν c = Point.xCoord (invMod ℓ F.N₀ • F.originAt ν) := fun ℓ => by
    by_cases hℓ : ℓ ∈ badPrimes F.N₀ N
    · have hp' : ℓ.Prime ∧ ℓ ≠ F.N₀ := by
        simp only [badPrimes, Finset.mem_erase, Nat.mem_primeFactors] at hℓ
        exact ⟨hℓ.2.1, hℓ.1⟩
      obtain ⟨c, hc⟩ := F.exists_xcoord_elem hF (invMod ℓ F.N₀) (not_dvd_invMod hN₀ hp'.1 hp'.2)
      exact ⟨c, fun _ L _ _ ν => hc L ν⟩
    · exact ⟨0, fun h => absurd h hℓ⟩
  choose c hc using hcex
  let S := badPrimes F.N₀ N
  let φ := F.levPhi (N / F.N₀)
  let g : S → (baseRing F.disc)[X] := fun ℓ => F.levG (N / F.N₀ / ℓ) (c ℓ)
  have hdvd : ∀ ℓ : S, g ℓ ∣ φ := fun ℓ =>
    levG_dvd_levPhi F hF N hN hpN ℓ ℓ.2 (c ℓ) (fun L _ _ ν => hc ℓ ℓ.2 L ν)
  choose h hh using hdvd
  have hsep : ∀ (L : Type) [Field L] (ν : baseRing F.disc →+* L) (x : L),
      eval₂ ν x φ = 0 → eval₂ ν x (derivative φ) = 0 → False := by
    intro L _ ν x h1 h2
    obtain ⟨a, b, hab⟩ := separable_map_levPhi F hF N hN hpN ν
    have := congrArg (eval x) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, derivative_map, eval_map, eval_map, h1, h2] at this
    simp at this
  obtain ⟨A, _, _, hfin, het, hequiv⟩ := exists_cutAlgebra φ (levPhi_monic F _ hM0) hsep
    (Finset.univ : Finset S) g h hh
  refine ⟨A, inferInstance, inferInstance, hfin, het, ?_, ?_⟩
  · obtain ⟨L, _, ν, x, hx⟩ := exists_goodRoot_alg F hF N hN hpN c (fun ℓ hℓ L _ _ ν => hc ℓ hℓ L ν)
    letI := ν.toAlgebra
    obtain ⟨e⟩ := hequiv L
    have := (aeval_iff_goodRoot F N ν c x).mpr hx
    let f := e.symm ⟨x, this.1, fun i _ => this.2 i i.2⟩
    exact f.toRingHom.domain_nontrivial
  · intro n _ t
    letI : Algebra (baseRing F.disc) (GaloisField p n) := (baseEval t).toAlgebra
    obtain ⟨e⟩ := hequiv (GaloisField p n)
    rw [levelCount_eq_goodRoots F hF N hN hpN t c (fun ℓ hℓ L _ _ ν => hc ℓ hℓ L ν)]
    have hcomm : ∀ φ : {φ : A →+* GaloisField p n //
        φ.comp (algebraMap (baseRing F.disc) A) = baseEval t}, ∀ r : baseRing F.disc,
        φ.1 (algebraMap (baseRing F.disc) A r) = algebraMap (baseRing F.disc) (GaloisField p n) r :=
      fun φ r => congrArg (fun f => f r) φ.2
    let e1 : {φ : A →+* GaloisField p n // φ.comp (algebraMap (baseRing F.disc) A) = baseEval t} ≃
        (A →ₐ[baseRing F.disc] GaloisField p n) :=
      { toFun := fun φ => { φ.1 with commutes' := hcomm φ }
        invFun := fun f => ⟨f.toRingHom, RingHom.ext f.commutes⟩
        left_inv := fun φ => rfl
        right_inv := fun f => rfl }
    rw [Nat.card_congr (e1.trans e)]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
    rw [← aeval_iff_goodRoot F N (baseEval t) c x]
    simp only [Finset.mem_univ, forall_true_left, Subtype.forall]
    rfl

end RamanujanPeterssonGeneral
