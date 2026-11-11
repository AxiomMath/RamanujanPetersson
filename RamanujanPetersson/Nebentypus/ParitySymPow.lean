module

public import RamanujanPetersson.Gamma0.Geometric.SymPow
public import RamanujanPetersson.Geometric.CoreLemmas.Frob

/-!
# The unnormalised symmetric powers `Sym^w`, in every degree

This file constructs the continuous representation `Sym^w : GL₂(K) →* GL_{w+1}(K)` for every `w`,
without a twist by a power of the determinant, so that `w` need not be even. If a matrix `G` has
eigenvalues `α`, `β`, then `Sym^w G` has eigenvalues `αⁱ β^(w-i)`, `0 ≤ i ≤ w`. Hence, if the
characteristic polynomial of `G` is `X² - a X + q`, the trace of `Sym^w G` is `symTrace w a q`,
and, if moreover `a² ≤ 4q`, every eigenvalue of `Sym^w G` has absolute value `q^(w/2)`.

## Main results

* `exists_symPowRepRaw`: the representation `Sym^w` and its eigenvalues.
* `trace_symPowRaw_eq_symTrace`: the trace of `Sym^w G` is `symTrace w a q`.
* `norm_root_symPowRaw`: under `a² ≤ 4q`, the eigenvalues of `Sym^w G` have absolute value
  `q^(w/2)`.
-/

@[expose] public section

open Polynomial Matrix

namespace RamanujanPeterssonNebentypus

open RamanujanPetersson

/-- There is a continuous homomorphism `σ : GL₂(K) →* GL_{w+1}(K)`, trivial when `w = 0`, such that
for every `φ : K →+* ℂ`, if the characteristic polynomial of `g` mapped by `φ` is `(X - α)(X - β)`,
then that of `σ g` is `∏_{0 ≤ i ≤ w} (X - αⁱ β^(w-i))`. -/
theorem exists_symPowRepRaw
    (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (w : ℕ) :
    ∃ σ : GL (Fin 2) K →* GL (Fin (w + 1)) K,
      Continuous σ ∧
      (w = 0 → ∀ g, σ g = 1) ∧
      ∀ (g : GL (Fin 2) K) (φ : K →+* ℂ) (α β : ℂ),
        (g : Matrix (Fin 2) (Fin 2) K).charpoly.map φ =
            (X - C α) * (X - C β) →
        ((σ g : GL (Fin (w + 1)) K) :
            Matrix (Fin (w + 1)) (Fin (w + 1)) K).charpoly.map φ =
          ∏ i ∈ Finset.range (w + 1),
            (X - C (α ^ i * β ^ (w - i))) := by
  classical
  let σ0 : GL (Fin 2) K →* Matrix (Fin (w + 1)) (Fin (w + 1)) K :=
    { toFun := fun g =>
        RamanujanPetersson.SymPow.symPowMatrix w
          (g : Matrix (Fin 2) (Fin 2) K)
      map_one' := by
        simp [RamanujanPetersson.SymPow.symPowMatrix_one]
      map_mul' := by
        intro g h
        simp only [Units.val_mul,
          RamanujanPetersson.SymPow.symPowMatrix_mul] }
  have hσ0 : ∀ g, σ0 g =
      RamanujanPetersson.SymPow.symPowMatrix w
        (g : Matrix (Fin 2) (Fin 2) K) :=
    fun _ => rfl
  refine ⟨σ0.toHomUnits, ?_, ?_, ?_⟩
  · have hσ0c : Continuous σ0 :=
      (RamanujanPetersson.SymPow.continuous_symPowMatrix w).comp
        Units.continuous_val
    rw [Units.continuous_iff]
    refine ⟨hσ0c, ?_⟩
    have h := hσ0c.comp (continuous_inv (G := GL (Fin 2) K))
    convert h using 1
    · funext g
      simp [Function.comp_apply, ← map_inv]
  · rintro rfl g
    ext i j
    have h0 :
        RamanujanPetersson.SymPow.symPowMatrix 0
          (g : Matrix (Fin 2) (Fin 2) K) = 1 := by
      ext a b
      fin_cases a
      fin_cases b
      simp [RamanujanPetersson.SymPow.symPowMatrix,
        RamanujanPetersson.SymPow.monoP,
        RamanujanPetersson.SymPow.expo]
    simp [hσ0, h0]
  · intro g φ α β hcp
    have hcp' :
        ((g : Matrix (Fin 2) (Fin 2) K).map φ).charpoly =
          (X - C α) * (X - C β) := by
      rw [Matrix.charpoly_map]
      exact hcp
    rw [MonoidHom.coe_toHomUnits, hσ0, ← Matrix.charpoly_map]
    have hmap :
        (RamanujanPetersson.SymPow.symPowMatrix w
            (g : Matrix (Fin 2) (Fin 2) K)).map φ =
          RamanujanPetersson.SymPow.symPowMatrix w
            ((g : Matrix (Fin 2) (Fin 2) K).map φ) := by
      rw [RamanujanPetersson.SymPow.symPowMatrix_map]
    rw [hmap]
    simpa using
      (RamanujanPetersson.SymPow.charpoly_smul_symPow w
        ((g : Matrix (Fin 2) (Fin 2) K).map φ) α β 1 hcp')

/-- If `G` has characteristic polynomial `X² - a X + q`, and the characteristic polynomial of `S`
mapped by `φ` is `∏_{0 ≤ i ≤ w} (X - αⁱ β^(w-i))` whenever that of `G` is `(X - α)(X - β)`, then
`φ (tr S) = symTrace w a q`. -/
theorem trace_symPowRaw_eq_symTrace
    {K : Type*} [Field K]
    (φ : K →+* ℂ) (w : ℕ)
    (G : Matrix (Fin 2) (Fin 2) K)
    (S : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (a : ℤ) (q : ℕ)
    (hG : G.charpoly =
      X ^ 2 - C (a : K) * X + C (q : K))
    (hS : ∀ α β : ℂ,
      G.charpoly.map φ = (X - C α) * (X - C β) →
      S.charpoly.map φ =
        ∏ i ∈ Finset.range (w + 1),
          (X - C (α ^ i * β ^ (w - i)))) :
    φ S.trace = (symTrace w a q : ℂ) := by
  obtain ⟨α, β, hαβ, hαβmul, hfac⟩ :=
    exists_roots_of_charpoly φ G a q (by simpa using hG)
  have htr := map_trace_eq_sum_of_charpoly φ S _ (hS α β hfac)
  rw [htr, symTrace_eq_sum w a q α β
    (by simpa using hαβ) (by simpa using hαβmul)]

/-- Under the hypotheses of `trace_symPowRaw_eq_symTrace` and the Hasse bound `a² ≤ 4q`, with
`q > 0`, every root `z` of the characteristic polynomial of `S` mapped by `φ` has
`‖z‖ = q ^ (w / 2)`. -/
theorem norm_root_symPowRaw
    {K : Type*} [Field K]
    (φ : K →+* ℂ) (w : ℕ)
    (G : Matrix (Fin 2) (Fin 2) K)
    (S : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (a : ℤ) (q : ℕ) (hq : 0 < q)
    (hHasse : a ^ 2 ≤ 4 * (q : ℤ))
    (hG : G.charpoly =
      X ^ 2 - C (a : K) * X + C (q : K))
    (hS : ∀ α β : ℂ,
      G.charpoly.map φ = (X - C α) * (X - C β) →
      S.charpoly.map φ =
        ∏ i ∈ Finset.range (w + 1),
          (X - C (α ^ i * β ^ (w - i))))
    (z : ℂ) (hz : (S.charpoly.map φ).IsRoot z) :
    ‖z‖ = (q : ℝ) ^ ((w : ℝ) / 2) := by
  obtain ⟨α, β, hαβ, hαβmul, hfac⟩ :=
    exists_roots_of_charpoly φ G a q (by simpa using hG)
  rw [hS α β hfac, Polynomial.IsRoot, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff] at hz
  obtain ⟨i, hi, hz⟩ := hz
  have hz' : z = α ^ i * β ^ (w - i) := by
    simpa [sub_eq_zero] using hz
  have hR : (a : ℝ) ^ 2 ≤ 4 * (q : ℝ) := by
    exact_mod_cast hHasse
  have hαsq : ‖α‖ ^ 2 = q :=
    norm_sq_eq_of_hasse α β a q
      (by simpa using hαβ) (by simpa using hαβmul) hR
  have hβsq : ‖β‖ ^ 2 = q :=
    norm_sq_eq_of_hasse β α a q
      (by rw [add_comm]; simpa using hαβ)
      (by rw [mul_comm]; simpa using hαβmul) hR
  have heq : ‖α‖ = ‖β‖ := by
    have h := hαsq.trans hβsq.symm
    nlinarith [norm_nonneg α, norm_nonneg β]
  have hi' : i ≤ w := by
    simpa [Nat.lt_succ_iff] using hi
  have hsqrt : ‖α‖ = Real.sqrt q := by
    calc
      ‖α‖ = Real.sqrt (‖α‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg α)).symm
      _ = Real.sqrt q := by rw [hαsq]
  rw [hz', norm_mul, norm_pow, norm_pow, ← heq, ← pow_add,
    Nat.add_sub_cancel' hi', hsqrt, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ q)]
  congr 1
  push_cast
  ring

end RamanujanPeterssonNebentypus
