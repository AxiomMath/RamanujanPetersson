module

public import RamanujanPetersson.Weil.Algebra.Module.LAdicRankOfInverseSystem
public import RamanujanPetersson.Geometric.RhoTwo.FibreDimTowerAux

/-!
# Inverse systems of `(ℤ/ℓ^{m+1})²`

An inverse system of `ℤ_ℓ`-modules whose `m`-th level is additively `(ℤ/ℓ^{m+1})²` and whose
transition maps are surjective has a limit `L` with `dim_{ℚ_ℓ} (ℚ_ℓ ⊗ L) = 2`.

## Main results

* `finrank_rationalLimit_eq_two`: `dim ℚ_ℓ ⊗ lim A = 2`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v

namespace RamanujanPetersson

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- If the levels of an inverse system of `ℤ_ℓ`-modules are additively `(ℤ/ℓ^{m+1})²` and the
transition maps are surjective, then `dim ℚ_ℓ ⊗ lim A = 2`. -/
theorem finrank_rationalLimit_eq_two (A : ℕᵒᵖ ⥤ ModuleCat.{v} ℤ_[ℓ]) [HasLimit A]
    (e : ∀ m : ℕ, A.obj (op m) ≃+ (Fin 2 → ZMod (ℓ ^ (m + 1))))
    (hT : ∀ m : ℕ, Function.Surjective (A.map (homOfLE (m.le_add_right 1)).op)) :
    Module.finrank ℚ_[ℓ] (PadicInt.rationalLimit A) = 2 := by
  let T : ∀ m : ℕ, A.obj (op (m + 1)) →+ A.obj (op m) := fun m =>
    (A.map (homOfLE (m.le_add_right 1)).op).hom.toAddMonoidHom
  let gen : ∀ {M : Type _} [AddCommGroup M], (Fin 2 → M) → ((Fin 2 → ℤ) →+ M) := fun {M} _ a =>
    (Fintype.linearCombination ℤ a).toAddMonoidHom
  have gen_apply : ∀ {M : Type _} [AddCommGroup M] (a : Fin 2 → M) (v : Fin 2 → ℤ),
      gen a v = ∑ k, v k • a k := fun a v => by
    simp [gen, Fintype.linearCombination_apply]
  have gen_comp : ∀ (m : ℕ) (a : Fin 2 → A.obj (op (m + 1))) (v : Fin 2 → ℤ),
      T m (gen a v) = gen (fun k => T m (a k)) v := fun m a v => by
    simp [gen_apply, map_sum, map_zsmul]
  let S : ℕ → Type _ := fun m => {a : Fin 2 → A.obj (op m) // Function.Surjective (gen a)}
  have step : ∀ (m : ℕ) (s : S m), ∃ s' : S (m + 1), ∀ k, T m (s'.1 k) = s.1 k := by
    intro m s
    choose a' ha' using fun k => hT m (s.1 k)
    refine ⟨⟨a', ?_⟩, ha'⟩
    have : NeZero (ℓ ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    refine lift_surj_aux ℓ m (e (m + 1)) (e m) (T m) (hT m) (gen a') ?_
    have : (T m).comp (gen a') = gen s.1 := by
      refine AddMonoidHom.ext fun v => ?_
      rw [AddMonoidHom.comp_apply, gen_comp]
      have h2 : (fun k => T m (a' k)) = s.1 := funext ha'
      rw [h2]
    rw [this]
    exact s.2
  choose f hf using step
  have s0 : S 0 := by
    have : NeZero (ℓ ^ (0 + 1)) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
    refine ⟨fun k => (e 0).symm (Pi.single k 1), ?_⟩
    have h : ∀ v, e 0 (gen (fun k => (e 0).symm (Pi.single k 1)) v) = redAux _ v := fun v => by
      funext i
      simp [gen_apply, map_sum, map_zsmul, redAux_apply, Finset.sum_apply, Pi.single_apply, Fin.sum_univ_two]
      fin_cases i <;> simp
    intro g
    obtain ⟨v, hv⟩ := redAux_surj (ℓ ^ (0 + 1)) (e 0 g)
    exact ⟨v, (e 0).injective (by rw [h, hv])⟩
  let seq : ∀ m, S m := fun m => Nat.rec s0 (fun m s => f m s) m
  have hseq : ∀ m, seq (m + 1) = f m (seq m) := fun m => rfl
  have key := PadicInt.finrank_rationalLimit_eq_finrank_of_bockstein (H := Fin 2 → ℤ)
    (H' := PUnit) A (fun m => gen (seq m).1) (fun m => 0) ?_ ?_ ?_ ?_ ?_
  · simpa using key
  · intro m h
    exact ker_aux ℓ m (e m) _ (seq m).2 h
  · intro m x
    simpa using (seq m).2 x
  · intro m x
    exact Subsingleton.elim _ _
  · intro m h
    show T m _ = _
    rw [gen_comp]
    have h2 : (fun k => T m ((seq (m + 1)).1 k)) = (seq m).1 :=
      funext fun k => by rw [hseq]; exact hf m (seq m) k
    rw [h2]
  · intro m x
    exact Subsingleton.elim _ _

end RamanujanPetersson
