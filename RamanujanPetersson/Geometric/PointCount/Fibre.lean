module

public import RamanujanPetersson.Geometric.PointCount.Basic

/-!
# `U(F_{p^N})` as field-valued points; fibres over closed points

The points `t ∈ U(F_{p^N})` are the `F_{p^N}`-valued points of `U` over `F_p`, and the fibre of
`t ↦ jLineClosed t` over a closed point `y` is in bijection with the `F_p`-embeddings
`κ(y) → F_{p^N}`; it has `deg y` elements if `deg y ∣ N` and is empty otherwise.

## Main definitions

* `jPointToFVP t`: `t ∈ U(F_{p^N})` as a field-valued point of `U`.
* `jPointFibreEquiv N y`: the fibre over `y`, as the embeddings `κ(y) → F_{p^N}`.

## Main results

* `jPointToFVP_bijective`: `jPointToFVP` is a bijection.
* `natCard_jPoint_fibre`: the fibre over `y` has `deg y` elements if `deg y ∣ N`, else none.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Stacks.EtaleCohomology

namespace RamanujanPetersson

variable {p : ℕ} [Fact p.Prime]

/-- `t ∈ U(F_{p^N})` as a field-valued point of `U` over `F_p`. -/
def jPointToFVP {N : ℕ} (t : JPoint (p := p) N) :
    fieldValuedPoints (jLineHom p) (GaloisField p N) :=
  ⟨Spec.map (CommRingCat.ofHom (jLineEval t)), by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext_zmod _ _)⟩

/-- `jPointToFVP` is a bijection from `U(F_{p^N})` onto the `F_{p^N}`-valued points of `U` over
`F_p`. -/
theorem jPointToFVP_bijective {N : ℕ} : Function.Bijective (jPointToFVP (p := p) (N := N)) := by
  constructor
  · intro t t' h
    have h := congrArg Subtype.val h
    simp only [jPointToFVP] at h
    exact jLineEval_injective (congrArg (fun a => a.hom) (Spec.map_injective h))
  · rintro ⟨g, hg⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective g
    obtain ⟨t, ht⟩ := jLineEval_surjective φ.hom
    refine ⟨t, ?_⟩
    apply Subtype.ext
    simp only [jPointToFVP]
    congr 1
    exact CommRingCat.hom_ext ht

/-- The point of `U` underlying the field-valued point `jPointToFVP t` is `jLinePt t`. -/
theorem jPointToFVP_fst {N : ℕ} (t : JPoint (p := p) N) :
    (fieldValuedPointsEquiv (jLineHom p) (GaloisField p N) (jPointToFVP t)).1 = jLinePt t := by
  change (Scheme.SpecToEquivOfField _ _ (Spec.map (CommRingCat.ofHom (jLineEval t)))).1 = _
  rw [Scheme.SpecToEquivOfField_apply_fst]
  apply PrimeSpectrum.ext
  change Ideal.comap (jLineEval t) (IsLocalRing.maximalIdeal (GaloisField p N)) = RingHom.ker _
  rw [IsLocalRing.maximalIdeal_eq_bot]
  rfl

/-- The fibre of `t ↦ jLineClosed t` over `y` is the set of `F_p`-embeddings `κ(y) → F_{p^N}`. -/
def jPointFibreEquiv (N : ℕ) (y : closedPoints (jLine p)) :
    {t : JPoint (p := p) N // jLineClosed t = y} ≃
      residueEmbeddings (jLineHom p) (GaloisField p N) y.1 :=
  let e : JPoint (p := p) N ≃ Σ x : jLine p, residueEmbeddings (jLineHom p) (GaloisField p N) x :=
    (Equiv.ofBijective _ jPointToFVP_bijective).trans
      (fieldValuedPointsEquiv (jLineHom p) (GaloisField p N))
  have he : ∀ t, (e t).1 = jLinePt t := fun t => jPointToFVP_fst t
  let fib : ∀ (z : jLine p) (c : Σ x : jLine p, residueEmbeddings (jLineHom p) (GaloisField p N) x)
      (_ : c.1 = z), residueEmbeddings (jLineHom p) (GaloisField p N) z :=
    fun z c hc => hc ▸ c.2
  have L1 : ∀ z c hc, (⟨z, fib z c hc⟩ :
      Σ x : jLine p, residueEmbeddings (jLineHom p) (GaloisField p N) x) = c := by
    rintro z ⟨x, r⟩ rfl
    rfl
  have L2 : ∀ z c hc r, c = ⟨z, r⟩ → fib z c hc = r := by
    rintro z ⟨x, r'⟩ hc r h
    cases h
    rfl
  { toFun := fun t => fib y.1 (e t.1) ((he t.1).trans (congrArg Subtype.val t.2))
    invFun := fun r => ⟨e.symm ⟨y.1, r⟩, by
      apply Subtype.ext
      show jLinePt _ = y.1
      rw [← he, e.apply_symm_apply]⟩
    left_inv := fun t => by
      apply Subtype.ext
      show e.symm ⟨y.1, _⟩ = t.1
      rw [Equiv.symm_apply_eq, L1]
    right_inv := fun r => by
      exact L2 _ _ _ _ (e.apply_symm_apply _) }

/-- For `N ≥ 1`, the number of `t ∈ U(F_{p^N})` with `jLineClosed t = y` is `deg y` if `deg y ∣ N`,
and `0` otherwise. -/
theorem natCard_jPoint_fibre {N : ℕ} (hN : 1 ≤ N) (y : closedPoints (jLine p)) :
    Nat.card {t : JPoint (p := p) N // jLineClosed t = y} =
      if residueDegree (jLineHom p) y.1 ∣ N then residueDegree (jLineHom p) y.1 else 0 := by
  rw [Nat.card_congr (jPointFibreEquiv N y), natCard_residueEmbeddings,
    GaloisField.finrank p (by omega)]

end RamanujanPetersson
