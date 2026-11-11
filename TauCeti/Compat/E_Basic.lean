/- Adapted from TauCetiProject/TauCeti
   (https://github.com/TauCetiProject/TauCeti), commit f0db0fdb27211d37c49fc67c79c7c23115698d2f, Apache-2.0 license
   (see TauCeti/LICENSE). Authors: The Tau Ceti contributors. Modifications: adapted to
   Mathlib 56a005855ea1 / Lean v4.35.0. -/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.CharP.Defs

/-! Two lemmas used by the TauCeti files that import this module, in the namespace
`TauCeti.CompatE`. Mathlib has the same statements as `expChar_prime_iff` and
`AddSubgroup.card_ker_mul_card_range`. -/

@[expose] public section

namespace TauCeti.CompatE

theorem expChar_prime_iff (R : Type*) [AddMonoidWithOne R] {p : ℕ} (hp : p.Prime) :
    ExpChar R p ↔ CharP R p := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · cases h with
    | zero => exact absurd hp Nat.not_prime_one
    | prime hp' => assumption
  · haveI := h
    exact ExpChar.prime hp

theorem addSubgroup_card_ker_mul_card_range {G G' : Type*} [AddGroup G] [AddGroup G']
    (f : G →+ G') : Nat.card f.ker * Nat.card f.range = Nat.card G := by
  rw [← AddSubgroup.index_ker, AddSubgroup.card_mul_index]

end TauCeti.CompatE
