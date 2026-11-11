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
public import Mathlib.RingTheory.Ideal.Operations

/-! `Ideal.span {a} ∣ Ideal.span {b} ↔ a ∣ b`, used by the TauCeti files that import this module.
Mathlib has the same statement as `Ideal.span_singleton_dvd_span_singleton_iff_dvd`. -/

@[expose] public section

namespace TauCeti.CompatD

theorem span_singleton_dvd_span_singleton_iff_dvd {R : Type*} [CommRing R] {a b : R} :
    Ideal.span {a} ∣ Ideal.span ({b} : Set R) ↔ a ∣ b :=
  ⟨fun h => Ideal.span_singleton_le_span_singleton.mp (Ideal.le_of_dvd h),
   fun ⟨c, hc⟩ => ⟨Ideal.span {c}, by rw [hc, Ideal.span_singleton_mul_span_singleton]⟩⟩

end TauCeti.CompatD
