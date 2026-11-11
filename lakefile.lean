import Lake

open Lake DSL

package RamanujanPetersson where
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`maxSynthPendingDepth, 3⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
    "56a005855ea17e0b0958f73ec801ae140b0a1679"

require Stacks from git
  "https://github.com/AxiomMath/Stacks.git" @
    "c496df0d9beea9deaeabcea8492605f9a0a2313b"

/- As in the Stacks dependency, source files carry no copyright header. -/
@[default_target]
lean_lib RamanujanPetersson where
  leanOptions := #[⟨`weak.linter.style.header, false⟩]

/- Vendored from TauCetiProject/TauCeti under the Apache License 2.0; see `TauCeti/LICENSE`. -/
@[default_target]
lean_lib TauCeti where
  globs := #[.submodules `TauCeti]
  leanOptions := #[
    ⟨`autoImplicit, true⟩,
    ⟨`relaxedAutoImplicit, true⟩
  ]

/- The comparator pair. Not default targets: `Challenge` states the results with `sorry`. -/
lean_lib Challenge

lean_lib Solution
