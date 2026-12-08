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
    "6c9a0a07bbbce9b0205b16c83a17b8458f4bcdf9"

require Stacks from git
  "https://github.com/AxiomMath/Stacks.git" @
    "73a233be04f79449284b49d7d5d4d8542e21c0c8"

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
