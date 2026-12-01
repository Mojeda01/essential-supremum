# EssSup

This repository contains a formalization in Lean 4 and Mathlib of the essential supremum and
essential infimum of an arbitrary, possibly uncountable, family of random variables with values
in `ℝ≥0∞`. All declarations are contained in the file `EssSup.lean` under the namespace
`InfimalCocycle`.

Let `P` be a measure on a measurable space `(Ω, m0)`, let `m` be a sub-σ-algebra, and let
`F : α → Ω → ℝ≥0∞` be a family of functions. The predicate `IsEssSup P m F g` states that `g` is
`m`-measurable, that `F i ≤ g` holds `P`-almost surely for every index `i`, and that `g ≤ h`
holds `P`-almost surely for any function `h` with the same property. The predicate
`IsEssInf P m F g` is defined dually. Both objects are unique up to almost sure equality
(`IsEssSup.ae_eq`, `IsEssInf.ae_eq`). The essential supremum is moreover stable under measurable
modification of `g` (`IsEssSup.congr`) and under almost sure modification of each member of the
family (`IsEssSup.congr_family`).

The principal result, `exists_countable_isEssSup`, asserts that if `P` is finite, `m ≤ m0`, and
each `F i` is `m`-measurable, then there exists a countable index set `J` such that the pointwise
supremum `ω ↦ ⨆ j ∈ J, F j ω` is an essential supremum of `F`. The corollary `exists_isEssSup`
records existence alone. The proof proceeds by minimizing the functional
`J ↦ ∫⁻ (1 + ⨆ j ∈ J, F j)⁻¹ dP` over countable index sets. The union `J₀` of a minimizing
sequence is itself countable and attains the infimum, and minimality implies that adjoining any
further index leaves the supremum unchanged almost surely, whence `F i ≤ ⨆ j ∈ J₀, F j` almost
surely for every `i`.

The file depends only on Mathlib and may be checked within any Lake project that has Mathlib as
a dependency by running `lake env lean EssSup.lean`.
