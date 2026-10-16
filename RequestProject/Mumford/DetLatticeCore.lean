module

public import Mathlib.NumberTheory.NumberField.FractionalIdeal

/-!
# Determinant lattice declaration owner

Source-only extraction from IntegralLinesOmegaSq at Muse
6d31183ff29c18a0b27389517b6f6ff9ad9a2cfd. The declaration below is unchanged.
This narrow module owns only the original DetLattice structure; it does
not construct determinant cohomology or prove an arithmetic RR theorem.
The old aggregate must import this owner and remove its old declaration
before both paths may be imported together. See the separate uncompiled
compatibility candidate. This file has not been compiled.
-/

@[expose] public noncomputable section

open scoped nonZeroDivisors
open NumberField

namespace ArithCoh.Mumford.IntegralLinesOmegaSq

/-- Determinant lattice data: a nonzero fractional ideal with its lattice certificate.
This packages one of `λ(𝒪)`, `λ(ω)`, `λ(ω²)` as an actual lattice in the `K`-line `K`.
`K` is explicit to keep the structure definitions clean. -/
structure DetLattice (K : Type*) [Field K] [NumberField K] where
  /-- The underlying fractional ideal (the lattice in the `K`-line `K`). -/
  ideal : FractionalIdeal (𝓞 K)⁰ K
  /-- It is nonzero (a genuine line, not the zero submodule). -/
  ne_zero : ideal ≠ 0


end ArithCoh.Mumford.IntegralLinesOmegaSq
