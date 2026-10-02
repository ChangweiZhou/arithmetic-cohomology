module

public import Mathlib

/-!
# Round 4E: Mathlib audit for Serre finiteness on projective arithmetic curves

Every declaration listed under `#check` is type-checked against the pinned Mathlib.

| Topic (Round-4E audit list) | Mathlib | Status |
|---|---|---|
| `Proj` of a graded algebra | `AlgebraicGeometry.Proj`, `Proj.basicOpenIsoSpec`, `Proj.awayι` | present, used |
| structure morphism `Proj A → Spec A₀` | `Proj.toSpecZero`, `Proj.awayι_toSpecZero` | present, used |
| properness of `Proj` (f.g. over `A₀`) | instance `IsProper (Proj.toSpecZero 𝒜)` | present, used (`p1Struct_isProper`) |
| standard affine cover of `Proj` | `Proj.iSup_basicOpen_eq_top'`, `Proj.affineOpenCover` | present, used |
| flatness, Zariski-local on the source | `IsZariskiLocalAtSource.iff_of_iSup_eq_top`, `HasRingHomProperty.Spec_iff` | present, used |
| fibres, Krull dimension | `Scheme.Hom.fiberHomeo`, `PrimeSpectrum.preimageHomeomorphFiber`, `Polynomial.ringKrullDim_of_isNoetherianRing` | present, used |
| `tilde` and localization of sections | `AlgebraicGeometry.tilde`, `tilde.toOpen`, `tilde.isoTop` | present, used |
| quasi-coherent sheaves (abstract) | `SheafOfModules.IsQuasicoherent` | present, not used (no bridge to sections) |
| finite generation of graded pieces | `GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero` | present (finite generators only) |
| **projective morphisms** | — | **absent** |
| **closed immersions into `ℙᴺ` / very ample sheaves** | (`IsClosedImmersion` exists; no embedding theory) | **absent** |
| **graded module sheaves on `Proj`, twists `O(n)` on `ℙᴺ`** | — | **absent** (the project's `O(n)` on `ℙ¹` is built by gluing two charts) |
| **coherent sheaves** | — | **absent** |
| **Serre's theorems A/B, coherence of `Rⁱf_*`** | — | **absent** |
| **affine vanishing of `H¹` for quasi-coherent sheaves** | — | absent in Mathlib; **proved in this round** for modules with the localization property (`H1_subsingleton_of_localizesOn`) and for every `M~` on `Spec R` (`tilde_H1_subsingleton`) |

**Consequence.**  The general theorem F1 (finiteness of `H⁰`, `H¹` of a line bundle on an arbitrary
projective flat curve over `𝓞_K`) needs, beyond this round: twisting sheaves `O(n)` on `ℙᴺ_{𝓞_K}`
as `𝒪`-modules (graded-module sheaves on `Proj`), Serre's theorem that `L(n)` is globally generated
for `n ≫ 0` (F3), and the computation F2 for `ℙᴺ`.  The first missing dependency is the
construction of the sheaf `M~` on `Proj A` attached to a graded `A`-module `M` (in particular
`O(n)`), with `Γ(D₊(f), M~) = (M_f)₀`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.Round4EAudit

#check @Proj
#check @Proj.toSpecZero
#check @Proj.awayι_toSpecZero
#check @Proj.basicOpenIsoSpec
#check @Proj.iSup_basicOpen_eq_top'
#check @Proj.affineOpenCover
#check @IsZariskiLocalAtSource.iff_of_iSup_eq_top
#check @HasRingHomProperty.Spec_iff
#check @Scheme.Hom.fiberHomeo
#check @PrimeSpectrum.preimageHomeomorphFiber
#check @Polynomial.ringKrullDim_of_isNoetherianRing
#check @AlgebraicGeometry.tilde
#check @AlgebraicGeometry.tilde.toOpen
#check @AlgebraicGeometry.tilde.isoTop
#check @SheafOfModules.IsQuasicoherent
#check @GradedAlgebra.exists_finset_adjoin_eq_top_and_homogeneous_ne_zero
#check @IsClosedImmersion

example {A : Type} [CommRing A] (𝒜 : ℕ → Submodule A (MvPolynomial (Fin 2) A))
    [GradedAlgebra 𝒜] [Algebra.FiniteType (𝒜 0) (MvPolynomial (Fin 2) A)] :
    IsProper (Proj.toSpecZero 𝒜) := inferInstance

end ArithCoh.Round4EAudit
