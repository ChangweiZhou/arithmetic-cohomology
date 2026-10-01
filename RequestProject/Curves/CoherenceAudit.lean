module

public import Mathlib

/-!
# Round 4C: capability audit for the geometric `RΓ` side (C1, C2, C7)

Every declaration listed here is type-checked against the pinned Mathlib.

| Topic | Mathlib declaration | used in Round 4C |
|---|---|---|
| affine opens | `AlgebraicGeometry.IsAffineOpen` | yes |
| affine morphisms into separated schemes | `AlgebraicGeometry.IsAffineHom.of_comp` | yes (C1) |
| preimage / image of affine opens | `IsAffineOpen.preimage`, `IsAffineOpen.image_of_isOpenImmersion` | yes (C1) |
| separated schemes | `AlgebraicGeometry.Scheme.IsSeparated` | yes |
| proper morphisms | `AlgebraicGeometry.IsProper` | structure field only |
| properness of `Proj` | `Proj.toSpecZero` is proper (instance) | audit only |
| flat morphisms, affine-locally | `AlgebraicGeometry.Flat`, `HasRingHomProperty.appLE` | yes (torsion-freeness) |
| flat modules and regular elements | `Module.Flat.isSMulRegular_of_nonZeroDivisors` | yes |
| fibres | `AlgebraicGeometry.Scheme.Hom.fiber` | structure field only |
| Krull dimension | `topologicalKrullDim` | structure field only |
| sheaves of modules | `AlgebraicGeometry.Scheme.Modules`, `SheafOfModules.toSheaf` | yes |
| quasi-coherent sheaves | `SheafOfModules.IsQuasicoherent`, `AlgebraicGeometry.tilde` | audit only |
| derived-functor cohomology | `CategoryTheory.Sheaf.H'` | yes |
| Mayer–Vietoris | `GrothendieckTopology.MayerVietorisSquare.sequence_exact`, `Opens.mayerVietorisSquare` | yes (C3) |
| projective lifting | `Module.projective_lifting_property` | yes (C8, C9) |
| f.g. torsion-free over a PID is free | `Module.free_of_finite_type_torsion_free'` | yes (C8) |

**Not found in Mathlib (the C7 blocker).**  There is no theorem that the cohomology
`Hⁱ(X, F)` of a coherent sheaf on a scheme proper over a Noetherian ring is a finitely generated
module — not even for `i = 0`, and not for projective morphisms (Serre's theorem).  Mathlib also has
no notion of coherent sheaf, no Čech-to-derived comparison for quasi-coherent sheaves, and no
vanishing of higher cohomology of quasi-coherent sheaves on affine schemes in general.  Round 4C
therefore:

* proves affine vanishing (`q = 1, 2`) for sheaves trivialised on the affine open (C2);
* proves the Čech comparison in degrees `0, 1` for finite covers (C5), from scratch;
* takes the finiteness of `H⁰(X, L)`, `H¹(X, L)` as an explicit hypothesis of the geometric C8 and
  principal theorems (never as a structure field), and discharges it for `ℙ¹_R`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace ArithCoh.CurvesAudit

#check @IsAffineOpen
#check @IsAffineHom.of_comp
#check @IsAffineOpen.preimage
#check @IsAffineOpen.image_of_isOpenImmersion
#check @Scheme.IsSeparated
#check @IsProper
#check @Proj.toSpecZero
#check @Flat
#check @HasRingHomProperty.appLE
#check @Module.Flat.isSMulRegular_of_nonZeroDivisors
#check @Scheme.Hom.fiber
#check @topologicalKrullDim
#check @Scheme.Modules
#check @SheafOfModules.toSheaf
#check @SheafOfModules.IsQuasicoherent
#check @AlgebraicGeometry.tilde
#check @Sheaf.H'
#check @GrothendieckTopology.MayerVietorisSquare.sequence_exact
#check @Module.projective_lifting_property
#check @Module.free_of_finite_type_torsion_free'

end ArithCoh.CurvesAudit
