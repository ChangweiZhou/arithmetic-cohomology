module

public import RequestProject.Mumford.LocalCanonicalLatticeActualMapCore
public import RequestProject.Mumford.OriginalOmegaNativeTargetModuleCore

/-! Whole-lattice images under the named actual B/P/T generic comparisons.
Verification status is recorded by source-bound receipts. This conditional
receiver uses no fixed Q1/Q2 reference data or determinant comparison. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] originalNativeH0GenericPrime originalNativeH0GenericCoeffAlgebra
  originalNativeH0GenericSourceAlgebra originalNativeH0GenericTargetAlgebra
  originalNativeH0GenericTargetTower

local notation "Rv" => originalBaseAtPrime C E a v
local notation "Fv" => FractionRing (originalBaseAtPrime C E a v)

/-- The whole localized Cartier algebra lattice maps into the original
K-section space as the R_v-span of its original arithmetic canonical lattice. -/
theorem originalBLocalGenericToOriginalSections_canLattice :
    (canLattice Rv Fv (originalBAtPrime C E a v)).map
        (originalBLocalGenericToOriginalSections C E a v).toLinearMap =
      Submodule.span Rv
        (canLattice (𝓞 K) K Γ(E.D, ⊤) : Set (K ⊗[𝓞 K] Γ(E.D, ⊤))) :=
  genericTensorEquiv_maps_localCanonicalLattice
    (originalBLocalGenericToOriginalSections C E a v)
    (originalBLocalGenericToOriginalSections_one C E a v)

/-- Exact entire-lattice attachment for the actual P_v and the literal
original omega-restriction H0, through the named geometric generic map. -/
theorem originalOmegaLocalGenericToOriginalH0_canLattice :
    letI := originalOmegaNativeGenericTargetModule C E a v
    (canLattice Rv Fv (originalPOverLocalB C E a v)).map
        (originalOmegaLocalGenericToOriginalH0 C E a v).toLinearMap =
      Submodule.span Rv
        (canLattice (𝓞 K) K
          (HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :
          Set (K ⊗[𝓞 K]
            HR (baseHom (E.ι ≫ C.f))
              ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)) :=
  letI := originalOmegaNativeGenericTargetModule C E a v
  actualGenericMap_maps_localCanonicalLattice
    (R := 𝓞 K) (S := Rv) (F := Fv) (K := K)
    (M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
    (N := originalPOverLocalB C E a v)
    (originalOmegaH0ToLocalAlgebraSections C E a v)
    (originalOmegaLocalGenericToOriginalH0 C E a v)
    (originalOmegaLocalGenericToOriginalH0_one C E a v)

/-- Exact entire-lattice attachment for T_v and the unchanged squared-H0
module, retaining the same local coefficient and original field maps. -/
theorem originalOmegaSquaredLocalGenericToOriginalH0_canLattice :
    letI := originalOmegaSquaredNativeGenericTargetModule C E a v
    (canLattice Rv Fv (originalTOverLocalB C E a v)).map
        (originalOmegaSquaredLocalGenericToOriginalH0 C E a v).toLinearMap =
      Submodule.span Rv
        (canLattice (𝓞 K) K
          (HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :
          Set (K ⊗[𝓞 K]
            HR (baseHom (E.ι ≫ C.f))
              ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)) :=
  letI := originalOmegaSquaredNativeGenericTargetModule C E a v
  actualGenericMap_maps_localCanonicalLattice
    (R := 𝓞 K) (S := Rv) (F := Fv) (K := K)
    (M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
    (N := originalTOverLocalB C E a v)
    (originalOmegaSquaredH0ToLocalAlgebraSections C E a v)
    (originalOmegaSquaredLocalGenericToOriginalH0 C E a v)
    (originalOmegaSquaredLocalGenericToOriginalH0_one C E a v)

end ArithCoh.Mumford.OriginalS6Divisor
