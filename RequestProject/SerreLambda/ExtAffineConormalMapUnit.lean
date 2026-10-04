module

public import RequestProject.SerreLambda.ExtAffineConormalUnit

/-! Actual quotient-chart conormal restriction, using the accepted geometric
unit formula for the existing conormal comparison. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)

/-- The independently induced conormal tilde map has the literal conormal
restriction as its adjunction unit. -/
theorem conormalTildeBaseChangeMap_unit :
    affineTildeGeometricUnit (CommRingCat.ofHom (immersionQuotientRestriction i h))
        (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent) ≫
      (moduleSpecΓFunctor (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)) ⋙
        ModuleCat.restrictScalars (immersionQuotientRestriction i h)).map
          (conormalTildeBaseChangeMap i h) ≫
      (ModuleCat.restrictScalars (immersionQuotientRestriction i h)).map
        (tilde.isoTop (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
          (ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
            (RingHom.ker (i.app V).hom).Cotangent)).inv =
      conormalRestrictionHom i h := by
  let β := immersionQuotientRestriction i h
  let K := ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
    (RingHom.ker (i.app U).hom).Cotangent
  let L := ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
    (RingHom.ker (i.app V).hom).Cotangent
  let F := ModuleCat.restrictScalars β
  let G := moduleSpecΓFunctor (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
  let κ := conormalBaseChangeMap i h
  have hn := conormalTildeIsoTop_naturality
    (R := CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)) κ
  dsimp only [conormalTildeBaseChangeMap]
  rw [Functor.map_comp, Category.assoc]
  simp only [Functor.comp_map]
  rw [← Functor.map_comp, hn, Functor.map_comp]
  have hu := affineTildePullbackIso_unit (CommRingCat.ofHom β) K
  have hk : (ModuleCat.extendRestrictScalarsAdj β).unit.app K ≫ F.map κ =
      conormalRestrictionHom i h :=
    ((ModuleCat.extendRestrictScalarsAdj β).homEquiv _ _).apply_symm_apply _
  simpa only [Functor.comp_map, Category.assoc] using (congrArg (fun k => k ≫ F.map κ) hu).trans hk

end ArithCoh.SerreLambda
