module

public import RequestProject.SerreLambda.ExtGlobalConormalChartUnit
public import RequestProject.SerreLambda.ExtGlobalChartRestrictionCore

/-! Restriction for the existing global conormal charts. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  {U V : Y.Opens} (h : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

variable [(immersionIdealSheaf i).IsQuasicoherent]

/-- The existing global conormal charts commute with the independent
source-ring restriction induced by the literal map on I/I². -/
theorem conormalAffineSpecIso_restriction :
    (Scheme.Modules.pullback
      (Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op))).map
        (conormalAffineSpecIso i U hU).hom ≫ sourceConormalTildeBaseChangeMap i h hU hV =
    (affineSpecPullbackRestrictionIso (immersionConormalSheaf i)
      (hU.preimage i) (hV.preimage i) (i.preimage_mono h)).hom ≫
        (conormalAffineSpecIso i V hV).hom := by
  let I := RingHom.ker (i.app U).hom
  let J := RingHom.ker (i.app V).hom
  let K := ModuleCat.of (Γ(Y, U) ⧸ I) I.Cotangent
  let L := ModuleCat.of (Γ(Y, V) ⧸ J) J.Cotangent
  let μU := Spec.map (CommRingCat.ofHom
    (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom)
  let μV := Spec.map (CommRingCat.ofHom
    (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom)
  let f := Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op)
  let FU := (immersionConormalSheaf i).restrict (hU.preimage i).fromSpec
  let FV := (immersionConormalSheaf i).restrict (hV.preimage i).fromSpec
  let T := (Scheme.Modules.pullback μV).obj (tilde (R := CommRingCat.of (Γ(Y, V) ⧸ J)) L)
  let z (x : I) := (affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ U)
    (hU.preimage i)).inv (immersionConormalClassSection i U x)
  let w (x : I) := (affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ V)
    (hV.preimage i)).inv (immersionConormalClassSection i V (idealKernelCoeffMap i h x))
  let v (x : I) := conormalTopUnit μV (tilde (R := CommRingCat.of (Γ(Y, V) ⧸ J)) L)
    ((tilde.isoTop (R := CommRingCat.of (Γ(Y, V) ⧸ J)) L).hom
      (J.toCotangent (idealKernelCoeffMap i h x)))
  have hv (x : I) : (sourceConormalTildeBaseChangeMap i h hU hV).app ⊤
      (conormalTopUnit f ((Scheme.Modules.pullback μU).obj
        (tilde (R := CommRingCat.of (Γ(Y, U) ⧸ I)) K))
        (conormalTopUnit μU (tilde (R := CommRingCat.of (Γ(Y, U) ⧸ I)) K)
          ((tilde.isoTop (R := CommRingCat.of (Γ(Y, U) ⧸ I)) K).hom (I.toCotangent x)))) =
      v x := by
    exact (sourceConormalTildeBaseChangeMap_generator i h hU hV (I.toCotangent x)).trans
      (congrArg (fun y : J.Cotangent =>
        conormalTopUnit μV (tilde (R := CommRingCat.of (Γ(Y, V) ⧸ J)) L)
          ((tilde.isoTop (R := CommRingCat.of (Γ(Y, V) ⧸ J)) L).hom y))
        (immersionConormalRestriction_toCotangent i h x))
  have actualResult := pullbackChartSquare_of_generators
    (B := CommRingCat.of (Γ(Y, U) ⧸ I))
    (P := Spec Γ(X, i ⁻¹ᵁ V)) (Q := Spec Γ(X, i ⁻¹ᵁ U))
    f μU K FU FV T (conormalAffineSpecIso i U hU)
    (affineSpecPullbackRestrictionIso (immersionConormalSheaf i)
      (hU.preimage i) (hV.preimage i) (i.preimage_mono h))
    (conormalAffineSpecIso i V hV) (sourceConormalTildeBaseChangeMap i h hU hV)
    I I.toCotangent I.toCotangent_surjective _ _ _
    (fun x => conormalAffineSpecIso_generator i U hU x)
    (fun x => conormalClassSection_chart_restriction i h hU hV x)
    (fun x => conormalAffineSpecIso_generator i V hV (idealKernelCoeffMap i h x)) hv
  exact actualResult

end ArithCoh.SerreLambda
