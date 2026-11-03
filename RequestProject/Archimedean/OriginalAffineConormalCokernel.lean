import RequestProject.Archimedean.OriginalAffineConormalDifferentialFormula
import RequestProject.Archimedean.OriginalAffineKaehlerProjectionFormula
import RequestProject.Archimedean.OriginalConormalDifferentialComplex
import RequestProject.Archimedean.ExtensionCotangentTildeCokernel

/-!
# Original geometric conormal quotient is the actual Kähler sheaf

The two original geometric arrows, converted through the ORIGINAL
closed-immersion affine sheaf carriers, are the actual algebraic
cotangent complex and its Kähler projection (not merely a complex
with zero composite). The underlying algebraic exactness is already
in Mathlib; the existing tilde left adjoint preserves the cokernel.

We use the two genuine arrow equalities to transport that colimit
to the original affine source chart, producing an actual
COKERNEL statement in the category of original scheme module sheaves.

This is exactness at the middle and right terms:
  (I/I²)|_U -> (Ω_ambient⊗O_X)|_U -> (Ω_X)|_U -> 0.

It does NOT claim that the first arrow is injective on singular
lci fibres; formal smoothness or appropriate geometric regularity
is needed for injectivity. The global covering-family colimit
and determinant adjunction remain separate steps.

No Lean compilation or axiom audit was run; source candidate only.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.Archimedean

variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k))
  (i : X ⟶ Y) (hi : i ≫ gY = gX)
  [IsClosedImmersion i] (U : Y.Opens) (hU : IsAffineOpen U)

/-- Original affine conormal complex, with the *actual geometric*
projection from the same base square. Its composite is zero by
the already proved original ideal-kernel differential formula. -/
def originalAffineConormalCofork :
    CokernelCofork
      ((Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
        (originalConormalDifferential gY i)) :=
  CokernelCofork.ofπ
    ((Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
      (originalSameBaseKaehlerProjection gY gX i hi)) (by
        rw [← Functor.map_comp]
        rw [originalSameBaseKaehlerProjection,
          originalConormalDifferential_projection_zero, Functor.map_zero])

/-- The ORIGINAL sheaf projection is the actual cokernel of the
ORIGINAL conormal differential on this closed-immersion affine chart.

Both maps are compared, on their original geometric carriers, with
Mathlib's specific cotangent complex; no new exactness input or
unrelated sheaf-map comparison is supplied to this theorem. -/
noncomputable def originalAffineConormalIsCokernel :
    IsColimit (originalAffineConormalCofork gY gX i hi U hU) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  let T := tilde.functor Γ(X, i ⁻¹ᵁ U)
  let eI := originalClosedConormalAffineCotangentIso gY gX i hi U hU
  let eΩ := originalClosedAffineCotangentSpaceIso gY gX i hi U hU
  let eX := affineOpenKaehlerTildeIso gX (hU.preimage i).fromSpec
    (originalAffineChart_over gX (i ⁻¹ᵁ U) (hU.preimage i))
  let δ := (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
    (originalConormalDifferential gY i)
  let π := (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
    (originalSameBaseKaehlerProjection gY gX i hi)
  have hd : T.map (ModuleCat.ofHom P.cotangentComplex) =
      eI.inv ≫ δ ≫ eΩ.hom := by
    rw [← originalAffineConormalDifferentialModule_eq_cotangentComplex
      gY gX i hi U hU]
    exact originalAffineConormalDifferentialModule_map
      gY gX i hi U hU
  have hp : T.map (ModuleCat.ofHom P.toKaehler) =
      eΩ.inv ≫ π ≫ eX.inv := by
    rw [← originalAffineKaehlerProjectionModule_eq_toKaehler
      gY gX i hi U hU]
    exact originalAffineKaehlerProjectionModule_map
      gY gX i hi U hU
  refine IsCokernel.ofIso
    (f := T.map (ModuleCat.ofHom P.cotangentComplex))
    (extensionCotangentTildeIsCokernel P)
    (originalAffineConormalCofork gY gX i hi U hU)
    eI.symm eΩ.symm eX ?_ ?_
  · change eI.inv ≫ δ =
      T.map (ModuleCat.ofHom P.cotangentComplex) ≫ eΩ.inv
    rw [hd]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · change eΩ.inv ≫ π =
      T.map (ModuleCat.ofHom P.toKaehler) ≫ eX.hom
    rw [hp]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end ArithCoh.Archimedean
