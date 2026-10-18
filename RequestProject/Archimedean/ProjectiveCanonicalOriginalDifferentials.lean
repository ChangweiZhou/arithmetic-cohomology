import RequestProject.Archimedean.ProjectiveCanonicalSheafNormalization

/-! The original canonical-to-twist isomorphism is normalized directly on
universal differentials of the original section ring, through its original
`topToSections` map. This fixes the source of subsequent scalar extension. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

/-- The actual standard twist unit is the signed ordered original universal
differential wedge under the original top-form sheafification map. -/
theorem projectiveTopDifferentialsIsoTwist_inv_topToSections
    (i : Fin (N + 1)) :
    letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
    (projectiveTopDifferentialsIsoTwist R N).inv.val.app
        (op (standardOpen R N i))
      ((twistChartSections R N (-((N + 1 : ℕ) : ℤ)) i le_rfl).symm 1) =
      (structureMap R N).topToSections N (standardOpen R N i)
        ((-1 : Γ(space R N, standardOpen R N i)) ^ i.val •
          exteriorPower.ιMulti Γ(space R N, standardOpen R N i) N
            (fun a : Fin N => KaehlerDifferential.D R
              Γ(space R N, standardOpen R N i)
                (coordinateSection R N i (i.succAbove a)))) := by
  letI := (structureMap R N).sectionsAlgebra (standardOpen R N i)
  let k := (structureMap R N).kaehlerToSectionsₗ (standardOpen R N i)
  let d : Fin N → CommRingCat.KaehlerDifferential
      ((structureMap R N).constToPresheaf.app (op (standardOpen R N i))) :=
    fun a => KaehlerDifferential.D R Γ(space R N, standardOpen R N i)
      (coordinateSection R N i (i.succAbove a))
  have hb :
      (projectiveCoordinateSheafBasis R N i (W := standardOpen R N i) le_rfl :
        Fin N → Γ((structureMap R N).kaehler, standardOpen R N i)) = k ∘ d := by
    funext a
    rw [projectiveCoordinateSheafBasis_apply]
    change (structureMap R N).kaehler.presheaf.map (𝟙 _) _ = _
    rw [(structureMap R N).kaehler.presheaf.map_id]
    rfl
  have hw : exteriorPower.map N k
      (exteriorPower.ιMulti Γ(space R N, standardOpen R N i) N d) =
      exteriorPower.ιMulti Γ(space R N, standardOpen R N i) N
        (projectiveCoordinateSheafBasis R N i le_rfl) := by
    rw [exteriorPower.map_apply_ιMulti, hb]
  have hs := (exteriorPower.map N k).map_smul
    ((-1 : Γ(space R N, standardOpen R N i)) ^ i.val)
    (exteriorPower.ιMulti Γ(space R N, standardOpen R N i) N d)
  rw [hw] at hs
  refine (projectiveTopDifferentialsIsoTwist_inv_chart_one R N i
    (W := standardOpen R N i) le_rfl).trans ?_
  exact congrArg
    (fun x => (((PresheafOfModules.sheafificationAdjunction
      (𝟙 (space R N).ringCatSheaf.val)).unit.app
      ((Scheme.Modules.presheafExteriorPower (space R N) N).obj
        (structureMap R N).kaehler.val)).app (op (standardOpen R N i))).hom x)
    hs.symm

end ArithCoh.Projective
