import FaltingsRRActualFrozenCartierFrame
import FaltingsRRActualFrozenConeExt
import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition
import RequestProject.Archimedean.OriginalLinePullbackSectionRefinement

/-! PRIVATE SOURCE / UNCOMPILED. The ORIGINAL Cartier quotient-to-point
augmentation, evaluated by the canonical residue-field map, is the original
unit coefficient frame followed by stalkClosedPointTo. Arbitrary coefficients
are covered because the actual curve stalk is the quotient of the ambient
stalk. This is not an inference from the unit vector without generation. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.ClosedImmersion
open ArithCoh.Archimedean.H1BaseChange
open ArithCoh.Faltings.RRPointOriginalApplication
open ArithCoh.Archimedean.ActualOmegaTensorRefinement
open scoped Classical TensorProduct ChangeOfRings
local macro "unitData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "unitAmbient%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualAmbientStalkCoefficientComparison
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "unitFrame%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenCartierFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section OriginalUnitGenerator
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_separable C₀ E
variable (k : primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E))
local notation "q" => primeHorizontalOriginalPoint C₀ E σ k
local notation "Xσ" => complexFibre C₀ σ
local notation "ι" => complexFibreι C₀ σ
local notation "x" => (q).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "R" => (Xσ).presheaf.stalk x
local notation "s" => (Xσ).fromSpecStalk x
local notation "iσ" => complexFibreProjectiveEmbedding C₀ σ
local notation "B" => (unitData% originalPointAmbientStalk) C E σ k
local notation "ρ" => ((iσ).stalkMap x).hom
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "GX" => arithmeticSerrePushforward C₀ O hO
local notation "U" => (unitData% originalPointArithmeticChart) C E σ k
local notation "V" => C.embedding ⁻¹ᵁ U
local notation "hV" => ((unitData% originalPointArithmeticChartAffine) C E σ k).preimage C.embedding
local notation "T" => (unitData% originalPointAffineRing) C
local notation "θ" => (unitData% originalPointStalkScalar) C E σ k
local notation "α" => (unitData% originalPointAffineScalar) C E σ k
local notation "ψ" => originalPointCurveStalkScalar C E σ k
local notation "ΓR" => moduleSpecΓFunctor (R := R)

/-- Exact unit readback of the actual curve-stalk section comparison. This
uses its defining affine pullback unit, not a chosen module generator. -/
private theorem originalCurveStalkUnitGenerator :
    (Scheme.ΓSpecIso R).hom
      ((ΓR).map ((Scheme.Modules.pullback s).map (pullbackUnitIso ι).hom ≫
        (pullbackUnitIso s).hom)
        (((unitAmbient% originalPointCurveStalkSectionsTensorIso) C E σ k O hO).hom
          ((1 : R) ⊗ₜ[Γ(C.X,V),ψ] (1 : Γ(C.X,V))))) = 1 := by
  let a := Spec.map (CommRingCat.ofHom ψ)
  let N := (O).restrict (hV).fromSpec
  have hsec : (affineOpenSectionsIso O V hV).inv (1 : Γ(C.X,V)) =
      (1 : Γ(C.X,(hV).fromSpec ''ᵁ ⊤)) := by
    simp only [affineOpenSectionsIso, originalAffineSectionsLinearIso,
      Iso.trans_inv, Scheme.Modules.restrictAppIso, Iso.refl_inv,
      Scheme.Modules.restrictFunctorComp_inv_app_app, map_one]
  have hr : ((Scheme.Modules.restrictFunctorIsoPullback (hV).fromSpec).hom.app O).app ⊤
      (1 : Γ(C.X,(hV).fromSpec ''ᵁ ⊤)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (hV).fromSpec).unit.app O).app ⊤ 1 := by
    have hh := congrArg (fun f => f.app ⊤ (1 : Γ(C.X,⊤)))
      (originalRestrictPullback_unit (hV).fromSpec O)
    simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.pushforward_map_app,
      Scheme.Modules.restrictAdjunction_unit_app_app, map_one] using hh
  dsimp only [unitAmbient% originalPointCurveStalkSectionsTensorIso,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ModuleCat.comp_apply]
  rw [ModuleCat.ExtendScalars.map_tmul, affinePullbackSectionsIso_one_tmul, hsec]
  dsimp only [unitAmbient% originalPointCurveStalkRestrictionIso,
    Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom,
    Functor.map_comp, affinePullbackSectionsUnit]
  simp only [Category.assoc, ← Functor.map_comp]
  rw [pullbackUnitIso_comp_inv, pullbackUnitIso_congr, pullbackUnitIso_comp]
  change (Scheme.ΓSpecIso R).hom
    ((pullbackUnitIso a).hom.app ⊤
      (((Scheme.Modules.pullback a).map
        (((Scheme.Modules.restrictFunctorIsoPullback (hV).fromSpec).hom.app O) ≫
          (pullbackUnitIso (hV).fromSpec).hom)).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app N).app ⊤ 1))) = 1
  rw [pullbackMap_unit_top]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [hr, pullbackUnitIso_unit_top, map_one, pullbackUnitIso_unit_top, map_one, map_one]

/-- The closed-immersion tensor comparison preserves the SAME original
arithmetic unit, including its two pullback-unit maps. -/
private theorem originalAmbientStalkUnitGenerator :
    (Scheme.ΓSpecIso R).hom
      ((ΓR).map ((Scheme.Modules.pullback s).map (pullbackUnitIso ι).hom ≫
        (pullbackUnitIso s).hom)
        ((originalPointStalkCoefficientComparison C E σ k O hO).hom
          (((unitData% originalPointStalkGeometricSectionsIso) C E σ k GX).hom
            ((1 : B) ⊗ₜ[T,θ] ((1 : T) ⊗ₜ[Γ(space (𝓞 K) C.dimension,U),α]
              (1 : Γ(GX,U))))))) = 1 := by
  have he : ((unitData% originalPointStalkGeometricSectionsIso) C E σ k GX).hom
      ((1 : B) ⊗ₜ[T,θ] ((1 : T) ⊗ₜ[Γ(space (𝓞 K) C.dimension,U),α]
        (1 : Γ(GX,U)))) =
      ((unitAmbient% originalPointAmbientStalkSectionsTensorIso) C E σ k O hO).hom
        ((1 : B) ⊗ₜ[Γ(space (𝓞 K) C.dimension,U),(θ).comp α] (1 : Γ(GX,U))) := by
    rw [← ModuleCat.extendScalarsComp_hom_app_one_tmul]
    simp only [unitData% originalPointStalkGeometricSectionsIso,
      unitAmbient% originalPointAmbientStalkSectionsTensorIso,
      Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply, Iso.hom_inv_id_apply]
  rw [he, originalPointStalkCoefficientComparison_one_tmul]
  exact originalCurveStalkUnitGenerator C E σ k

end OriginalUnitGenerator

section FrozenOriginalPoint
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
variable (p : (unitLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (unitLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (unitLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((unitLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "q" => (unitOrdered% actualRRHorizontalOrderedPoint) C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "x" => (q).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "R" => (Xσ).presheaf.stalk x
local notation "B" => (Pσ).presheaf.stalk (iσ x)
local notation "m" => IsLocalRing.maximalIdeal B
local notation "ρ" => ((iσ).stalkMap x).hom
local notation "εR" => (Scheme.stalkClosedPointTo (q).val).hom
local notation "εB" => (Scheme.stalkClosedPointTo ((q).val ≫ iσ)).hom
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
local notation "e" => actualRRFrozenCartierUnitCoefficientFrame C hregular hdim w p hp j
local notation "β" => actualRRFrozenOriginalCartierPointMap C hregular hdim w p hp j
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local instance : IsClosedImmersion iσ := complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding

/-- Canonical ambient residue-field embedding induced by the SAME rational
point. It is fixed before evaluating any original Ext or Cartier class. -/
def actualRRFrozenAmbientResiduePointMap : (B ⧸ m) →+* ℂ :=
  Ideal.Quotient.lift m εB (by
    intro b hb
    have hker : RingHom.ker εB = m := by
      ext a
      rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal,
        ← isUnit_map_iff εB a]
      simp only [isUnit_iff_ne_zero, not_not]
    exact hker.symm ▸ hb)

/-- This is the ordinary field embedding, so cancellation through it is valid. -/
theorem actualRRFrozenAmbientResiduePointMap_injective :
    Function.Injective (actualRRFrozenAmbientResiduePointMap C hregular hdim w p hp j) :=
  (actualRRFrozenAmbientResiduePointMap C hregular hdim w p hp j).injective

private def frozenOriginalUnitGenerator : (S).X₂ := by
  simpa only [unitData% originalPointAmbientStalk, unitData% originalAmbientPoint,
    unitData% originalPoint, ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using
    ((1 : (unitData% originalPointAmbientStalk) C E w.embedding j₀) ⊗ₜ
      ((1 : (unitData% originalPointAffineRing) C) ⊗ₜ
        (1 : Γ(arithmeticSerrePushforward C₀ (SheafOfModules.unit C.X.ringCatSheaf)
          (locallyRankOne_unit C.X), (unitData% originalPointArithmeticChart) C E w.embedding j₀))))

private theorem frozenOriginalUnitGenerator_frame :
    (e).hom (frozenOriginalUnitGenerator C hregular hdim w p hp j) = 1 := by
  have h := originalAmbientStalkUnitGenerator C E w.embedding j₀
  simpa only [actualRRFrozenCartierUnitCoefficientFrame, frozenOriginalUnitGenerator,
    actualRRCanonicalSelectedAmbientUnitCoefficientIso,
    unitFrame% frozenCartierSpecUnitIso, Iso.trans_hom, Functor.mapIso_hom,
    ModuleCat.comp_apply, unitData% originalPointAmbientStalk,
    unitData% originalAmbientPoint, unitData% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    Scheme.Hom.comp_apply] using h

private theorem frozenOriginalUnitGenerator_point :
    β ((S).g (frozenOriginalUnitGenerator C hregular hdim w p hp j)) = 1 := by
  have h := (unitData% originalPointAffineCartierToPoint_projection) C E w.embedding j₀
  dsimp only [actualRRFrozenOriginalCartierPointMap,
    actualRRFrozenCorrectionCartierRow, actualRRFrozenCorrectionAffineCartierRow,
    unitData% originalPointStalkCartierPointAugmentation,
    unitData% originalPointStalkCartierToPoint, frozenOriginalUnitGenerator,
    Iso.trans_hom, ModuleCat.comp_apply]
  rw [← Functor.map_comp, h, ModuleCat.ExtendScalars.map_tmul]
  simp only [unitData% originalPointAffineAugmentationMap,
    ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.fromExtendScalars_hom_apply,
    TensorProduct.lift.tmul, ModuleCat.ExtendRestrictScalarsAdj.HomEquiv.evalAt_apply,
    unitData% originalPointAffineSectionEvaluation, one_smul, map_one,
    unitData% originalPointStalkEquationQuotientIso,
    equationQuotientScalarIso_tmul, unitData% originalPointStalkMaximalQuotientIso,
    equationQuotientIdealIso_hom_mk, one_mul, map_one]

/-- Every original P coefficient is generated over the actual AMBIENT stalk
by the displayed unit: the embedding stalk map is genuinely surjective. -/
private theorem frozenOriginalUnitGenerator_spans (z : (S).X₂) :
    ∃ b : B, z = b • frozenOriginalUnitGenerator C hregular hdim w p hp j := by
  obtain ⟨b,hb⟩ := (iσ).stalkMap_surjective x ((e).hom z)
  refine ⟨b, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (e).hom).1
  rw [map_smul, frozenOriginalUnitGenerator_frame]
  change (e).hom z = ρ b * 1
  simpa only [mul_one] using hb.symm

/-- The required ORIGINAL quotient augmentation/unit-frame normalization.
No quotient scalar, commuting square or metric identity is an input. -/
theorem actualRRFrozenCartierUnitCoefficientFrame_point (z : (S).X₂) :
    actualRRFrozenAmbientResiduePointMap C hregular hdim w p hp j (β ((S).g z)) =
      εR ((e).hom z) := by
  obtain ⟨b,rfl⟩ := frozenOriginalUnitGenerator_spans C hregular hdim w p hp j z
  rw [map_smul, map_smul, frozenOriginalUnitGenerator_point,
    map_smul, frozenOriginalUnitGenerator_frame]
  change actualRRFrozenAmbientResiduePointMap C hregular hdim w p hp j
      ((Ideal.Quotient.mk m b) * 1) = εR (ρ b * 1)
  simp only [mul_one, actualRRFrozenAmbientResiduePointMap, Ideal.Quotient.lift_mk]
  exact congrArg (fun f => f b)
    (congrArg CommRingCat.Hom.hom (Scheme.stalkClosedPointTo_comp (q).val iσ))

end FrozenOriginalPoint
end ArithCoh.Faltings.RiemannRochConstruction
