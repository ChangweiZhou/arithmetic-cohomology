import FaltingsRRActualFrozenSerreInverseEvaluation
import FaltingsRRActualSelectedIdealStalkModule

/-! SOURCE ONLY / UNCOMPILED. Only the SAME selected local arithmetic ideal
map under the actual Spec(stalk)→point factorization. No Ab stalk is upgraded
and no new frame is selected. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open scoped Classical TensorProduct
local macro "greenResidueLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueDatum%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueTensor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedFibreTensorMaps
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueSelected%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalSelectedSupportCoordinate
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResiduePoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalGreenUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueLocal%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalLocalGenerator
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "greenResidueNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
local macro "frozenConeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "rowCoordinateCorrection%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFrozenConeCorrection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (p : (greenResidueLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (greenResidueLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (greenResidueLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "I" => (greenResidueLines% actualRRPrimeNegative) C₀ p
local notation "Pp" => (greenResidueLines% actualRRPrimePositive) C₀ hregular hdim p
local notation "hPp" => (greenResidueLines% actualRRPrimePositive_locallyRankOne) C₀ hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "dI[" q "]" => (greenResidueDatum% actualRRPrimeNegativePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dP[" q "]" => (greenResidueDatum% actualRRPrimePositivePointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected p q
local notation "q[" j "]" => (greenResidueOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j


variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local instance frozenGreenEmbeddingClosed : IsClosedImmersion iσ :=
  complexFibreProjectiveEmbedding_isClosedImmersion C₀ w.embedding
local notation "xj" => (q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
variable (k : C.regularImmersion.ι)
  (hk : complexProjectiveAmbientProjection (C.toProjectiveFlatRelativeCurve) w.embedding ((complexFibreProjectiveEmbedding (C.toProjectiveFlatRelativeCurve) w.embedding) ((q[j]).val (IsLocalRing.closedPoint (CommRingCat.of ℂ)))) ∈ C.regularImmersion.U k)
variable (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "f" => actualRRFrozenOriginalStalkEquationsAt C hregular hdim w p hp j k hk
local notation "t" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "tG" => actualRRFrozenGreenEquationGerm
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW


local notation "F" => actualRRFrozenAppendedStalkEquationsAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW
local notation "l" => actualRRFrozenPointLinearFamily C hregular hdim w p hp j


open CategoryTheory.Abelian ArithCoh.Faltings.RRExtraEquation
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "j₀" => actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
local notation "m" => IsLocalRing.maximalIdeal B
local notation "hl" => actualRRFrozenPointLinearFamily_regular C hregular hdim w p hp j
local notation "hlI" => actualRRFrozenPointLinearFamily_ideal C hregular hdim w p hp j
local notation "hF[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_regular
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "hFI[" hW "]" => actualRRFrozenAppendedStalkEquationsAt_ideal
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "A[" hW "]" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW


open CategoryTheory.Limits
local notation "R" => (Xσ).presheaf.stalk xj
local notation "ρ" => ((iσ).stalkMap xj).hom
local instance : Algebra B R := (ρ).toAlgebra
local notation "Res" => ModuleCat.restrictScalars ρ
local notation "J" => RingHom.ker ρ
local notation "hf" => actualRRFrozenOriginalStalkEquationsAt_regular
  C hregular hdim w p hp j k hk
local notation "hfJ" => actualRRFrozenOriginalStalkEquationsAt_ideal
  C hregular hdim w p hp j k hk
local notation "S" => actualRRFrozenCorrectionCartierRow C hregular hdim w p hp j
local notation "hS" => actualRRFrozenCorrectionCartierRow_shortExact C hregular hdim w p hp j
variable (hW : IsAffineOpen W)
local notation "T" => cartierRow F
local notation "hT" => cartierRow_shortExact F hF[hW]


open ArithCoh.Geom ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.OriginalAdjunctionTensorCover
local notation "i₀" => (frozenConeData% originalPointChart) C E w.embedding j₀
local notation "V" => originalTensorCover C (k,i₀)
local notation "qπ" => (q[j]).val ≫ complexFibreι C₀ w.embedding
local notation "N" => arithmeticNormalDeterminant C
local notation "O" => arithmeticAmbientCanonical C
local notation "ω" => omegaAdj C
local notation "Iinv" => lineInverse (immersionIdealSheaf (E).ι) (E).cartier
local notation "SI" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
local notation "Fibre[" M "]" => GeometricComplexPointFibre (complexLine C₀ w.embedding M) (q[j]).val


open Opposite
local macro "selectedStalk%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSelectedIdealStalkModule
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "s" => (Xσ).fromSpecStalk xj
local notation "εR" => Scheme.stalkClosedPointTo (q[j]).val
local notation "rR" => Spec.map εR
local notation "Γp" => moduleSpecΓFunctor (R := CommRingCat.of ℂ)
local notation "PBs" => Scheme.Modules.pullback s
local notation "PBr" => Scheme.Modules.pullback rR
local notation "Jp" => (q[j]).val.ker
local notation "D" => actualRRCanonicalSelectedArithmeticIdealLocalData
  C hregular hdim hSmooth w P A hConnected p hp j
local notation "v" => D.1.fromSpecStalkOfMem xj (D.2.2 ⟨_,rfl⟩)
local notation "eS" => actualRRCanonicalSelectedArithmeticIdealStalkPullbackIso
  C hregular hdim hSmooth w P A hConnected p hp j

/-- The genuine point factorization, on a specified curve module. -/
def actualRRFrozenStalkPointTransport (M : (Xσ).Modules) :
    GeometricComplexPointFibre ((PBs).obj M) rR ≃ₗ[ℂ]
      GeometricComplexPointFibre M (q[j]).val :=
  ((Γp).mapIso ((Scheme.Modules.pullbackComp rR s).app M ≪≫
    (Scheme.Modules.pullbackCongr
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (q[j]).val)).app M)).toLinearEquiv

/-- The original selected arithmetic ideal map commutes with the actual
second point pullback. This is pseudofunctor associativity and naturality
of the SAME local restriction map D.2.1. -/
theorem actualRRFrozenSelectedIdealStalkPoint_natural
    (z : GeometricComplexPointFibre ((PBs).obj ((PB).obj I)) rR) :
    actualRRFrozenStalkPointTransport C hregular hdim w p hp j (Jp).toModules
      (((Γp).map ((PBr).map (eS).hom)) z) =
    actualRRCanonicalSelectedArithmeticIdealPointEquiv
      C hregular hdim hSmooth w P A hConnected p hp j
      (actualRRFrozenStalkPointTransport C hregular hdim w p hp j ((PB).obj I) z) := by
  let qD := IsOpenImmersion.lift D.1.ι (q[j]).val (by simpa using D.2.2)
  have hqD : rR ≫ v = qD := by
    apply (cancel_mono D.1.ι).mp
    rw [Category.assoc,D.1.fromSpecStalkOfMem_ι,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk,IsOpenImmersion.lift_fac]
  rw [← actualRRCanonicalSelectedArithmeticIdealLocalData_fibre]
  have hF := congrArg (fun η => η.app ((PB).obj I))
    (Scheme.Modules.pseudofunctor_associativity rR v D.1.ι)
  have hJ := congrArg (fun η => η.app (Jp).toModules)
    (Scheme.Modules.pseudofunctor_associativity rR v D.1.ι)
  have hN := (Scheme.Modules.pullbackComp rR v).hom.naturality D.2.1.hom
  have hmap :
      (PBr).map (eS).hom ≫
        (Scheme.Modules.pullbackComp rR s).hom.app (Jp).toModules ≫
        (Scheme.Modules.pullbackCongr
          (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (q[j]).val)).hom.app (Jp).toModules =
      (Scheme.Modules.pullbackComp rR s).hom.app ((PB).obj I) ≫
        (Scheme.Modules.pullbackCongr
          (Scheme.Spec_stalkClosedPointTo_fromSpecStalk (q[j]).val)).hom.app ((PB).obj I) ≫
        ((Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac D.1.ι (q[j]).val _).symm).hom.app
          ((PB).obj I) ≫
        (Scheme.Modules.pullbackComp qD D.1.ι).inv.app ((PB).obj I) ≫
        (Scheme.Modules.pullback qD).map
          ((Scheme.Modules.restrictFunctorIsoPullback D.1.ι).inv.app ((PB).obj I) ≫
            D.2.1.hom ≫ (Scheme.Modules.restrictFunctorIsoPullback D.1.ι).hom.app (Jp).toModules) ≫
        (Scheme.Modules.pullbackComp qD D.1.ι).hom.app (Jp).toModules ≫
        (Scheme.Modules.pullbackCongr (IsOpenImmersion.lift_fac D.1.ι (q[j]).val _)).hom.app
          (Jp).toModules) := by
    dsimp only [actualRRCanonicalSelectedArithmeticIdealStalkPullbackIso,
      selectedStalk% actualRRSelectedIdealStalkRestriction,Iso.trans_hom,Iso.symm_hom,
      Functor.mapIso_hom] at *
    simp only [Functor.map_comp,Category.assoc,NatTrans.comp_app,
      Functor.whiskerRight_app,Functor.whiskerLeft_app,
      Functor.associator_hom_app,Category.comp_id] at hF hJ
    rw [← hqD]
    simp only [Functor.map_comp,Category.assoc]
    rw [← Category.assoc,← hF,Category.assoc,hN]
    simp only [Category.assoc,Iso.hom_inv_id_app_assoc,Iso.inv_hom_id_app_assoc]
    rw [hJ]
    simp [Scheme.Modules.pullbackCongr,Category.assoc]
  simpa only [actualRRFrozenStalkPointTransport,actualRRLocalIdealFibreIso,
    Iso.toLinearEquiv_apply,Iso.trans_hom,Functor.mapIso_hom,Functor.map_comp,
    ModuleCat.comp_apply] using ConcreteCategory.congr_hom (congrArg (Γp).map hmap) z

end ArithCoh.Faltings.RiemannRochConstruction
