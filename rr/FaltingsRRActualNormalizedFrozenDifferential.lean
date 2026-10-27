import FaltingsRROriginalAdjunctionSectionFactorization
import FaltingsRRActualFrozenPacketAmbientDerivative
import FaltingsRROriginalAdjunctionPointReceiver
import FaltingsRRActualCanonicalGreenResidueVector
import FaltingsOriginalDeltaSquare

/-! PRIVATE SOURCE DRAFT, UNCOMPILED. Terminal application of the original
normalized conormal adjunction to the actual frozen ambient lift. The derivative and point receivers now have source bodies; the entire chain
is still uncompiled. No normalization is a premise. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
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

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
variable (i : Fin (C.dimension + 1)) (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
  (r : principalRing C w.embedding i a) (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
      complexFibreι (C.toProjectiveFlatRelativeCurve) w.embedding = b ≫ (conormalCover C k).ι)
  (qB : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
    (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
      (localizationMap C w.embedding i a r)))
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hW : IsAffineOpen W) (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r)).opensRange)
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local notation "T" => localizedRing C w.embedding i a r
local notation "U" => Γ(Xσ,W)
local notation "R" => (Xσ).presheaf.stalk xj
local notation "f" => principalRestriction C w.embedding i a
local notation "g" => localizationMap C w.embedding i a r
local notation "u" => refinedChartMap C₀ w.embedding i (f ≫ g)
local notation "α" => commonRefinementRingMap u W hW hRange
local notation "γ" => (Xσ).presheaf.germ W xj (hqW ⟨_,rfl⟩)
local notation "L" => complexLine C₀ w.embedding (omegaAdj C)
local notation "tW" => (Xσ).presheaf.map (homOfLE hWG).op (dG).2.2.1
local instance : Algebra ℂ U := affineSectionAlgebra (complexFibreMap C₀ w.embedding) W
local instance : Algebra U R := (γ).hom.toAlgebra
local instance : Algebra T U := (α).hom.toAlgebra
local instance : Algebra T R := ((γ).hom.comp (α).hom).toAlgebra
local instance : IsScalarTower T U R := IsScalarTower.of_algebraMap_eq' rfl
local notation "xt" => actualRRFrozenPacketAmbientDerivativeInput
  C hregular hdim hSmooth w P A hConnected p hp j i a r W hW hWG hRange hqW
local notation "Ψ" => actualSectionDifferentialEquiv
  C w.embedding i a r k b h hSmooth qB W hW hRange

/-- The original conormal generator with the genuine ambient differential,
sent back through the original section receiver. It is NOT defined through
Ψ⁻¹ or chosen to have a prescribed derivative. -/
def actualRRNormalizedFrozenConormalSectionStalk : R ⊗[U] Γ(L,W) :=
  (originalRRSectionScalarNestedReceiver
    C w.embedding i a r k b h W hW hRange R).symm
      ((originalRRNormalizedGeneratorWedge C w.embedding i f g k b h).baseChange R xt)

/-- Exact application: the original normalized map sends the actual ordered
conormal/lift wedge to the derivative of the SAME frozen Green equation. -/
theorem actualRRNormalizedFrozenConormalSectionStalk_D :
    (Ψ).toLinearMap.baseChange R
      (actualRRNormalizedFrozenConormalSectionStalk
        C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
          W hW hWG hRange hqW) =
      (1:R) ⊗ₜ[U] KaehlerDifferential.D ℂ U tW := by
  rw [actualRRNormalizedFrozenConormalSectionStalk,
    originalRRSectionDifferential_scalar_generatorWedge]
  exact actualRRFrozenPacketAmbientDerivativeInput_projection
    C hregular hdim hSmooth w P A hConnected p hp j i a r W hW hWG hRange hqW

/-- Equality with the SAME differential section used in the genuine frozen
residue packet follows from injectivity of the original Ψ, not from a trace
normalization or a new choice of a canonical differential. -/
theorem actualRRNormalizedFrozenConormalSectionStalk_eq_frozen :
    actualRRNormalizedFrozenConormalSectionStalk
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW =
      (1:R) ⊗ₜ[U] (Ψ).symm (KaehlerDifferential.D ℂ U tW) := by
  apply ((Ψ).baseChange U R _ _).injective
  rw [actualRRNormalizedFrozenConormalSectionStalk_D,
    LinearEquiv.baseChange_tmul, LinearEquiv.apply_symm_apply]

local instance : Algebra R ℂ := (Scheme.stalkClosedPointTo (q[j]).val).hom.toAlgebra
local instance : Algebra U ℂ :=
  ((Scheme.stalkClosedPointTo (q[j]).val).hom.comp (γ).hom).toAlgebra
local instance : IsScalarTower U R ℂ := IsScalarTower.of_algebraMap_eq' rfl

/-- Canonical residue-field specialization of the original conormal/lift
class. The scalar is the actual rational point's stalkClosedPointTo, not an
independent evaluation. No inverse Ψ occurs in this definition. -/
def actualRRNormalizedFrozenConormalPointCoordinate : ℂ ⊗[U] Γ(L,W) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange U R ℂ ℂ Γ(L,W)
    ((1:ℂ) ⊗ₜ[R] actualRRNormalizedFrozenConormalSectionStalk
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW)

/-- The SAME frozen differential section is the actual point specialization
of the original conormal generator. The equality is derived, not stipulated. -/
theorem actualRRNormalizedFrozenConormalPointCoordinate_eq_frozen :
    actualRRNormalizedFrozenConormalPointCoordinate
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW =
      (1:ℂ) ⊗ₜ[U] (Ψ).symm (KaehlerDifferential.D ℂ U tW) := by
  rw [actualRRNormalizedFrozenConormalPointCoordinate,
    actualRRNormalizedFrozenConormalSectionStalk_eq_frozen
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h qB
        W hW hWG hRange hqW,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul]

/-- The actual geometric omegaAdj point fibre of the original conormal/lift
class, through the canonical affine section/pullback comparison. Its
construction is independent of Ψ and of the chosen canonical divisor. -/
def actualRRNormalizedFrozenConormalPoint :
    GeometricComplexPointFibre L (q[j]).val :=
  (originalRRAdjunctionPointSectionEquiv C w.embedding i a r k b h
    W hW hRange (q[j]).val hqW).symm
      (actualRRNormalizedFrozenConormalPointCoordinate
        C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
          W hW hWG hRange hqW)

/-- Literal point-fibre identification with the SAME frozen Green differential
section, now on the original geometric carrier rather than an abstract line. -/
theorem actualRRNormalizedFrozenConormalPoint_eq_frozen_section :
    actualRRNormalizedFrozenConormalPoint
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW =
      geometricComplexPointSection L (q[j]).val W hqW
        ((Ψ).symm (KaehlerDifferential.D ℂ U tW)) := by
  apply (originalRRAdjunctionPointSectionEquiv C w.embedding i a r k b h
    W hW hRange (q[j]).val hqW).injective
  rw [actualRRNormalizedFrozenConormalPoint, LinearEquiv.apply_symm_apply,
    actualRRNormalizedFrozenConormalPointCoordinate_eq_frozen
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h qB
        W hW hWG hRange hqW,
    originalRRAdjunctionPointSectionEquiv_section_tmul]

variable (N : C.X.Modules) (eOmega : N ≅ omegaAdj C)
local notation "PBω" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "eωpt" => ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
  ((Scheme.Modules.pullback (q[j]).val).mapIso ((PBω).mapIso eOmega))).toLinearEquiv

/-- The SAME conormal class in a chosen genuine canonical presentation.
Only its given sheaf isomorphism is used; no metric or trace property is
assumed here. -/
def actualRRNormalizedFrozenCanonicalPoint :
    GeometricComplexPointFibre ((PBω).obj N) (q[j]).val :=
  (eωpt).symm (actualRRNormalizedFrozenConormalPoint
    C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
      W hW hWG hRange hqW)

/-- The exact eOmega identification carries the original conormal/lift
class to the SAME dfG section used to define the frozen canonical fibre. -/
theorem actualRRNormalizedFrozenCanonicalPoint_eq_frozen_section :
    actualRRNormalizedFrozenCanonicalPoint
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW N eOmega =
      geometricComplexPointSection ((PBω).obj N) (q[j]).val W hqW
        (((PBω).mapIso eOmega).inv.app W
          ((Ψ).symm (KaehlerDifferential.D ℂ U tW))) := by
  change (originalRROmegaPointFibreEquiv C w.embedding N eOmega (q[j]).val).symm
    (actualRRNormalizedFrozenConormalPoint
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW) = _
  rw [actualRRNormalizedFrozenConormalPoint_eq_frozen_section
    C hregular hdim hSmooth w P A hConnected p hp j i a r k b h qB
      W hW hWG hRange hqW,
    originalRROmegaPointFibreEquiv_symm_section]

variable (omega_rel : (greenResidueLines% actualRRDivisor) C₀)
  (eCanonical : (greenResidueLines% actualRRDivisorSheaf)
    C₀ hregular hdim omega_rel ≅ omegaAdj C)
local notation "Nω" => (greenResidueLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "Sω" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier

/-- The original conormal/lift point class, tensored with the inverse of the
SAME original Green ideal frame and returned to the original S6 carrier.
Neither the point trace nor the existing frozen residue vector defines it. -/
def actualRRNormalizedFrozenResiduePoint :
    GeometricComplexPointFibre (complexLine C₀ w.embedding Sω) (q[j]).val :=
  actualRRHorizontalDirectGreenResidueVector C hregular hdim hSmooth w P A hConnected
    p hp omega_rel eCanonical (q[j])
    (actualRRNormalizedFrozenCanonicalPoint
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW Nω eCanonical)

/-- Final local geometric receiver: this particular original conormal/lift
class is the SAME genuine dfG/fG vector whose Green norm is already fixed. -/
theorem actualRRNormalizedFrozenResiduePoint_eq_frozen :
    actualRRNormalizedFrozenResiduePoint
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW omega_rel eCanonical =
      actualRRHorizontalFrozenEquationResidueVector C hregular hdim hSmooth
        w P A hConnected p hp omega_rel eCanonical j i a r k b h qB
          W hW hWG hRange hqW := by
  unfold actualRRNormalizedFrozenResiduePoint actualRRHorizontalFrozenEquationResidueVector
  congr 1
  simpa only [actualRRCanonicalFrozenGreenDifferentialFibre,
    actualRRCanonicalDifferentialSection] using
    actualRRNormalizedFrozenCanonicalPoint_eq_frozen_section
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h qB
        W hW hWG hRange hqW Nω eCanonical

end ArithCoh.Faltings.RiemannRochConstruction
