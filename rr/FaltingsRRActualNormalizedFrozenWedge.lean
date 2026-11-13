import FaltingsRRActualNormalizedFrozenDifferential
import FaltingsRRActualFrozenComplexWedge
import FaltingsRRActualFrozenPacketConormalDerivative

/-! PRIVATE UNCOMPILED SOURCE. The original normalized conormal/lift class
is compared with the SAME point-chart equation determinant. Original normal
functional, projective chart orientation, and the inverse Green ideal frame
are retained. This is a geometric wedge identity, not a trace normalization.
The original atlas-section receiver is a named unfinished dependency. -/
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


local notation "B" => (Pσ).presheaf.stalk (iσ xj)
local notation "εR" => Scheme.stalkClosedPointTo (q[j]).val
local notation "εB" => Scheme.stalkClosedPointTo ((q[j]).val ≫ iσ)
local notation "β" => ((iσ).stalkMap xj).hom
local instance : Algebra B R := (β).toAlgebra
local instance : Algebra R ℂ := (εR).hom.toAlgebra
local instance : Algebra B ℂ := (εB).hom.toAlgebra
local instance : Algebra U ℂ := ((εR).hom.comp (γ).hom).toAlgebra
local instance : Algebra T ℂ := ((εR).hom.comp ((γ).hom.comp (α).hom)).toAlgebra
local instance : IsScalarTower T R ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : IsScalarTower U R ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : IsScalarTower T U ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
local instance : IsScalarTower B R ℂ := by
  apply IsScalarTower.of_algebraMap_eq
  intro z
  exact ConcreteCategory.congr_hom (Scheme.stalkClosedPointTo_comp (q[j]).val iσ) z
local instance : Algebra ℂ B :=
  actualRRFrozenAmbientComplexAlgebra C hregular hdim w p hp j
local notation "Ω" => KaehlerDifferential ℂ B
local notation "NM" => nestedAmbientModule C w.embedding i f g
local notation "NC" => nestedConormalModule C w.embedding i f g
local notation "NJ" => nestedAdjunctionModule C w.embedding i f g
local notation "hk" => actualRRFrozenPacketAtlas_mem
  C hregular hdim w p hp j i a r k b h W hRange hqW
local notation "fv" => actualRRFrozenOriginalStalkEquationsAt
  C hregular hdim w p hp j k hk
local notation "tv" => actualRRFrozenGreenAmbientStalkLift
  C hregular hdim hSmooth w P A hConnected p hp j W hWG hqW
local notation "lv" => actualRRFrozenPointLinearFamily C hregular hdim w p hp j
local notation "Mdet" => actualRRFrozenPointEquationMatrixAt
  C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW
local notation "dc" => actualRRFrozenComplexAmbientDifferential C hregular hdim w p hp j

/-- The actual nested ambient stalk comparison, with its complex scalar
structure transported along the already proved equality of original actions. -/
def actualRRNormalizedFrozenAmbientStalkEquiv : R ⊗[T] NM ≃ₗ[R] R ⊗[B] Ω := by
  rw [← actualRRFrozenPacketAmbientComplexAlgebra_eq_point
    C hregular hdim w p hp j i a r W hRange hqW]
  exact actualRRFrozenPacketNestedAmbientStalkEquiv
    C hregular hdim w p hp j i a r W hW hRange hqW

/-- Original ambient differential fibre at the same complex point. -/
def actualRRNormalizedFrozenAmbientPointEquiv : ℂ ⊗[T] NM ≃ₗ[ℂ] ℂ ⊗[B] Ω :=
  (TensorProduct.AlgebraTensorModule.cancelBaseChange T R ℂ ℂ NM).symm.trans
    (((actualRRNormalizedFrozenAmbientStalkEquiv
      C hregular hdim w p hp j i a r W hW hRange hqW).baseChange R ℂ _ _).trans
      (TensorProduct.AlgebraTensorModule.cancelBaseChange B R ℂ ℂ Ω))

local notation "ep" => actualRRNormalizedFrozenAmbientPointEquiv
  C hregular hdim w p hp j i a r W hW hRange hqW
local notation "xr" => actualRRFrozenPacketAmbientDerivativeInput
  C hregular hdim hSmooth w P A hConnected p hp j i a r W hW hWG hRange hqW

/-- Actual point specialization of the genuine ambient Green lift. -/
def actualRRNormalizedFrozenAmbientPointInput : ℂ ⊗[T] NM :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange T R ℂ ℂ NM ((1:ℂ) ⊗ₜ[R] xr)
local notation "xp" => actualRRNormalizedFrozenAmbientPointInput
  C hregular hdim hSmooth w P A hConnected p hp j i a r W hW hWG hRange hqW

theorem actualRRNormalizedFrozenAmbientPointInput_readback : ep xp = dc tv := by
  simp only [actualRRNormalizedFrozenAmbientPointEquiv,
    actualRRNormalizedFrozenAmbientPointInput,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.baseChange_tmul]
  have hx : actualRRNormalizedFrozenAmbientStalkEquiv
      C hregular hdim w p hp j i a r W hW hRange hqW xr =
      (1:R) ⊗ₜ[B] KaehlerDifferential.D ℂ B tv := by
    rw [← actualRRFrozenPacketAmbientComplexAlgebra_eq_point
      C hregular hdim w p hp j i a r W hRange hqW]
    exact LinearEquiv.apply_symm_apply _ _
  rw [hx,TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,one_smul]
  rfl

/-- The old slots are the SAME atlas-k original equations. This theorem
uses the explicit original tilde/ideal section receiver, never a new basis. -/
theorem actualRRNormalizedFrozenAmbientPointEquiv_equation_basis
    (v : Fin C.codimension) :
    ep ((nestedCotangentInjection C w.embedding i f g).baseChange ℂ
      ((nestedEquationBasis C w.embedding i f g k b h).baseChange ℂ v)) = dc (fv v) := by
  rw [Module.Basis.baseChange_apply,LinearMap.baseChange_tmul]
  change ep (TensorProduct.AlgebraTensorModule.cancelBaseChange T R ℂ ℂ NM
    ((1:ℂ) ⊗ₜ[R] ((1:R) ⊗ₜ[T]
      nestedCotangentInjection C w.embedding i f g
        (nestedEquationBasis C w.embedding i f g k b h v)))) = _
  simp only [actualRRNormalizedFrozenAmbientPointEquiv,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.baseChange_tmul]
  have hv : actualRRNormalizedFrozenAmbientStalkEquiv
      C hregular hdim w p hp j i a r W hW hRange hqW
      ((1:R) ⊗ₜ[T] nestedCotangentInjection C w.embedding i f g
        (nestedEquationBasis C w.embedding i f g k b h v)) =
      (1:R) ⊗ₜ[B] KaehlerDifferential.D ℂ B (fv v) := by
    rw [← actualRRFrozenPacketAmbientComplexAlgebra_eq_point
      C hregular hdim w p hp j i a r W hRange hqW]
    exact actualRRFrozenPacketNestedAmbientStalkEquiv_equation_basis
      C hregular hdim w p hp j i a r W hW hRange hqW k b h v
  rw [hv,TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,one_smul]
  rfl

/-- Ordered original conormal-plus-Green-lift wedge, with SAME detA. -/
theorem actualRRNormalizedFrozenAmbientPoint_wedge :
    exteriorPower.map (C.codimension+1) (ep).toLinearMap
      (conormalWedgeMap ((nestedCotangentInjection C w.embedding i f g).baseChange ℂ)
        ((nestedEquationBasis C w.embedding i f g k b h).baseChange ℂ) xp) =
      (εB).hom (Mdet).det • exteriorPower.ιMulti ℂ (C.codimension+1) (fun v => dc (lv v)) := by
  change exteriorPower.map (C.codimension+1) (ep).toLinearMap
    (exteriorPower.ιMulti ℂ (C.codimension+1) (Fin.snoc _ xp)) = _
  rw [exteriorPower.map_apply_ιMulti]
  have hs : (fun v => ep (Fin.snoc
      (fun a => (nestedCotangentInjection C w.embedding i f g).baseChange ℂ
        ((nestedEquationBasis C w.embedding i f g k b h).baseChange ℂ a)) xp v)) =
      Fin.snoc (fun v => dc (fv v)) (dc tv) := by
    funext v
    refine Fin.lastCases ?_ (fun a => ?_) v
    · simp only [Fin.snoc_last,actualRRNormalizedFrozenAmbientPointInput_readback]
    · simp only [Fin.snoc_castSucc,actualRRNormalizedFrozenAmbientPointEquiv_equation_basis]
  rw [show (ep).toLinearMap ∘ Fin.snoc _ xp = _ from hs]
  exact actualRRFrozenComplexAmbientDifferential_snoc_wedge
    C hregular hdim hSmooth w P A hConnected p hp j k hk W hWG hqW hW


local macro "frozenExteriorEquiv%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Archimedean.ComplexFibreNestedAdjunctionReceiver
    `ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver.exteriorEquiv)
local notation "DN" => Module.Dual T (⋀[T]^C.codimension NC)
local notation "ng" => originalRRNormalGenerator C w.embedding i f g k b h
local notation "epTop" => (frozenExteriorEquiv%) (C.codimension+1) ep

/-- Canonical coordinate of the ORIGINAL adjunction point carrier. The
normal functional is retained by scalar extension, and only the original
ambient module and its canonical exterior comparison are transported. -/
def actualRRNormalizedFrozenTensorCoordinate :
    (ℂ ⊗[T] NJ) ≃ₗ[ℂ]
      ((ℂ ⊗[T] DN) ⊗[ℂ] (⋀[ℂ]^(C.codimension+1) (ℂ ⊗[B] Ω))) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange T ℂ DN
    (⋀[T]^C.dimension NM)).trans
      (TensorProduct.congr (LinearEquiv.refl ℂ _)
        ((topExteriorScalarExtension (S := ℂ) (nestedAmbientBasis C w.embedding i f g)).trans
          ((exteriorDegreeEquiv (R := ℂ) C.codimension_add_one).symm.trans epTop)))
local notation "J" => actualRRNormalizedFrozenTensorCoordinate
  C hregular hdim w p hp j i a r W hW hRange hqW

/-- Literal original normal functional tensored with the SAME ordered point
linear-equation top wedge. No trace is used to select this vector. -/
def actualRRNormalizedFrozenPointChartClass : ℂ ⊗[T] NJ :=
  (J).symm (((1:ℂ) ⊗ₜ[T] ng) ⊗ₜ[ℂ]
    exteriorPower.ιMulti ℂ (C.codimension+1) (fun v => dc (lv v)))

private theorem normalizedFrozenTensorCoordinate_generator
    (x : ℂ ⊗[T] NM) :
    J ((originalRRNormalizedGeneratorWedge C w.embedding i f g k b h).baseChange ℂ x) =
      ((1:ℂ) ⊗ₜ[T] ng) ⊗ₜ[ℂ]
        exteriorPower.map (C.codimension+1) (ep).toLinearMap
          (conormalWedgeMap ((nestedCotangentInjection C w.embedding i f g).baseChange ℂ)
            ((nestedEquationBasis C w.embedding i f g k b h).baseChange ℂ) x) := by
  let Rhs : (ℂ ⊗[T] NM) →ₗ[ℂ]
      ((ℂ ⊗[T] DN) ⊗[ℂ] (⋀[ℂ]^(C.codimension+1) (ℂ ⊗[B] Ω))) :=
    (TensorProduct.mk ℂ _ _ ((1:ℂ) ⊗ₜ[T] ng)).comp
      ((exteriorPower.map (C.codimension+1) (ep).toLinearMap).comp
        (conormalWedgeMap ((nestedCotangentInjection C w.embedding i f g).baseChange ℂ)
          ((nestedEquationBasis C w.embedding i f g k b h).baseChange ℂ)))
  change _ = Rhs x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul z x =>
    have hOne : J ((originalRRNormalizedGeneratorWedge C w.embedding i f g k b h).baseChange ℂ
        ((1:ℂ) ⊗ₜ[T] x)) = Rhs ((1:ℂ) ⊗ₜ[T] x) := by
      rw [LinearMap.baseChange_tmul,originalRRNormalizedGeneratorWedge_apply]
      change ((1:ℂ) ⊗ₜ[T] ng) ⊗ₜ[ℂ]
        epTop ((exteriorDegreeEquiv (R := ℂ) C.codimension_add_one).symm
          (topExteriorScalarExtension (S := ℂ) (nestedAmbientBasis C w.embedding i f g)
            ((1:ℂ) ⊗ₜ[T] nestedAmbientDegreeEquiv C w.embedding i f g
              (exteriorPower.ιMulti T (C.codimension+1)
                (Fin.snoc (fun v => nestedCotangentInjection C w.embedding i f g
                  (nestedEquationBasis C w.embedding i f g k b h v)) x))))) = _
      have hw : topExteriorScalarExtension (S := ℂ) (nestedAmbientBasis C w.embedding i f g)
          ((1:ℂ) ⊗ₜ[T] nestedAmbientDegreeEquiv C w.embedding i f g
            (exteriorPower.ιMulti T (C.codimension+1)
              (Fin.snoc (fun v => nestedCotangentInjection C w.embedding i f g
                (nestedEquationBasis C w.embedding i f g k b h v)) x))) =
          exteriorDegreeEquiv (R := ℂ) C.codimension_add_one
            (conormalWedgeMap ((nestedCotangentInjection C w.embedding i f g).baseChange ℂ)
              ((nestedEquationBasis C w.embedding i f g k b h).baseChange ℂ)
                ((1:ℂ) ⊗ₜ[T] x)) := by
        simp only [nestedAmbientDegreeEquiv_wedge,topExteriorScalarExtension_tmul_wedge,
          one_smul,conormalWedgeMap,exteriorDegreeEquiv_wedge]
        apply congrArg (exteriorPower.ιMulti ℂ C.dimension)
        funext v
        have hs : (fun a : Fin (C.codimension+1) =>
            (1:ℂ) ⊗ₜ[T] Fin.snoc (fun v => nestedCotangentInjection C w.embedding i f g
              (nestedEquationBasis C w.embedding i f g k b h v)) x a) =
            Fin.snoc (fun v => (nestedCotangentInjection C w.embedding i f g).baseChange ℂ
              ((nestedEquationBasis C w.embedding i f g k b h).baseChange ℂ v))
              ((1:ℂ) ⊗ₜ[T] x) := by
          funext a
          refine Fin.lastCases ?_ (fun v => ?_) a <;>
            simp only [Fin.snoc_last,Fin.snoc_castSucc,
              LinearMap.baseChange_tmul,Module.Basis.baseChange_apply]
        exact congrFun hs (Fin.cast C.codimension_add_one.symm v)
      rw [hw,LinearEquiv.symm_apply_apply]
      rfl
    have hz : z ⊗ₜ[T] x = z • ((1:ℂ) ⊗ₜ[T] x) := by
      simp only [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [hz,map_smul,map_smul,map_smul,hOne]

/-- The actual normalized conormal insertion equals SAME detA times the
original normal/point-chart wedge class, BEFORE any trace evaluation. -/
theorem actualRRNormalizedFrozenGenerator_eq_det_pointChart :
    (originalRRNormalizedGeneratorWedge C w.embedding i f g k b h).baseChange ℂ xp =
      (εB).hom (Mdet).det • actualRRNormalizedFrozenPointChartClass
        C hregular hdim w p hp j i a r k b h W hW hRange hqW := by
  apply (J).injective
  rw [normalizedFrozenTensorCoordinate_generator,
    actualRRNormalizedFrozenAmbientPoint_wedge,map_smul,
    actualRRNormalizedFrozenPointChartClass,LinearEquiv.apply_symm_apply,
    TensorProduct.tmul_smul]

/-- The class above is returned to the SAME original geometric omegaAdj
point by the existing affine section receiver, not by choosing its trace. -/
def actualRRNormalizedFrozenPointChartConormalPoint :
    GeometricComplexPointFibre L (q[j]).val :=
  (originalRRAdjunctionPointSectionEquiv C w.embedding i a r k b h
    W hW hRange (q[j]).val hqW).symm
      ((originalRRSectionScalarNestedReceiver C w.embedding i a r k b h
        W hW hRange ℂ).symm
          (actualRRNormalizedFrozenPointChartClass
            C hregular hdim w p hp j i a r k b h W hW hRange hqW))

private theorem normalizedFrozenSectionReceiver_specialization
    (z : R ⊗[U] Γ(L,W)) :
    originalRRSectionScalarNestedReceiver C w.embedding i a r k b h W hW hRange ℂ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange U R ℂ ℂ Γ(L,W)
        ((1:ℂ) ⊗ₜ[R] z)) =
    TensorProduct.AlgebraTensorModule.cancelBaseChange T R ℂ ℂ NJ
      ((1:ℂ) ⊗ₜ[R]
        originalRRSectionScalarNestedReceiver C w.embedding i a r k b h W hW hRange R z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.tmul_zero,map_zero]
  | add x y hx hy => simp only [TensorProduct.tmul_add,map_add,hx,hy]
  | tmul s z =>
    simp only [originalRRSectionScalarNestedReceiver,LinearEquiv.trans_apply,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
      LinearEquiv.baseChange_tmul,map_smul,TensorProduct.tmul_smul,
      TensorProduct.smul_tmul',one_smul]

private theorem normalizedFrozenPointCoordinate_source :
    originalRRSectionScalarNestedReceiver C w.embedding i a r k b h W hW hRange ℂ
      (actualRRNormalizedFrozenConormalPointCoordinate
        C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
          W hW hWG hRange hqW) =
    (originalRRNormalizedGeneratorWedge C w.embedding i f g k b h).baseChange ℂ xp := by
  rw [actualRRNormalizedFrozenConormalPointCoordinate,
    normalizedFrozenSectionReceiver_specialization,
    actualRRNormalizedFrozenConormalSectionStalk,LinearEquiv.apply_symm_apply]
  change TensorProduct.AlgebraTensorModule.cancelBaseChange T R ℂ ℂ NJ
    ((1:ℂ) ⊗ₜ[R]
      (originalRRNormalizedGeneratorWedge C w.embedding i f g k b h).baseChange R xr) =
    (originalRRNormalizedGeneratorWedge C w.embedding i f g k b h).baseChange ℂ
      (TensorProduct.AlgebraTensorModule.cancelBaseChange T R ℂ ℂ NM ((1:ℂ) ⊗ₜ[R] xr))
  induction xr using TensorProduct.induction_on with
  | zero => simp only [map_zero,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add,TensorProduct.tmul_add,hx,hy]
  | tmul z x => simp only [LinearMap.baseChange_tmul,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,map_smul]

/-- Literal original omegaAdj point equality, retaining SAME detA. -/
theorem actualRRNormalizedFrozenConormalPoint_eq_det_pointChart :
    actualRRNormalizedFrozenConormalPoint
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW =
    (εB).hom (Mdet).det • actualRRNormalizedFrozenPointChartConormalPoint
      C hregular hdim w p hp j i a r k b h W hW hRange hqW := by
  apply (originalRRAdjunctionPointSectionEquiv C w.embedding i a r k b h
    W hW hRange (q[j]).val hqW).injective
  apply (originalRRSectionScalarNestedReceiver C w.embedding i a r k b h
    W hW hRange ℂ).injective
  simp only [actualRRNormalizedFrozenConormalPoint,
    actualRRNormalizedFrozenPointChartConormalPoint,map_smul,
    LinearEquiv.apply_symm_apply]
  rw [normalizedFrozenPointCoordinate_source,
    actualRRNormalizedFrozenGenerator_eq_det_pointChart]


variable (omega_rel : (greenResidueLines% actualRRDivisor) C₀)
  (eCanonical : (greenResidueLines% actualRRDivisorSheaf)
    C₀ hregular hdim omega_rel ≅ omegaAdj C)
local notation "Nω" => (greenResidueLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "Sω" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier

/-- The original ordered normal/point-chart top-wedge class, through the
SAME given canonical presentation and SAME inverse Green ideal frame, in
the ORIGINAL S6 point carrier. No point trace defines this vector. -/
def actualRRNormalizedFrozenPointChartResiduePoint :
    GeometricComplexPointFibre (complexLine C₀ w.embedding Sω) (q[j]).val :=
  actualRRHorizontalDirectGreenResidueVector C hregular hdim hSmooth w P A hConnected
    p hp omega_rel eCanonical (q[j])
    ((originalRROmegaPointFibreEquiv C w.embedding Nω eCanonical (q[j]).val).symm
      (actualRRNormalizedFrozenPointChartConormalPoint
        C hregular hdim w p hp j i a r k b h W hW hRange hqW))

/-- Actual dfG/fG vector equals SAME equation determinant times the original
ordered conormal-dual/ambient-point-wedge/inverse-Green vector. This is an
identity on the ORIGINAL S6 fibre, with no supplied residue scalar. -/
theorem actualRRNormalizedFrozenResiduePoint_eq_det_pointChart :
    actualRRNormalizedFrozenResiduePoint
      C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
        W hW hWG hRange hqW omega_rel eCanonical =
      (εB).hom (Mdet).det • actualRRNormalizedFrozenPointChartResiduePoint
        C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
          W hW hRange hqW omega_rel eCanonical := by
  unfold actualRRNormalizedFrozenResiduePoint actualRRNormalizedFrozenCanonicalPoint
  rw [actualRRNormalizedFrozenConormalPoint_eq_det_pointChart]
  simp only [actualRRNormalizedFrozenPointChartResiduePoint,
    actualRRHorizontalDirectGreenResidueVector,actualRRCanonicalGreenTensorVector,
    originalRROmegaPointFibreEquiv,map_smul,TensorProduct.smul_tmul']

/-- The same equality for the already defined frozen Green representative.
The determinant and frame come from actual equations, not from trace. -/
theorem actualRRHorizontalFrozenEquationResidueVector_eq_det_pointChart :
    actualRRHorizontalFrozenEquationResidueVector C hregular hdim hSmooth
      w P A hConnected p hp omega_rel eCanonical j i a r k b h qB
        W hW hWG hRange hqW =
      (εB).hom (Mdet).det • actualRRNormalizedFrozenPointChartResiduePoint
        C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
          W hW hRange hqW omega_rel eCanonical := by
  rw [← actualRRNormalizedFrozenResiduePoint_eq_frozen
    C hregular hdim hSmooth w P A hConnected p hp j i a r k b h qB
      W hW hWG hRange hqW omega_rel eCanonical]
  exact actualRRNormalizedFrozenResiduePoint_eq_det_pointChart
    C hregular hdim hSmooth w P A hConnected p hp j i a r k b h
      W hW hWG hRange hqW omega_rel eCanonical

end ArithCoh.Faltings.RiemannRochConstruction
