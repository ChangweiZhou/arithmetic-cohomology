import FaltingsRRActualFrozenPacketAmbientKaehler
import FaltingsRRActualFrozenPointDifferential
import RequestProject.Archimedean.CommonAdjunctionAnalyticRefinement
import RequestProject.Archimedean.ComplexFibreEmbeddingCoordinates

/-! SOURCE ONLY / UNCOMPILED. The scalar maps below are the SAME common-open
section map and actual germs. They identify the packet and point-chart complex
actions with the structural germ, then retain the polynomial/curve square. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean
open scoped Classical TensorProduct

local macro "packetLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "packetOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem packetConstant_germ {X : Scheme}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens) (x : X) (hx : x ∈ U) :
    affineSectionScalarMap s U ≫ X.presheaf.germ U x hx =
      affineSectionScalarMap s ⊤ ≫ X.presheaf.Γgerm x := by
  rw [← affineSectionScalarMap_restrict s (show U ≤ ⊤ from le_top), Category.assoc]
  exact congrArg (fun u => affineSectionScalarMap s ⊤ ≫ u)
    (X.presheaf.germ_res (homOfLE (show U ≤ ⊤ from le_top)) x hx)

private theorem packetPolynomialConstant
    {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (i : Fin (C.dimension+1)) (y : complexProjectiveAmbient C σ)
    (hy : y ∈ complexProjectiveAmbientChartOpen C σ i) (c : ℂ) :
    (complexProjectiveAmbient C σ).presheaf.germ
        (complexProjectiveAmbientChartOpen C σ i) y hy
        (complexProjectiveAmbientPolynomialAlgEquiv C σ i (MvPolynomial.C c)) =
      ((affineSectionScalarMap
        (CategoryTheory.Limits.pullback.snd
          (ArithCoh.Projective.structureMap (𝓞 K) C.dimension)
          (complexArithmeticBaseMap K σ)) ⊤) ≫
        (complexProjectiveAmbient C σ).presheaf.Γgerm y) c := by
  letI := complexFibreChartComplexAlgebra σ
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)
  letI : Algebra ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) :=
    affineSectionAlgebra
      (CategoryTheory.Limits.pullback.snd
        (ArithCoh.Projective.structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) _
  rw [show complexProjectiveAmbientPolynomialAlgEquiv C σ i (MvPolynomial.C c) =
    algebraMap ℂ Γ(complexProjectiveAmbient C σ,
      complexProjectiveAmbientChartOpen C σ i) c from
        (complexProjectiveAmbientPolynomialAlgEquiv C σ i).commutes c]
  exact ConcreteCategory.congr_hom
    (packetConstant_germ
      (CategoryTheory.Limits.pullback.snd
        (ArithCoh.Projective.structureMap (𝓞 K) C.dimension)
        (complexArithmeticBaseMap K σ)) _ y hy) c

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
variable (p : (packetLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve))
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (packetLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (packetLines% actualRRPrimeClosure_isIntegral) C₀ p
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((packetLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (packetOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "Xσ" => complexFibre C₀ w.embedding
local notation "Pσ" => complexProjectiveAmbient C₀ w.embedding
local notation "iσ" => complexFibreProjectiveEmbedding C₀ w.embedding
local notation "xj" => (qj).val (IsLocalRing.closedPoint (CommRingCat.of ℂ))
local notation "yj" => iσ xj
local notation "B" => (Pσ).presheaf.stalk yj
local notation "Poly" => MvPolynomial (Fin C.dimension) ℂ

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
variable (i : Fin (C.dimension + 1)) (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
  (r : principalRing C w.embedding i a)
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hW : IsAffineOpen W)
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
  (hqW : Set.range (((packetOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j)).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local notation "U" => complexProjectiveAmbientChartOpen C₀ w.embedding i
local notation "hU" => complexProjectiveAmbientChart_isAffine C₀ w.embedding i
local notation "ePoly" => complexProjectiveAmbientPolynomialAlgEquiv C₀ w.embedding i

local notation "hmem" => actualRRFrozenPacketAmbientChart_mem
  C hregular hdim w p hp j i a r W hRange hqW
local notation "G" => Γ(Xσ,W)
local notation "R₀" => chartRing C₀ w.embedding i
local notation "S₀" => principalRing C w.embedding i a
local notation "T" => localizedRing C w.embedding i a r
local notation "A₀" => (Xσ).presheaf.stalk xj
local notation "f" => principalRestriction C w.embedding i a
local notation "g" => localizationMap C w.embedding i a r
local notation "u" => refinedChartMap C₀ w.embedding i (f ≫ g)
open ArithCoh.Archimedean.CommonAdjunctionAnalyticRefinement
local notation "α" => commonRefinementRingMap u W hW hRange
local notation "λW" => (Xσ).presheaf.germ W xj (hqW ⟨_,rfl⟩)
local notation "β" => ((iσ).stalkMap xj).hom
local notation "ρ" => actualRRFrozenPacketAmbientPolynomialScalar
  C hregular hdim w p hp j i a r W hRange hqW
local notation "π" => (complexFibreCoordinatePolynomialMap C₀ w.embedding i).toRingHom
local notation "ambientBase" => CategoryTheory.Limits.pullback.snd
  (ArithCoh.Projective.structureMap (𝓞 K) C.dimension)
  (complexArithmeticBaseMap K w.embedding)

/-- Original structural complex action at the actual ambient point. -/
def actualRRFrozenAmbientStructuralComplexAlgebra : Algebra ℂ B :=
  ((affineSectionScalarMap ambientBase ⊤ ≫ (Pσ).presheaf.Γgerm yj).hom).toAlgebra

/-- Eta's chart and the ambient structural germ have exactly the same action. -/
theorem actualRRFrozenPacketAmbientComplexAlgebra_eq_structural :
    actualRRFrozenPacketAmbientComplexAlgebra
      C hregular hdim w p hp j i a r W hRange hqW =
    actualRRFrozenAmbientStructuralComplexAlgebra C hregular hdim w p hp j := by
  apply algebra_ext
  intro c
  exact packetPolynomialConstant C₀ w.embedding i yj hmem c

attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := w.embedding.toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E

local macro "packetPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))

/-- The point-resolution chart has the SAME structural action. This only
reads its original polynomial isomorphism and germ on constants. -/
theorem actualRRFrozenAmbientComplexAlgebra_eq_structural :
    actualRRFrozenAmbientComplexAlgebra C hregular hdim w p hp j =
    actualRRFrozenAmbientStructuralComplexAlgebra C hregular hdim w p hp j := by
  apply algebra_ext
  intro c
  let z := actualRRFrozenOriginalPointIndex C hregular hdim w p hp j
  have hc := packetPolynomialConstant C₀ w.embedding
    ((packetPoint% originalPointChart) C E w.embedding z)
    ((packetPoint% originalAmbientPoint) C E w.embedding z
      (IsLocalRing.closedPoint (CommRingCat.of ℂ)))
    ((packetPoint% originalPointAmbient_mem_chart) C E w.embedding z) c
  simpa only [actualRRFrozenAmbientComplexAlgebra,
    actualRRFrozenPointChartStalkMap, actualRRFrozenAmbientStructuralComplexAlgebra,
    packetPoint% originalPointStalkScalar, packetPoint% originalPointAmbientStalk,
    packetPoint% originalAmbientPoint, packetPoint% originalPoint,
    ← actualRRFrozenOriginalPointIndex_point C hregular hdim w p hp j,
    RingHom.algebraMap_toAlgebra, RingHom.comp_apply, CommRingCat.hom_comp,
    Scheme.Hom.comp_apply, z] using hc

/-- The exact action equality consumed by the point-differential determinant. -/
theorem actualRRFrozenPacketAmbientComplexAlgebra_eq_point :
    actualRRFrozenPacketAmbientComplexAlgebra
      C hregular hdim w p hp j i a r W hRange hqW =
    actualRRFrozenAmbientComplexAlgebra C hregular hdim w p hp j :=
  (actualRRFrozenPacketAmbientComplexAlgebra_eq_structural
    C hregular hdim w p hp j i a r W hRange hqW).trans
      (actualRRFrozenAmbientComplexAlgebra_eq_structural
        C hregular hdim w p hp j).symm

/-- The exact scalar map used by sectionExtensionIso, then the actual germ. -/
def actualRRFrozenPacketCurveStalkScalar : T →+* A₀ := (λW).hom.comp (α).hom

def actualRRFrozenPacketCurveStalkAlgebra : Algebra T A₀ :=
  (actualRRFrozenPacketCurveStalkScalar
    C hregular hdim w p hp j i a r W hW hRange hqW).toAlgebra

/-- The curve complex action comes from the SAME common-open section algebra. -/
def actualRRFrozenPacketCurveComplexAlgebra : Algebra ℂ A₀ :=
  ((λW).hom.comp (affineSectionScalarMap (complexFibreMap C₀ w.embedding) W).hom).toAlgebra

/-- The packet already lies in its original curve chart. -/
theorem actualRRFrozenPacketCurveChart_le : W ≤ complexFibreCurveChartOpen C₀ w.embedding i := by
  intro x hx
  obtain ⟨z,hz⟩ := hRange hx
  rw [← (complexFibreCurveChart_isAffineOpen C₀ w.embedding i).range_fromSpec]
  exact ⟨(Spec.map (f ≫ g)) z,hz⟩

local notation "hWC" => actualRRFrozenPacketCurveChart_le
  C w i a r W hRange

/-- The common-refinement map agrees with restriction on the actual chart.
This is read from its spectrum factorization, not imposed as a square. -/
theorem actualRRFrozenPacketCurveSectionScalar :
    (f ≫ g) ≫ α = affineSectionRestriction hWC := by
  apply Spec.map_injective
  apply (cancel_mono (complexFibreCurveChart_isAffineOpen C₀ w.embedding i).fromSpec).mp
  rw [Spec.map_comp, Category.assoc]
  change Spec.map α ≫ u = _
  rw [commonRefinementRingMap_spec_comp]
  exact ((complexFibreCurveChart_isAffineOpen C₀ w.embedding i).map_fromSpec
    hW (homOfLE hWC).op).symm

/-- In particular the extended scalar map is the original curve-chart germ. -/
theorem actualRRFrozenPacketCurveStalkScalar_chart :
    (actualRRFrozenPacketCurveStalkScalar
      C hregular hdim w p hp j i a r W hW hRange hqW).comp ((g).hom.comp (f).hom) =
    ((Xσ).presheaf.germ (complexFibreCurveChartOpen C₀ w.embedding i) xj
      (hWC (hqW ⟨_,rfl⟩))).hom := by
  have hs := congrArg (fun v => v ≫ λW)
    (actualRRFrozenPacketCurveSectionScalar C w i a r W hW hRange)
  rw [affineSectionRestriction, (Xσ).presheaf.germ_res] at hs
  exact congrArg (fun v : R₀ ⟶ (Xσ).presheaf.stalk xj => v.hom) hs

/-- The polynomial action through the actual ambient stalk equals the one
through the actual curve quotient and eta-packet refinement. -/
theorem actualRRFrozenPacketStalkPolynomialSquare :
    (β).comp ρ =
      (actualRRFrozenPacketCurveStalkScalar
        C hregular hdim w p hp j i a r W hW hRange hqW).comp
          ((g).hom.comp ((f).hom.comp π)) := by
  ext v
  change β (ρ v) = (actualRRFrozenPacketCurveStalkScalar
    C hregular hdim w p hp j i a r W hW hRange hqW) (g (f (π v)))
  rw [show (actualRRFrozenPacketCurveStalkScalar
    C hregular hdim w p hp j i a r W hW hRange hqW)
      (g (f (π v))) =
    (Xσ).presheaf.germ (complexFibreCurveChartOpen C₀ w.embedding i) xj
      (hWC (hqW ⟨_,rfl⟩)) (π v) from
    DFunLike.congr_fun (actualRRFrozenPacketCurveStalkScalar_chart
      C hregular hdim w p hp j i a r W hW hRange hqW) (π v)]
  have hv := congrArg (fun e => e v)
    (complexFibreEmbeddingChartMap_polynomial C₀ w.embedding i)
  change β ((Pσ).presheaf.germ U yj hmem (ePoly v)) = _
  rw [Scheme.Hom.germ_stalkMap_apply]
  rw [← hv]
  change (Xσ).presheaf.germ (iσ ⁻¹ᵁ U) xj hmem ((iσ).app U (ePoly v)) =
    (Xσ).presheaf.germ (complexFibreCurveChartOpen C₀ w.embedding i) xj
      (hWC (hqW ⟨_,rfl⟩))
      ((iσ).appLE U (complexFibreCurveChartOpen C₀ w.embedding i)
        (complexProjectiveAmbientChart_curve_preimage C₀ w.embedding i).ge (ePoly v))
  exact ((Xσ).presheaf.germ_res_apply
    (homOfLE (complexProjectiveAmbientChart_curve_preimage C₀ w.embedding i).ge)
    xj (hWC (hqW ⟨_,rfl⟩)) ((iσ).app U (ePoly v))).symm

include hW in
/-- The actual embedding stalk map is linear for the SAME packet complex
action and the SAME common-open curve complex action. -/
theorem actualRRFrozenPacketAmbientCurveScalarTower :
    letI := actualRRFrozenPacketAmbientComplexAlgebra
      C hregular hdim w p hp j i a r W hRange hqW
    letI := actualRRFrozenPacketCurveComplexAlgebra
      C hregular hdim w p hp j W hqW
    letI : Algebra B A₀ := (β).toAlgebra
    IsScalarTower ℂ B A₀ := by
  letI := actualRRFrozenPacketAmbientComplexAlgebra
    C hregular hdim w p hp j i a r W hRange hqW
  letI := actualRRFrozenPacketCurveComplexAlgebra
    C hregular hdim w p hp j W hqW
  letI : Algebra B A₀ := (β).toAlgebra
  letI : Algebra ℂ R₀ := affineSectionAlgebra (complexFibreMap C₀ w.embedding) _
  apply IsScalarTower.of_algebraMap_eq
  intro c
  have hs := DFunLike.congr_fun (actualRRFrozenPacketStalkPolynomialSquare
    C hregular hdim w p hp j i a r W hW hRange hqW) (MvPolynomial.C c)
  have hc := DFunLike.congr_fun (actualRRFrozenPacketCurveStalkScalar_chart
    C hregular hdim w p hp j i a r W hW hRange hqW) (π (MvPolynomial.C c))
  have hp : π (MvPolynomial.C c) = algebraMap ℂ R₀ c :=
    (complexFibreCoordinatePolynomialMap C₀ w.embedding i).commutes c
  dsimp only [RingHom.comp_apply] at hs hc
  rw [hp] at hs hc
  have hWc := ConcreteCategory.congr_hom
    (packetConstant_germ (complexFibreMap C₀ w.embedding) W xj (hqW ⟨_,rfl⟩)) c
  have hRc := ConcreteCategory.congr_hom
    (packetConstant_germ (complexFibreMap C₀ w.embedding)
      (complexFibreCurveChartOpen C₀ w.embedding i) xj (hWC (hqW ⟨_,rfl⟩))) c
  exact hWc.trans (hRc.symm.trans (hs.trans hc).symm)

end ArithCoh.Faltings.RiemannRochConstruction
