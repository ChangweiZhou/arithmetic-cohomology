import FaltingsRRActualCanonicalGreenResidueVector
import FaltingsRRActualGreenAdjunctionRefinement
import FaltingsRRActualCanonicalPresentationGlobal
import RequestProject.Archimedean.SectionPointEvaluationIdeal

/-! SOURCE ONLY / UNCOMPILED. The genuine canonical presentation is applied
on an internally constructed common principal neighborhood of each original
horizontal support point. The actual restricted frozen Green equation has
unchanged first jet and pole coefficient. Consequently the literal original
S6 residue representative has norm equal to the product of the OTHER original
Green values. No chart coverage, coefficient equality, residue norm, trace,
or isometry is a public premise. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open scoped Classical TensorProduct Topology
local macro "resPointLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resPointFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]

/-- Principal evaluation at zero is the SAME actual point-ideal kernel.
The comparison uses its genuine included inverse point, not a selected scalar
functional on the section ring. -/
private theorem actualRRPrincipalGreenPoint_kernel
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ)
    (W : (complexFibre C σ).Opens)
    (iW : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
    (aW : ComplexFibreChartSectionRing C σ hSmooth p)
    (hW : W = (complexFibre C σ).basicOpen aW)
    (rW : ComplexFibreAffinePoint C σ W)
    (hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart C σ hSmooth p W iW aW hW rW).target) :
    RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom C σ hSmooth
      p W iW aW hW rW 0).toRingHom =
    p.val.ker.ideal ⟨W, by rw [hW]; exact (complexFibreChosenChart C σ hSmooth p).isAffineOpen.basicOpen aW⟩ := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : IsClosedImmersion (p.val ≫ complexFibreMap C σ) := by
    rw [p.property]
    infer_instance
  letI : IsClosedImmersion p.val := IsClosedImmersion.of_comp p.val (complexFibreMap C σ)
  let φ := complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    (complexFibreCanonicalUnitFrameChart C σ p)
  have hφ : φ p = 0 := complexFibreLineFrameChart_center C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitFrameChart C σ p)
  have hz : φ p ∈ (complexFibrePrincipalChart C σ hSmooth p W iW aW hW rW).target := by
    simpa only [hφ] using hzero
  have hx := complexFibrePrincipalChart_symm_toGlobal_pole C σ hSmooth p W iW aW hW rW hz
  rw [hφ] at hx
  have hWaff : IsAffineOpen W := by
    rw [hW]
    exact (complexFibreChosenChart C σ hSmooth p).isAffineOpen.basicOpen aW
  exact affinePointEvaluation_ker_eq_sectionIdeal (complexFibreMap C σ) p.val ⟨W,hWaff⟩
    ((complexFibrePrincipalChart C σ hSmooth p W iW aW hW rW).symm 0)
    (congrArg Subtype.val hx)

variable (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (resPointLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (resPointLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (hcanonical : actualRRCanonicalDivisorPresentation C hregular hdim hSmooth
    P A hConnected omega_rel eOmega)
  (w : InfinitePlace K)
  (p : (resPointLines% actualRRPrime) (C.toProjectiveFlatRelativeCurve)) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (resPointLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local instance : IsIntegral (E).D := (resPointLines% actualRRPrimeClosure_isIntegral) C₀ p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ w.embedding)
local notation "Lω" => (resPointLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((resPointLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "qj" => (resPointOrdered% actualRRHorizontalOrderedPoint)
  C₀ hregular hdim p hp w.embedding j
local notation "dG" => (resPointGreen% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
  (hConnected := hConnected w)
local notation "HG" => (resPointGreen% actualRRHorizontalPointOriginalGreenCoefficient)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
  (hConnected := hConnected w)
local notation "otherG" => (resPointFibre% actualRRHorizontalAffine_otherOriginalGreenProduct)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (hSmooth := hSmooth) (P := P w) (A := A w)
  (hConnected := hConnected w) j
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1

section LocalApplication
variable (i : Fin (C.dimension + 1))
local instance : Algebra ℂ (chartRing C₀ w.embedding i) :=
  affineSectionAlgebra (complexFibreMap C₀ w.embedding)
    (complexFibreCurveChartOpen C₀ w.embedding i)
variable (a : chartRing (C.toProjectiveFlatRelativeCurve) w.embedding i)
local instance : Algebra ℂ (principalRing C w.embedding i a) :=
  affineSectionAlgebra (complexFibreMap C₀ w.embedding) _
variable (r : principalRing C w.embedding i a)
local instance : Algebra ℂ (localizedRing C w.embedding i a r) :=
  ((algebraMap (principalRing C w.embedding i a) (Localization.Away r)).comp
    (algebraMap ℂ (principalRing C w.embedding i a))).toAlgebra
variable (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
      (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
    complexFibreι (C.toProjectiveFlatRelativeCurve) w.embedding = b ≫ (conormalCover C k).ι)
  (qB : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
    (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
      (localizationMap C w.embedding i a r)))
  (t : ComplexFibreChartSectionRing (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth ((resPointOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j))
local notation "W" => (complexFibre C₀ w.embedding).basicOpen t
local notation "hW" => (complexFibreChosenChart C₀ w.embedding hSmooth qj).isAffineOpen.basicOpen t
local notation "iW" => (complexFibre C₀ w.embedding).basicOpen_le t
variable
  (hRange : ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen t) ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r)).opensRange)
  (hWG : ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen t) ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((resPointGreen% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
      (hConnected := hConnected w))).1)) (x0 : ComplexFibreAffinePoint (C.toProjectiveFlatRelativeCurve) w.embedding ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen t))
  (hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth ((resPointOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j) ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen t) ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen_le t) t rfl x0).target)
  (hqW : Set.range (((resPointOrdered% actualRRHorizontalOrderedPoint)
      (C.toProjectiveFlatRelativeCurve) hregular hdim p hp w.embedding j)).val ⊆ (((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen t) : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C₀ w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C₀ w.embedding) W
local notation "tG" => (complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1
local notation "vG" => actualRRCanonicalFrozenGreenDifferentialFibre C hregular hdim hSmooth
  w (P w) (A w) (hConnected w) p hp omega_rel eOmega j i a r k b h qB W hW hWG hRange hqW
local notation "zG" => actualRRHorizontalFrozenEquationResidueVector C hregular hdim hSmooth
  w (P w) (A w) (hConnected w) p hp omega_rel eOmega j i a r k b h qB W hW hWG hRange hqW

/-- Apply the genuine canonical object on the produced smaller chart. Its
actual dfG has inverse FROZEN Green pole norm; neither norm nor coefficient
compatibility is a premise. -/
theorem actualRRCanonicalFrozenGreenDifferential_pointNorm :
    actualRRCanonicalWordPointNorm C₀ hregular hdim hSmooth w (P w) (A w) (hConnected w)
      omega_rel qj vG = HG⁻¹ := by
  have hker : RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom C₀ w.embedding
      hSmooth qj W iW t rfl x0 0).toRingHom = Ideal.span {tG} :=
    (actualRRPrincipalGreenPoint_kernel C₀ w.embedding hSmooth qj W iW t rfl x0 hzero).trans
      (actualRRCanonicalFrozenGreenEquation_ideal C hregular hdim hSmooth w (P w) (A w)
        (hConnected w) p hp j W hW hWG)
  have hc := hcanonical w i a r k b h qB W hW hRange qj iW t rfl x0 hzero hqW
  have hn := actualRRCanonicalDifferential_pointNorm C hregular hdim hSmooth
    w (P w) (A w) (hConnected w) omega_rel eOmega i a r k b h qB W hW hRange
    qj iW t rfl x0 hzero hqW hc tG hker
  have hqG : (qj).val default ∈ UG := (dG).2.2.2.2.2.1 ⟨default,rfl⟩
  have hzG : (0 : ℂ) ∈ (complexFibrePrincipalChart C₀ w.embedding hSmooth qj UG
      ((complexFibre C₀ w.embedding).basicOpen_le (dG).1) (dG).1 rfl (dG).2.1).target := by
    have hg := complexFibrePrincipalChart_green_pole_mem_target C₀ w.embedding hSmooth qj UG
      ((complexFibre C₀ w.embedding).basicOpen_le (dG).1) (dG).1 rfl (dG).2.1 hqG
    simpa only [complexFibreLineFrameChart_center] using hg
  have hcoef := actualRRGreenCoefficient_restrict C₀ w.embedding hSmooth
    (P w) (A w) (hConnected w) qj UG W
    ((complexFibre C₀ w.embedding).basicOpen_le (dG).1) iW (dG).1 t rfl rfl
    (dG).2.1 x0 hWG hzG hzero (dG).2.2.1
  change complexFibreCartierGreenNormCoefficient C₀ w.embedding hSmooth
    (P w) (A w) (hConnected w) qj W iW t rfl x0 tG 0 = HG at hcoef
  change actualRRCanonicalWordPointNorm C₀ hregular hdim hSmooth w (P w) (A w) (hConnected w)
    omega_rel qj vG = _ at hn
  exact hn.trans (congrArg (fun x : ℝ => x⁻¹) hcoef)

include hcanonical x0 hzero in
/-- The actual S6-carrier d(tG)/tG point vector has exactly the product of
OTHER original Green values. The own pole factor cancels against actual dfG. -/
theorem actualRRHorizontalFrozenEquationResidueVector_pointNorm :
    actualRRHorizontalCanonicalResiduePointNorm C hregular hdim p hp omega_rel eOmega
      hSmooth w (P w) (A w) (hConnected w) qj zG = otherG := by
  change actualRRHorizontalCanonicalResiduePointNorm C hregular hdim p hp omega_rel eOmega
    hSmooth w (P w) (A w) (hConnected w) qj
    (actualRRHorizontalDirectGreenResidueVector C hregular hdim hSmooth
      w (P w) (A w) (hConnected w) p hp omega_rel eOmega qj vG) = _
  rw [actualRRHorizontalDirectGreenResidueVector_pointNorm,
    actualRRCanonicalFrozenResidueVector_norm,
    actualRRCanonicalFrozenGreenDifferential_pointNorm C hregular hdim hSmooth
      P A hConnected omega_rel eOmega hcanonical w p hp j i a r k b h qB t
      hRange hWG x0 hzero hqW]
  have hpos : 0 < HG := (resPointGreen% actualRRHorizontalPointOriginalGreenCoefficient_pos)
    (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P w) (A := A w)
    (hConnected := hConnected w)
  rw [inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
end LocalApplication

include hcanonical in
/-- Endpoint with NO supplied chart, basis, factorization, regular equation,
point norm, or coverage field. The output is the literal representative
constructed from the frozen Green equation on the actual common refinement.
All geometric witnesses are produced before the norm theorem is applied. -/
theorem actualRRHorizontalGreenResidue_exists_normalizedRepresentative :
    ∃ (i : Fin (C.dimension + 1)) (a : chartRing C₀ w.embedding i)
      (r : principalRing C w.embedding i a) (k : C.regularImmersion.ι)
      (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
      (h : refinedChartMap C₀ w.embedding i
          (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
        complexFibreι C₀ w.embedding = b ≫ (conormalCover C k).ι)
      (qB : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
        (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
          (localizationMap C w.embedding i a r)))
      (t : ComplexFibreChartSectionRing C₀ w.embedding hSmooth qj),
      let W := (complexFibre C₀ w.embedding).basicOpen t
      let hW := (complexFibreChosenChart C₀ w.embedding hSmooth qj).isAffineOpen.basicOpen t
      ∃ (hRange : W ≤ (refinedChartMap C₀ w.embedding i
          (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r)).opensRange)
        (hWG : W ≤ UG) (x0 : ComplexFibreAffinePoint C₀ w.embedding W)
        (hzero : (0 : ℂ) ∈ (complexFibrePrincipalChart C₀ w.embedding hSmooth qj W
          ((complexFibre C₀ w.embedding).basicOpen_le t) t rfl x0).target)
        (hqW : Set.range (qj).val ⊆ (W : Set (complexFibre C₀ w.embedding))),
        actualRRHorizontalCanonicalResiduePointNorm C hregular hdim p hp omega_rel eOmega
          hSmooth w (P w) (A w) (hConnected w) qj
          (actualRRHorizontalFrozenEquationResidueVector C hregular hdim hSmooth
            w (P w) (A w) (hConnected w) p hp omega_rel eOmega j i a r k b h qB
              W hW hWG hRange hqW) = otherG := by
  have hqG : (qj).val default ∈ UG := (dG).2.2.2.2.2.1 ⟨default,rfl⟩
  obtain ⟨i,a,r,k,b,h,qB,t,hRange,hWG,x0,_hx0,hzero,hqW⟩ :=
    actualRRGreenGerm_originalAdjunctionRefinement C w.embedding hSmooth qj UG hqG
  refine ⟨i,a,r,k,b,h,qB,t,hRange,hWG,x0,hzero,hqW,?_⟩
  exact actualRRHorizontalFrozenEquationResidueVector_pointNorm C hregular hdim hSmooth
    P A hConnected omega_rel eOmega hcanonical w p hp j i a r k b h qB t
      hRange hWG x0 hzero hqW
end ArithCoh.Faltings.RiemannRochConstruction
