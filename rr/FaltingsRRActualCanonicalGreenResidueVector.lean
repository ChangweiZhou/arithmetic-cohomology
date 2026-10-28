import FaltingsRRActualCanonicalResidueCarrier

/-!
SOURCE ONLY / UNCOMPILED. Direct original Green-equation representative.

The equation need not descend to the arithmetic surface. The differential is
formed by the existing normalized original adjunction. The inverse factor is
the inverse of the SAME selected original Green ideal frame, using the actual
fixed-prime evaluation. The tensor is formed through precisely the two
pullbacks and specGammaTensorIso already used by the fixed metric.

This avoids any comparison of the unused arithmetic tA representative with a
separately chosen analytic frame. No norm, residue value, trace, scalar change,
or isometry is an input. The local residue calculation remains the existing
residue owner's responsibility; the vector below is not selected by trace.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean ArithCoh.Archimedean.ThetaFamily
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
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

/-- The coordinate-one vector of the already fixed ORIGINAL negative Green
frame. It is not an arbitrarily selected nonzero vector. -/
def actualRRCanonicalGreenIdealVector (q : ComplexRationalPoint C₀ w.embedding) :
    GeometricComplexPointFibre ((PB).obj I) q.val := (dI[q]).coordinate.symm 1

/-- Its inverse under the original fixed-prime evaluation. The definition of
the positive coordinate is precisely evaluation against the negative frame. -/
def actualRRCanonicalGreenInverseVector (q : ComplexRationalPoint C₀ w.embedding) :
    GeometricComplexPointFibre ((PB).obj Pp) q.val := (dP[q]).coordinate.symm 1

/-- Literal expansion of the existing dual coordinate: evaluate the exact
negative Green frame tensor y with the original prime evaluation. The auxiliary
positive coordinate is the same one already eliminated by that owner's
coordinate-independence theorem, not a metric or normalization input. -/
theorem actualRRCanonicalGreenInverse_coordinate_evaluation
    (q : ComplexRationalPoint C₀ w.embedding)
    (y : GeometricComplexPointFibre ((PB).obj Pp) q.val) :
    let eP := Classical.choice (geometricFibre_nonempty_linearEquiv ((PB).obj Pp)
      (pullback_locallyRankOne (complexFibreι C₀ w.embedding) Pp hPp) q.val)
    (greenResidueTensor% actualRRPrimePointEvaluation)
      C₀ w.embedding q hregular hdim p (dI[q]).coordinate eP
      (actualRRCanonicalGreenIdealVector C hregular hdim hSmooth w P A hConnected p q
        ⊗ₜ[ℂ] y) = (dP[q]).coordinate y := by
  simp only [actualRRCanonicalGreenIdealVector,
    greenResidueDatum% actualRRPrimePositivePointGreenDatum,
    greenResidueTensor% actualRRPrimePositivePointCoordinates,
    LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply]

/-- The actual original ideal and actual inverse Green vectors pair to ONE.
This is evaluation, not a chosen residue or trace value. -/
theorem actualRRCanonicalGreenInverse_evaluation_one
    (q : ComplexRationalPoint C₀ w.embedding) :
    let eP := Classical.choice (geometricFibre_nonempty_linearEquiv ((PB).obj Pp)
      (pullback_locallyRankOne (complexFibreι C₀ w.embedding) Pp hPp) q.val)
    (greenResidueTensor% actualRRPrimePointEvaluation)
      C₀ w.embedding q hregular hdim p (dI[q]).coordinate eP
      (actualRRCanonicalGreenIdealVector C hregular hdim hSmooth w P A hConnected p q
        ⊗ₜ[ℂ]
       actualRRCanonicalGreenInverseVector C hregular hdim hSmooth w P A hConnected p q) = 1 := by
  rw [actualRRCanonicalGreenInverse_coordinate_evaluation]
  exact (dP[q]).coordinate.apply_symm_apply 1

/-- At an original support point, this is exactly the selected original
arithmetic-to-point-ideal map followed by the FROZEN Green equation coordinate.
The existing selected-support owner constructs that map as a.trans b. -/
theorem actualRRCanonicalGreenIdealVector_at_support
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length) :
    actualRRCanonicalGreenIdealVector C hregular hdim hSmooth w P A hConnected p (q[j]) =
      ((greenResidueSelected% actualRRHorizontalOriginalPrimeSupportCoordinates)
        (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := w.embedding) (hSmooth := hSmooth) (P := P) (A := A)
        (hConnected := hConnected) j).symm 1 := by
  have hex : ∃ k : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length,
      q[k] = q[j] := ⟨j, rfl⟩
  have hj : Classical.choose hex = j :=
    ((greenResidueNodup%) C₀ E w.embedding).get_inj_iff.mp (Classical.choose_spec hex)
  simp only [actualRRCanonicalGreenIdealVector,
    greenResidueDatum% actualRRPrimeNegativePointGreenDatum, dif_pos hp,
    greenResidueDatum% actualRRHorizontalNegativePointGreenDatum, dif_pos hex]
  subst_vars
  rfl

/-- This is the SAME original arithmetic-to-point-ideal equivalence used
inside selected-support-local03. Only its final Green coordinate is omitted.
The original chart choice and regular-generator proof are unchanged. -/
def actualRRCanonicalSelectedArithmeticIdealPointEquiv
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length) :
    GeometricComplexPointFibre ((PB).obj I) (q[j]).val ≃ₗ[ℂ]
      GeometricComplexPointFibre (q[j]).val.ker.toModules (q[j]).val := by
  letI : Algebra (𝓞 K) ℂ := (w.embedding.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Algebra K ℂ := w.embedding.toAlgebra
  let d := (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
    (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
    (hConnected := hConnected)
  let UG : (complexFibre C₀ w.embedding).affineOpens :=
    ⟨(complexFibre C₀ w.embedding).basicOpen d.1,
      (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen d.1⟩
  have av := actualRRHorizontal_originalChart_available
    C₀ hregular hdim p hp w.embedding (q[j]) UG.1 d.2.2.2.2.2.1
  choose U hU e W hqW hWG hAway using av
  letI : IsAffine U.toScheme := hU
  letI : Algebra (𝓞 K) (U.toScheme.presheaf.obj (Opposite.op ⊤)) :=
    (U.ι ≫ C.f).sectionsAlgebra ⊤
  have hg := (greenResidueUnit% actualRRHorizontalAffine_frozenGreen_norm_arithmeticEquation)
    (C := C₀) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
    (σ := w.embedding) (hregular := hregular) (hSmooth := hSmooth) (P := P) (A := A)
    (hConnected := hConnected) j W hAway hWG hqW
  let htA := Classical.choose (Classical.choose_spec hg)
  exact (greenResidueFibre% actualRRHorizontalAffine_originalArithmeticPointEquiv)
    (C := C₀) (p := p) (U := U) (e := e) (hdim := hdim) (hp := hp) (hU := hU)
    (σ := w.embedding) (hregular := hregular) j W hAway hqW htA

/-- Exact projection of the retained selected-support definition. There is
no independent arithmetic-to-point-ideal isomorphism or frame scalar. -/
theorem actualRRCanonicalSelectedArithmeticIdealPointEquiv_coordinate
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length) :
    (greenResidueSelected% actualRRHorizontalOriginalPrimeSupportCoordinates)
      (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected) j =
    (actualRRCanonicalSelectedArithmeticIdealPointEquiv
      C hregular hdim hSmooth w P A hConnected p hp j).trans
      ((greenResiduePoint% actualRRHorizontalPointOriginalGreenCoordinates)
        (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
        (hConnected := hConnected)) := rfl

/-- The negative fibre vector is literally the regular-equation section of
the SAME frozen point ideal, carried back through the actual arithmetic map. -/
theorem actualRRCanonicalGreenIdealVector_original_section
    (j : Fin (primeHorizontalOrderedPoints C₀ E w.embedding).length) :
    let d := (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected)
    let UG : (complexFibre C₀ w.embedding).affineOpens :=
      ⟨(complexFibre C₀ w.embedding).basicOpen d.1,
        (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen d.1⟩
    actualRRCanonicalSelectedArithmeticIdealPointEquiv
      C hregular hdim hSmooth w P A hConnected p hp j
      (actualRRCanonicalGreenIdealVector C hregular hdim hSmooth w P A hConnected p (q[j])) =
    geometricComplexPointSection (q[j]).val.ker.toModules (q[j]).val UG.1
      d.2.2.2.2.2.1
      ((q[j]).val.ker.regularEquationSection UG d.2.2.1 d.2.2.2.2.1) := by
  dsimp only
  rw [actualRRCanonicalGreenIdealVector_at_support,
    actualRRCanonicalSelectedArithmeticIdealPointEquiv_coordinate]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  apply ((greenResiduePoint% actualRRHorizontalPointOriginalGreenCoordinates)
    (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
    (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
    (hConnected := hConnected)).injective
  rw [LinearEquiv.apply_symm_apply]
  exact (cartierGeometricPointCoordinates_section _ _ _ _ _ _ _).symm

variable (omega_rel : (greenResidueLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (greenResidueLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
local notation "Lω" => (greenResidueLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
local notation "hLω" => (greenResidueLines% actualRRDivisorSheaf_locallyRankOne) C₀ hregular hdim omega_rel
local notation "dω[" q "]" => (greenResidueDatum% actualRRFiniteSheafListPointGreenDatum)
  C₀ hregular hdim w.embedding hSmooth P A hConnected
  omega_rel.1 omega_rel.1.support.toList q
local notation "S" => arithmeticSerreTarget C (immersionIdealSheaf (E).ι) (E).cartier

/-- Literal pure tensor, through the SAME pi-then-point tensor comparisons
and affine Gamma tensor map as the fixed signed metric. -/
def actualRRCanonicalGreenTensorVector
    (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj Lω) q.val) :
    GeometricComplexPointFibre ((PB).obj (sheafTensor Lω Pp)) q.val :=
  ((greenResidueTensor% actualRRArithmeticTensorFibreEquiv)
    C₀ w.embedding q Lω Pp hLω hPp (dω[q]).coordinate (dP[q]).coordinate).symm
      (v ⊗ₜ[ℂ]
        actualRRCanonicalGreenInverseVector C hregular hdim hSmooth w P A hConnected p q)

/-- The metric's frozen vector IS this actual pure tensor. Only the original
coordinate equivalences cancel. No norm or tensor compatibility is assumed. -/
theorem actualRRCanonicalGreenTensorVector_eq_frozen
    (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj Lω) q.val) :
    actualRRCanonicalGreenTensorVector C hregular hdim hSmooth w P A hConnected
      p omega_rel q v =
    actualRRCanonicalFrozenResidueVector C₀ hregular hdim hSmooth w P A hConnected
      omega_rel p q v := by
  simp only [actualRRCanonicalGreenTensorVector,
    actualRRCanonicalGreenInverseVector, actualRRCanonicalFrozenResidueVector,
    greenResidueDatum% actualRRTensorPointGreenDatum,
    greenResidueTensor% actualRRArithmeticTensorFibreEquiv,
    greenResidueTensor% actualRRArithmeticTensorPointCoordinates,
    LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
    TensorProduct.congr_tmul, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_tmul, smul_eq_mul, mul_one]

/-- The exact original evaluation-normalized S6-to-canonical-word map on the
actual double-pullback point fibre. Its map is the one used in carrier02's norm. -/
def actualRRHorizontalSerreWordPositivePointEquiv
    (q : ComplexRationalPoint C₀ w.embedding) :
    GeometricComplexPointFibre ((PB).obj S) q.val ≃ₗ[ℂ]
      GeometricComplexPointFibre ((PB).obj (sheafTensor Lω Pp)) q.val :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback q.val).mapIso
      ((PB).mapIso (actualRRHorizontalSerreWordPositiveIso
        C hregular hdim p hp omega_rel eOmega)))).toLinearEquiv

/-- Direct d(tG)/tG representative in the ORIGINAL S6 carrier, with the
canonical differential supplied below from the actual original adjunction.
The inverse map here is already normalized by original ideal evaluation. -/
def actualRRHorizontalDirectGreenResidueVector
    (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj Lω) q.val) :
    GeometricComplexPointFibre ((PB).obj S) q.val :=
  (actualRRHorizontalSerreWordPositivePointEquiv C hregular hdim w p hp
    omega_rel eOmega q).symm
      (actualRRCanonicalGreenTensorVector C hregular hdim hSmooth w P A hConnected
        p omega_rel q v)

/-- Exact carrier attachment to the already proved frozen Green metric
formula. There is no arithmetic tA representative or unit-change premise. -/
theorem actualRRHorizontalDirectGreenResidueVector_to_frozen
    (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj Lω) q.val) :
    actualRRHorizontalSerreWordPositivePointEquiv C hregular hdim w p hp
      omega_rel eOmega q
      (actualRRHorizontalDirectGreenResidueVector C hregular hdim hSmooth w P A hConnected
        p hp omega_rel eOmega q v) =
    actualRRCanonicalFrozenResidueVector C₀ hregular hdim hSmooth w P A hConnected
      omega_rel p q v := by
  rw [actualRRHorizontalDirectGreenResidueVector, LinearEquiv.apply_symm_apply,
    actualRRCanonicalGreenTensorVector_eq_frozen]

/-- In the original S6 carrier its norm is therefore the EXISTING canonical
positive tensor norm of the frozen vector, not an independent supported norm. -/
theorem actualRRHorizontalDirectGreenResidueVector_pointNorm
    (q : ComplexRationalPoint C₀ w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj Lω) q.val) :
    actualRRHorizontalCanonicalResiduePointNorm C hregular hdim p hp omega_rel eOmega
      hSmooth w P A hConnected q
      (actualRRHorizontalDirectGreenResidueVector C hregular hdim hSmooth w P A hConnected
        p hp omega_rel eOmega q v) =
    actualRRCanonicalPositiveTensorPointNorm C₀ hregular hdim hSmooth w P A hConnected
      omega_rel p q
      (actualRRCanonicalFrozenResidueVector C₀ hregular hdim hSmooth w P A hConnected
        omega_rel p q v) := by
  change actualRRCanonicalPositiveTensorPointNorm C₀ hregular hdim hSmooth w P A hConnected
    omega_rel p q
    (actualRRHorizontalSerreWordPositivePointEquiv C hregular hdim w p hp omega_rel eOmega q
      (actualRRHorizontalDirectGreenResidueVector C hregular hdim hSmooth w P A hConnected
        p hp omega_rel eOmega q v)) = _
  rw [actualRRHorizontalDirectGreenResidueVector_to_frozen]

section FrozenDifferential
variable (j : Fin (primeHorizontalOrderedPoints (C.toProjectiveFlatRelativeCurve) ((greenResidueLines% actualRRHorizontalCartier) (C.toProjectiveFlatRelativeCurve) hregular hdim p hp) w.embedding).length)
local notation "dG" => (greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
  (C := C₀) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
  (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
  (hConnected := hConnected)
local notation "UG" => (complexFibre C₀ w.embedding).basicOpen (dG).1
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
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hW : IsAffineOpen W)
  (hWG : W ≤ ((complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen (((greenResiduePoint% actualRRHorizontalPointOriginalGreenData)
      (C := (C.toProjectiveFlatRelativeCurve)) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
      (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
      (hConnected := hConnected))).1))
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r)).opensRange)
  (hqW : Set.range (q[j]).val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C₀ w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C₀ w.embedding) W

include hW in
/-- Restriction retains regularity of the ORIGINAL frozen equation. -/
theorem actualRRCanonicalFrozenGreenEquation_regular :
    (complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1 ∈
      nonZeroDivisors Γ(complexFibre C₀ w.embedding, W) :=
  VasiuICM.affineRestriction_mem_nonZeroDivisors
    ⟨UG, (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen (dG).1⟩
    ⟨W,hW⟩ hWG (dG).2.2.2.1

/-- The same restricted tG generates the SAME supported point ideal. -/
theorem actualRRCanonicalFrozenGreenEquation_ideal :
    (q[j]).val.ker.ideal ⟨W,hW⟩ =
      Ideal.span {(complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1} :=
  (greenResidueLocal% actualRRHorizontalAffine_restrictSpan_receiver)
    (q[j]).val.ker ⟨W,hW⟩
    ⟨UG, (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen (dG).1⟩
    hWG (dG).2.2.1 (dG).2.2.2.2.1

/-- Exact regular-equation section readback on the SAME smaller open used
for the normalized adjunction, not only on the larger frozen Green chart. -/
theorem actualRRCanonicalGreenIdealVector_restricted_section :
    actualRRCanonicalSelectedArithmeticIdealPointEquiv
      C hregular hdim hSmooth w P A hConnected p hp j
      (actualRRCanonicalGreenIdealVector C hregular hdim hSmooth w P A hConnected p (q[j])) =
    geometricComplexPointSection (q[j]).val.ker.toModules (q[j]).val W hqW
      ((q[j]).val.ker.regularEquationSection ⟨W,hW⟩
        ((complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1)
        (actualRRCanonicalFrozenGreenEquation_ideal
          C hregular hdim hSmooth w P A hConnected p hp j W hW hWG)) := by
  let UG' : (complexFibre C₀ w.embedding).affineOpens :=
    ⟨UG, (complexFibreChosenChart C₀ w.embedding hSmooth (q[j])).isAffineOpen.basicOpen (dG).1⟩
  let tW := (complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1
  have htW := actualRRCanonicalFrozenGreenEquation_regular
    C hregular hdim hSmooth w P A hConnected p hp j W hW hWG
  have hIW := actualRRCanonicalFrozenGreenEquation_ideal
    C hregular hdim hSmooth w P A hConnected p hp j W hW hWG
  rw [actualRRCanonicalGreenIdealVector_original_section]
  apply (cartierGeometricPointCoordinates (q[j]).val.ker UG' (dG).2.2.1
    (dG).2.2.2.1 (dG).2.2.2.2.1 (q[j]).val (dG).2.2.2.2.2.1).injective
  rw [cartierGeometricPointCoordinates_section]
  rw [(greenResidueUnit% actualRRHorizontalAffine_coordinateRestriction_receiver)
    (q[j]).val.ker UG' ⟨W,hW⟩ hWG (dG).2.2.1 (dG).2.2.2.1
    (dG).2.2.2.2.1 (q[j]).val (dG).2.2.2.2.2.1 hqW hIW htW]
  exact (cartierGeometricPointCoordinates_section _ _ _ _ _ _ _).symm

/-- The canonical section is sent to the actual universal derivative of
that SAME restricted regular equation. No first-jet value is prescribed. -/
theorem actualRRCanonicalFrozenGreenDifferentialSection_D :
    actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth qB W hW hRange
      (((PB).mapIso eOmega).hom.app W
        (actualRRCanonicalDifferentialSection C hregular hdim hSmooth w omega_rel eOmega
          i a r k b h qB W hW hRange
          ((complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1))) =
    KaehlerDifferential.D ℂ (ComplexFibreOpenSectionRing C₀ w.embedding W)
      ((complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1) := by
  let e := (PB).mapIso eOmega
  let Ψ := actualSectionDifferentialEquiv C w.embedding i a r k b h hSmooth qB W hW hRange
  let tW := (complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1
  change Ψ (e.hom.app W (e.inv.app W (Ψ.symm (KaehlerDifferential.D ℂ _ tW)))) = _
  have he := ConcreteCategory.congr_hom (congrArg (fun u => u.app W) e.inv_hom_id)
    (Ψ.symm (KaehlerDifferential.D ℂ _ tW))
  change e.hom.app W (e.inv.app W (Ψ.symm (KaehlerDifferential.D ℂ _ tW))) =
    Ψ.symm (KaehlerDifferential.D ℂ _ tW) at he
  rw [he, LinearEquiv.apply_symm_apply]

/-- The ACTUAL frozen Green equation restricted to the common original
adjunction chart, differentiated universally and sent back by that normalized
adjunction. This is not a differential selected by its value or its trace. -/
def actualRRCanonicalFrozenGreenDifferentialFibre :
    GeometricComplexPointFibre ((PB).obj Lω) (q[j]).val :=
  geometricComplexPointSection ((PB).obj Lω) (q[j]).val W hqW
    (actualRRCanonicalDifferentialSection C hregular hdim hSmooth w omega_rel eOmega
      i a r k b h qB W hW hRange
      ((complexFibre C₀ w.embedding).presheaf.map (homOfLE hWG).op (dG).2.2.1))

/-- Fully attached direct representative: dfG tensor its ORIGINAL normalized
inverse Green frame, in the original S6 supported-line fibre. -/
def actualRRHorizontalFrozenEquationResidueVector :
    GeometricComplexPointFibre ((PB).obj S) (q[j]).val :=
  actualRRHorizontalDirectGreenResidueVector C hregular hdim hSmooth w P A hConnected
    p hp omega_rel eOmega (q[j])
    (actualRRCanonicalFrozenGreenDifferentialFibre C hregular hdim hSmooth w P A hConnected
      p hp omega_rel eOmega j i a r k b h qB W hW hWG hRange hqW)

/-- The exact local source comparison used by the norm/determinant owner.
No equation-unit comparison and no residue/trace normalization is a premise. -/
theorem actualRRHorizontalFrozenEquationResidueVector_to_frozen :
    actualRRHorizontalSerreWordPositivePointEquiv C hregular hdim w p hp
      omega_rel eOmega (q[j])
      (actualRRHorizontalFrozenEquationResidueVector C hregular hdim hSmooth w P A hConnected
        p hp omega_rel eOmega j i a r k b h qB W hW hWG hRange hqW) =
    actualRRCanonicalFrozenResidueVector C₀ hregular hdim hSmooth w P A hConnected
      omega_rel p (q[j])
      (actualRRCanonicalFrozenGreenDifferentialFibre C hregular hdim hSmooth w P A hConnected
        p hp omega_rel eOmega j i a r k b h qB W hW hWG hRange hqW) :=
  actualRRHorizontalDirectGreenResidueVector_to_frozen C hregular hdim hSmooth w P A
    hConnected p hp omega_rel eOmega (q[j]) _
end FrozenDifferential
end ArithCoh.Faltings.RiemannRochConstruction
