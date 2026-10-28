import FaltingsRRActualCanonicalPresentation
import FaltingsRROriginalResidueEquationVector
import FaltingsRRActualRestrictionPointEvaluationEquiv
import FaltingsPrimeHorizontalOrderedKernelIso
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/- PRIVATE SOURCE ASSEMBLY, UNCOMPILED. This is the actual tensor fibre of
O(omega) and the fixed positive prime. Its norm is computed from their EXISTING
Green data. No norm or isometry is an input. The vector below is the actual
inverse-ideal Green frame tensored with a given canonical differential fibre.
The remaining attachment to residueOriginalPointEquationVector must use the
original equation's unit change, not a freely chosen scalar. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped Classical TensorProduct
local macro "resMetricLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resMetricGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resMetricPoint%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resMetricOrdered%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalPointGreenFrame
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "resMetricFibre%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualHorizontalArithmeticGreenFibre
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local notation "dCoord" => (resMetricGreen% ActualRRPointGreenDatum.coordinate)
local notation "dCoeff" => (resMetricGreen% ActualRRPointGreenDatum.coefficient)
local notation "dCoeffPos" => (resMetricGreen% ActualRRPointGreenDatum.coefficient_pos)
local macro "resMetricNodup%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsPrimeHorizontalOrderedKernelIso
    `ArithCoh.Faltings.RiemannRochConstruction.primeHorizontalOrderedPoints_nodup)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (w : InfinitePlace K)
local instance : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (omega_rel : (resMetricLines% actualRRDivisor) C)
  (p : (resMetricLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal = ⊥)
local notation "E" => (resMetricLines% actualRRHorizontalCartier) C hregular hdim p hp
local instance : IsIntegral (E).D := (resMetricLines% actualRRPrimeClosure_isIntegral) C p
local notation "Lω" => (resMetricLines% actualRRDivisorSheaf) C hregular hdim omega_rel
local notation "hLω" => (resMetricLines% actualRRDivisorSheaf_locallyRankOne) C hregular hdim omega_rel
local notation "Pp" => (resMetricLines% actualRRPrimePositive) C hregular hdim p
local notation "hPp" => (resMetricLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "PB" => Scheme.Modules.pullback (complexFibreι C w.embedding)
local notation "q[" j "]" => (resMetricOrdered% actualRRHorizontalOrderedPoint)
  C hregular hdim p hp w.embedding j
local notation "dω[" q "]" => (resMetricGreen% actualRRFiniteSheafListPointGreenDatum)
  C hregular hdim w.embedding hSmooth P A hConnected
  omega_rel.1 omega_rel.1.support.toList q
local notation "dP[" q "]" => (resMetricGreen% actualRRPrimePositivePointGreenDatum)
  C hregular hdim w.embedding hSmooth P A hConnected p q
local notation "dT[" q "]" => (resMetricGreen% actualRRTensorPointGreenDatum)
  C w.embedding Lω Pp hLω hPp q (dω[q]) (dP[q])

/-- The chosen canonical divisor's actual point norm, including its original
infinite coefficient. The genuine canonical-object predicate is applied later. -/
def actualRRCanonicalWordPointNorm (q : ComplexRationalPoint C w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj Lω) q.val) : ℝ :=
  Real.exp (-omega_rel.2 w) *
    coreNorm (actualRRFiniteSheafListPointCore C hregular hdim w.embedding hSmooth
      P A hConnected omega_rel.1 omega_rel.1.support.toList q) v

/-- Exact original positive-prime tensor metric, not a new norm family. -/
def actualRRCanonicalPositiveTensorPointNorm (q : ComplexRationalPoint C w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj (sheafTensor Lω Pp)) q.val) : ℝ :=
  Real.exp (-omega_rel.2 w) * coreNorm
    ((resMetricGreen% actualRRPointGreenDatumCore) C w.embedding _ q (dT[q])) v

/-- Under the original tensor comparison this is v tensor the inverse ideal
frame with coordinate one. Its scalar is forced by original ideal evaluation. -/
def actualRRCanonicalFrozenResidueVector
    (q : ComplexRationalPoint C w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj Lω) q.val) :
    GeometricComplexPointFibre ((PB).obj (sheafTensor Lω Pp)) q.val :=
  (dCoord (dT[q])).symm (dCoord (dω[q]) v)

omit [IsIntegral C.X] in
private theorem actualRRDatumCoefficient_cast {σ : K →+* ℂ} {M : C.X.Modules}
    {a b : ComplexRationalPoint C σ} (h : a = b)
    (d : (resMetricGreen% ActualRRPointGreenDatum) C σ M a) :
    dCoeff ((h ▸ d : (resMetricGreen% ActualRRPointGreenDatum) C σ M b)) = dCoeff d := by
  subst h
  rfl

/-- Exact positive coefficient at an original support point. Selection of a
local chart cannot change the index because the original split support is nodup. -/
private theorem actualRRPositiveCoefficient_at_support
    (j : Fin (primeHorizontalOrderedPoints C E w.embedding).length) :
    dCoeff (dP[q[j]]) =
      (((resMetricPoint% actualRRHorizontalPointOriginalGreenCoefficient)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
        (hConnected := hConnected)) *
      ((resMetricFibre% actualRRHorizontalAffine_otherOriginalGreenProduct)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := w.embedding) (hSmooth := hSmooth) (P := P) (A := A)
        (hConnected := hConnected) j))⁻¹ := by
  have hex : ∃ k : Fin (primeHorizontalOrderedPoints C E w.embedding).length,
      q[k] = q[j] := ⟨j, rfl⟩
  have hj : Classical.choose hex = j :=
    ((resMetricNodup%) C E w.embedding).get_inj_iff.mp (Classical.choose_spec hex)
  rw [resMetricGreen% actualRRPrimePositivePointGreenDatum.eq_1]
  dsimp only
  rw [resMetricGreen% actualRRPrimeNegativePointGreenDatum.eq_1, dif_pos hp,
    resMetricGreen% actualRRHorizontalNegativePointGreenDatum.eq_1, dif_pos hex]
  dsimp only
  rw [actualRRDatumCoefficient_cast, hj]
  rfl

/-- The complete pole/other-point multiplier on the actual tensor vector.
No scalar or norm comparison hypothesis occurs: both coordinates and both
coefficients are the original fixed metric's own data. -/
theorem actualRRCanonicalFrozenResidueVector_norm
    (j : Fin (primeHorizontalOrderedPoints C E w.embedding).length)
    (v : GeometricComplexPointFibre ((PB).obj Lω) (q[j]).val) :
    actualRRCanonicalPositiveTensorPointNorm C hregular hdim hSmooth w P A hConnected
      omega_rel p (q[j])
      (actualRRCanonicalFrozenResidueVector C hregular hdim hSmooth w P A hConnected
        omega_rel p (q[j]) v) =
    actualRRCanonicalWordPointNorm C hregular hdim hSmooth w P A hConnected
      omega_rel (q[j]) v *
      ((resMetricPoint% actualRRHorizontalPointOriginalGreenCoefficient)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := w.embedding) (j := j) (hSmooth := hSmooth) (P := P) (A := A)
        (hConnected := hConnected)) *
      ((resMetricFibre% actualRRHorizontalAffine_otherOriginalGreenProduct)
        (C := C) (hregular := hregular) (hdim := hdim) (p := p) (hp := hp)
        (σ := w.embedding) (hSmooth := hSmooth) (P := P) (A := A)
        (hConnected := hConnected) j) := by
  let q := q[j]
  let d := dω[q]
  let e := dP[q]
  let z := actualRRCanonicalFrozenResidueVector C hregular hdim hSmooth w P A hConnected
    omega_rel p q v
  have ht : coreNorm ((resMetricGreen% actualRRPointGreenDatumCore)
      C w.embedding _ q (dT[q])) z = ‖dCoord d v‖ / (dCoeff d * dCoeff e) := by
    have h := geometricFibreWeightedHermitianCore_norm ((PB).obj (sheafTensor Lω Pp))
      q.val (dCoord (dT[q])) (dCoeff (dT[q])) (dCoeffPos (dT[q])) z
    change coreNorm ((resMetricGreen% actualRRPointGreenDatumCore)
      C w.embedding _ q (dT[q])) z = _ at h
    rw [h]
    show ‖dCoord (dT[q]) ((dCoord (dT[q])).symm (dCoord d v))‖ / dCoeff (dT[q]) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hw : coreNorm (actualRRFiniteSheafListPointCore C hregular hdim w.embedding
      hSmooth P A hConnected omega_rel.1 omega_rel.1.support.toList q) v =
        ‖dCoord d v‖ / dCoeff d :=
    geometricFibreWeightedHermitianCore_norm ((PB).obj Lω) q.val
      (dCoord d) (dCoeff d) (dCoeffPos d) v
  change Real.exp (-omega_rel.2 w) * coreNorm _ z =
    (Real.exp (-omega_rel.2 w) * coreNorm _ v) * _ * _
  rw [ht, hw, actualRRPositiveCoefficient_at_support C hregular hdim hSmooth w
    P A hConnected p hp j]
  rw [div_mul_eq_div_div, div_inv_eq_mul]
  ring

/-- Squared norm readback into the canonical presentation predicate. This is
only the already fixed Green metric, including exp(-omega_infinity). -/
theorem actualRRCanonicalWordPointNorm_sq
    (q : ComplexRationalPoint C w.embedding)
    (v : GeometricComplexPointFibre ((PB).obj Lω) q.val) :
    (actualRRCanonicalWordPointNorm C hregular hdim hSmooth w P A hConnected
      omega_rel q v)^2 =
      Real.exp (-2 * omega_rel.2 w) *
        ((actualRRFiniteSheafListPointCore C hregular hdim w.embedding hSmooth
          P A hConnected omega_rel.1 omega_rel.1.support.toList q).inner v v).re := by
  unfold actualRRCanonicalWordPointNorm coreNorm
  rw [mul_pow, Real.sq_sqrt]
  · congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  · exact (actualRRFiniteSheafListPointCore C hregular hdim w.embedding
      hSmooth P A hConnected omega_rel.1 omega_rel.1.support.toList q).re_inner_nonneg v


end ArithCoh.Faltings.RiemannRochConstruction

open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalPrincipalAdjunction
open ArithCoh.Archimedean.CommonRefinedAdjunctionSections
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
variable (w : InfinitePlace K)
local instance : TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
variable
  (P : ComplexFibreFiniteFramePartition (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding))
  (omega_rel : (resMetricLines% actualRRDivisor) (C.toProjectiveFlatRelativeCurve))
  (eOmega : (resMetricLines% actualRRDivisorSheaf) (C.toProjectiveFlatRelativeCurve) hregular hdim omega_rel ≅ omegaAdj C)
  (i : Fin (C.dimension + 1))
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
variable
  (k : C.regularImmersion.ι)
  (b : Spec (localizedRing C w.embedding i a r) ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
      (principalRestriction C w.embedding i a ≫ localizationMap C w.embedding i a r) ≫
    complexFibreι (C.toProjectiveFlatRelativeCurve) w.embedding = b ≫ (conormalCover C k).ι)
  (q : Module.Basis (Fin 1) (localizedRing C w.embedding i a r)
    (nestedKaehlerModule C w.embedding i (principalRestriction C w.embedding i a)
      (localizationMap C w.embedding i a r)))
  (W : (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).Opens) (hW : IsAffineOpen W)
  (hRange : W ≤ (refinedChartMap (C.toProjectiveFlatRelativeCurve) w.embedding i
    (principalRestriction C w.embedding i a ≫
      localizationMap C w.embedding i a r)).opensRange)
local instance : Algebra ℂ (ComplexFibreOpenSectionRing C₀ w.embedding W) :=
  affineSectionAlgebra (complexFibreMap C₀ w.embedding) W
variable
  (p : ComplexRationalPoint (C.toProjectiveFlatRelativeCurve) w.embedding)
  (j : W ≤ (complexFibreChosenChart (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth p).affineOpen)
  (t : ComplexFibreChartSectionRing (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth p)
  (hPrincipal : W = (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding).basicOpen t)
  (x0 : ComplexFibreAffinePoint (C.toProjectiveFlatRelativeCurve) w.embedding W)
  (hzero : (0 : ℂ) ∈
    (complexFibrePrincipalChart (C.toProjectiveFlatRelativeCurve) w.embedding hSmooth p W j t hPrincipal x0).target)
  (hp : Set.range p.val ⊆ (W : Set (complexFibre (C.toProjectiveFlatRelativeCurve) w.embedding)))

/-- The actual canonical differential of the original regular equation has
norm exactly the inverse original Green pole coefficient. This consumes the
chosen canonical OBJECT specification, not a supplied residue norm equation. -/
theorem actualRRCanonicalDifferential_pointNorm
    (hcanonical : actualRRCanonicalDivisorPresentationAt C hregular hdim hSmooth
      w P A hConnected omega_rel eOmega i a r k b h q W hW hRange
      p j t hPrincipal x0 hzero hp)
    (f : ComplexFibreOpenSectionRing C₀ w.embedding W)
    (hker : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom C₀ w.embedding hSmooth
        p W j t hPrincipal x0 0).toRingHom = Ideal.span {f}) :
    let L := (resMetricLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
    let s := actualRRCanonicalDifferentialSection C hregular hdim hSmooth
      w omega_rel eOmega i a r k b h q W hW hRange f
    let v := geometricComplexPointSection (complexLine C₀ w.embedding L) p.val W hp s
    actualRRCanonicalWordPointNorm C₀ hregular hdim hSmooth w P A hConnected
      omega_rel p v =
        (complexFibreCartierGreenNormCoefficient C₀ w.embedding hSmooth P A hConnected
          p W j t hPrincipal x0 f 0)⁻¹ := by
  let L := (resMetricLines% actualRRDivisorSheaf) C₀ hregular hdim omega_rel
  let s := actualRRCanonicalDifferentialSection C hregular hdim hSmooth
    w omega_rel eOmega i a r k b h q W hW hRange f
  let v := geometricComplexPointSection (complexLine C₀ w.embedding L) p.val W hp s
  let H := complexFibreCartierGreenNormCoefficient C₀ w.embedding hSmooth P A hConnected
    p W j t hPrincipal x0 f 0
  let n := actualRRCanonicalWordPointNorm C₀ hregular hdim hSmooth w P A hConnected
    omega_rel p v
  have hc := actualRRCanonicalDifferential_green_pole_cancel_sq C hregular hdim hSmooth
    w P A hConnected omega_rel eOmega i a r k b h q W hW hRange
    p j t hPrincipal x0 hzero hp hcanonical f hker
  have hs := actualRRCanonicalWordPointNorm_sq C₀ hregular hdim hSmooth w P A hConnected
    omega_rel p v
  change H^2 * _ = 1 at hc
  rw [← hs] at hc
  change H^2 * n^2 = 1 at hc
  have hpole := complexFibreCartierGreen_pole_coefficients_positive C₀ w.embedding hSmooth
    P A hConnected p W j t hPrincipal x0 f
    (by simpa only [complexFibreCartierGreen_chartPole_eq_zero] using hzero)
    (by simpa only [complexFibreCartierGreen_chartPole_eq_zero] using hker)
  have hH : 0 < H := by
    simpa only [H, complexFibreCartierGreen_chartPole_eq_zero] using hpole.1
  have hn : 0 ≤ n := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have hmul : H*n = 1 := by nlinarith [mul_nonneg hH.le hn]
  change n = H⁻¹
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)

end ArithCoh.Faltings.RiemannRochConstruction
