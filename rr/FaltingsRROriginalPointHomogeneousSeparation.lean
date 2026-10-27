import FaltingsRROriginalPointCrossStalkTop
import FaltingsPrimeHorizontalSupportAttachment
import RequestProject.ProjectiveTwists.CoordinateRatios

/-! SOURCE ONLY / UNCOMPILED. The original linear forms first force literal
proportionality of the two normalized coordinate vectors. The remaining
geometric comparison is their actual projective-chart comparison, not an
inference from a trace normalization. -/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Archimedean
open ArithCoh.Projective ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Archimedean.CanonicalAmbientSectionAdjunction
open scoped Classical TensorProduct
local macro "separation36%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData36
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "J" => primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E)
attribute [local instance] coordinateAlgebra
local instance : Algebra K ℂ := σ.toAlgebra
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "N" => C.dimension
local notation "ξ[" j "]" => (separation36% originalPointHomogeneousCoordinates) C E σ j
local notation "i[" j "]" => (separation36% originalPointChart) C E σ j
local notation "ℓ[" j "]" => (separation36% originalPointEquations) C E σ j

/-- No projective geometry is suppressed in this step: the displayed
polynomials themselves force the displayed proportionality. -/
theorem originalPoint_equations_zero_proportional (j t : J)
    (h : ∀ r, MvPolynomial.eval ξ[t] (ℓ[j] r) = 0)
    (v : Fin (N+1)) : ξ[t] v = ξ[j] v * ξ[t] i[j] := by
  refine Fin.succAboveCases i[j] ?_ (fun r => ?_) v
  · simp [separation36% originalPointHomogeneousCoordinates]
  · have hr := h r
    simp only [separation36% originalPointEquations,map_sub,map_mul,
      MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at hr
    simpa only [separation36% originalPointHomogeneousCoordinates,
      Fin.insertNth_apply_succAbove] using hr

/-- In particular the source chart's coordinate cannot vanish if all its
linear equations vanish. The contradiction is the TARGET chart coordinate
which is literally normalized to 1, even when the charts differ. -/
theorem originalPoint_equations_zero_sourceCoordinate_ne_zero (j t : J)
    (h : ∀ r, MvPolynomial.eval ξ[t] (ℓ[j] r) = 0) :
    ξ[t] i[j] ≠ 0 := by
  intro hz
  have hv := originalPoint_equations_zero_proportional C E σ j t h i[t]
  simp only [hz,mul_zero,separation36% originalPointHomogeneousCoordinates,
    Fin.insertNth_apply_same] at hv
  exact one_ne_zero hv

local notation "P₀" => space (𝓞 K) N
local notation "qA[" t "]" =>
  (separation36% originalPointArithmetic) C E σ t ≫ C.embedding
local notation "xA[" t "]" => qA[t] (IsLocalRing.closedPoint (CommRingCat.of ℂ))

private theorem crossArithmeticChart_mem (t : J) :
    xA[t] ∈ standardOpen (𝓞 K) N i[t] :=
  (separation36% originalPointArithmetic_mem) C E σ t _ trivial

/-- Exact comparison with the existing original ambient scalar. -/
private theorem crossArithmeticGerm_evaluation (t : J)
    (s : Γ(P₀,standardOpen (𝓞 K) N i[t])) :
    (Scheme.stalkClosedPointTo qA[t]).hom
      ((P₀).presheaf.germ (standardOpen (𝓞 K) N i[t]) xA[t]
        (crossArithmeticChart_mem C E σ t) s) =
      (separation36% originalPointAmbientEval) C E σ t s := by
  change (((P₀).presheaf.germ (standardOpen (𝓞 K) N i[t]) xA[t]
    (crossArithmeticChart_mem C E σ t) ≫ Scheme.stalkClosedPointTo qA[t]).hom) s = _
  rw [Scheme.germ_stalkClosedPointTo,
    separation36% originalPointAmbientEval_native]
  simp only [separation36% originalPointScalar,canonicalSectionScalarMap,
    Scheme.Hom.comp_appLE,Scheme.Hom.appLE,CommRingCat.hom_comp,
    RingHom.comp_apply,Category.assoc,← Functor.map_comp]

/-- A nonzero original homogeneous coordinate means membership in the
actual arithmetic standard open. This follows from the genuine homogeneous
fraction in the prime localization, not a coordinate-chart assumption. -/
private theorem crossArithmetic_mem_of_coordinate_ne_zero
    (t : J) (i : Fin (N+1)) (hi : ξ[t] i ≠ 0) :
    xA[t] ∈ standardOpen (𝓞 K) N i := by
  let s := coordinateSection (𝓞 K) N i[t] i
  let z := (P₀).presheaf.germ (standardOpen (𝓞 K) N i[t]) xA[t]
    (crossArithmeticChart_mem C E σ t) s
  have hz : IsUnit z := by
    apply (isUnit_map_iff (Scheme.stalkClosedPointTo qA[t]).hom z).mp
    apply isUnit_iff_ne_zero.mpr
    rw [crossArithmeticGerm_evaluation,
      separation36% originalPointAmbientEval_coordinate]
    exact hi
  have hv := (HomogeneousLocalization.isUnit_iff_isUnit_val
    (Proj.stalkIso' (grading (𝓞 K) N) xA[t] z)).mpr
    (hz.map (Proj.stalkIso' (grading (𝓞 K) N) xA[t]).toRingHom)
  simp only [z,Proj.stalkIso'_germ] at hv
  have hs := coordinateSection_val (𝓞 K) N i[t] i le_rfl
    (⟨xA[t],crossArithmeticChart_mem C E σ t⟩ : standardOpen (𝓞 K) N i[t])
  simp [ArithCoh.Geom.resO] at hs
  rw [hs,Localization.mk_eq_mk',IsLocalization.AtPrime.isUnit_mk'_iff] at hv
  exact hv

/-- Here the source chart membership is DERIVED from the original equations.
It is not assumed to hold for an arbitrary distinct evaluation point. -/
theorem originalPoint_equations_zero_target_mem_source_chart (j t : J)
    (h : ∀ r, MvPolynomial.eval ξ[t] (ℓ[j] r) = 0) :
    (separation36% originalAmbientPoint) C E σ t
      (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈
      complexProjectiveAmbientChartOpen C₀ σ i[j] := by
  have hm := crossArithmetic_mem_of_coordinate_ne_zero C E σ t i[j]
    (originalPoint_equations_zero_sourceCoordinate_ne_zero C E σ j t h)
  change ((separation36% originalAmbientPoint) C E σ t ≫
    complexProjectiveAmbientProjection C₀ σ)
      (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈ _
  simpa only [separation36% originalAmbientPoint,separation36% originalPointArithmetic,
    Category.assoc,complexFibreProjectiveEmbedding_projection] using hm

local notation "Pσ" => complexProjectiveAmbient C₀ σ
local notation "πσ" => complexProjectiveAmbientProjection C₀ σ
local notation "fσ" => pullback.snd (structureMap (𝓞 K) N) (complexArithmeticBaseMap K σ)
local notation "qσ[" t "]" => (separation36% originalAmbientPoint) C E σ t

private def crossArithmeticRatioValue (t : J) (i : Fin (N+1))
    (hi : xA[t] ∈ standardOpen (𝓞 K) N i) (v : Fin (N+1)) : ℂ :=
  (Scheme.stalkClosedPointTo qA[t]).hom
    ((P₀).presheaf.germ (standardOpen (𝓞 K) N i) xA[t] hi
      (coordinateSection (𝓞 K) N i v))

private theorem crossArithmeticRatioValue_original (t : J) (v : Fin (N+1)) :
    crossArithmeticRatioValue C E σ t i[t] (crossArithmeticChart_mem C E σ t) v =
      ξ[t] v := by
  rw [crossArithmeticRatioValue,crossArithmeticGerm_evaluation,
    separation36% originalPointAmbientEval_coordinate]

/-- Only denominators i and j are inverted. In particular v need not be
nonvanishing. This is the literal fraction multiplication on the same stalk. -/
private theorem crossArithmeticRatioValue_comp (t : J) (i j v : Fin (N+1))
    (hi : xA[t] ∈ standardOpen (𝓞 K) N i)
    (hj : xA[t] ∈ standardOpen (𝓞 K) N j) :
    crossArithmeticRatioValue C E σ t i hi j *
      crossArithmeticRatioValue C E σ t j hj v =
      crossArithmeticRatioValue C E σ t i hi v := by
  let g (a : Fin (N+1)) (ha : xA[t] ∈ standardOpen (𝓞 K) N a)
      (b : Fin (N+1)) := (P₀).presheaf.germ (standardOpen (𝓞 K) N a) xA[t] ha
        (coordinateSection (𝓞 K) N a b)
  have hg (a : Fin (N+1)) (ha : xA[t] ∈ standardOpen (𝓞 K) N a)
      (b : Fin (N+1)) :
      (Proj.stalkIso' (grading (𝓞 K) N) xA[t] (g a ha b)).val =
        Localization.mk (MvPolynomial.X b)
          (⟨MvPolynomial.X a,ha⟩ : xA[t].asHomogeneousIdeal.toIdeal.primeCompl) := by
    rw [g,Proj.stalkIso'_germ]
    simpa [ArithCoh.Geom.resO] using
      coordinateSection_val (𝓞 K) N a b le_rfl
        (⟨xA[t],ha⟩ : standardOpen (𝓞 K) N a)
  have hmul : g i hi j * g j hj v = g i hi v := by
    apply (Proj.stalkIso' (grading (𝓞 K) N) xA[t]).injective
    apply HomogeneousLocalization.val_injective
    rw [map_mul,HomogeneousLocalization.val_mul,hg,hg,hg,
      Localization.mk_mul,Localization.mk_eq_mk_iff,Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one,one_mul,Submonoid.coe_mul]
    ring
  simpa only [crossArithmeticRatioValue,map_mul] using
    congrArg (Scheme.stalkClosedPointTo qA[t]).hom hmul

/-- The actual target point, restricted to a chart whose membership has
already been proved. The morphism itself is not re-chosen. -/
private def crossOriginalChartLift (t : J) (i : Fin (N+1))
    (hi : qσ[t] (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈
      complexProjectiveAmbientChartOpen C₀ σ i) :
    AffineSchemePoint fσ (complexProjectiveAmbientChartOpen C₀ σ i) := by
  let U := complexProjectiveAmbientChartOpen C₀ σ i
  have hpre : qσ[t] ⁻¹ᵁ U = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem qσ[t] hi
  have hrange : Set.range qσ[t] ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨qσ[t] x,hpre.ge (show x ∈ (⊤ : (Spec (CommRingCat.of ℂ)).Opens) from trivial)⟩,rfl⟩
  refine ⟨IsOpenImmersion.lift U.ι qσ[t] hrange, ?_⟩
  rw [← Category.assoc,IsOpenImmersion.lift_fac,
    ← (separation36% originalPointChartLift_comp) C E σ t,Category.assoc]
  exact ((separation36% originalPointChartLift) C E σ t).property

private theorem crossOriginalChartLift_comp (t : J) (i : Fin (N+1))
    (hi : qσ[t] (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈
      complexProjectiveAmbientChartOpen C₀ σ i) :
    (crossOriginalChartLift C E σ t i hi).val ≫
      (complexProjectiveAmbientChartOpen C₀ σ i).ι = qσ[t] :=
  IsOpenImmersion.lift_fac _ _ _

/-- The new containing-chart coordinate is read through exactly the original
scheme map and the original coordinate section. -/
private theorem crossOriginalChartLift_coordinate (t : J) (i : Fin (N+1))
    (hi : qσ[t] (IsLocalRing.closedPoint (CommRingCat.of ℂ)) ∈
      complexProjectiveAmbientChartOpen C₀ σ i)
    (ha : xA[t] ∈ standardOpen (𝓞 K) N i) (r : Fin N) :
    letI : Algebra ℂ Γ(Pσ,complexProjectiveAmbientChartOpen C₀ σ i) :=
      affineSectionAlgebra fσ (complexProjectiveAmbientChartOpen C₀ σ i)
    (AffineSchemePoint.toAffineComplexPoint fσ
      (complexProjectiveAmbientChart_isAffine C₀ σ i)
      (crossOriginalChartLift C E σ t i hi))
      (complexProjectiveAmbientPolynomialAlgEquiv C₀ σ i (MvPolynomial.X r)) =
    crossArithmeticRatioValue C E σ t i ha (i.succAbove r) := by
  letI : Algebra ℂ Γ(Pσ,complexProjectiveAmbientChartOpen C₀ σ i) :=
    affineSectionAlgebra fσ (complexProjectiveAmbientChartOpen C₀ σ i)
  let U := complexProjectiveAmbientChartOpen C₀ σ i
  let q := crossOriginalChartLift C E σ t i hi
  let s := coordinateSection (𝓞 K) N i (i.succAbove r)
  have hp : (q.val ≫ U.ι) ≫ πσ = qA[t] := by
    rw [crossOriginalChartLift_comp]
    simp only [separation36% originalAmbientPoint,separation36% originalPointArithmetic,
      Category.assoc,complexFibreProjectiveEmbedding_projection]
  rw [complexProjectiveAmbientPolynomialAlgEquiv_X,
    AffineSchemePoint.toAffineComplexPoint_apply]
  have hpre : qA[t] ⁻¹ᵁ standardOpen (𝓞 K) N i = ⊤ :=
    Scheme.preimage_eq_top_of_closedPoint_mem qA[t] ha
  calc
    AffineSchemePoint.sectionEvaluation fσ q ((πσ).app (standardOpen (𝓞 K) N i) s) =
        ((qA[t].appLE (standardOpen (𝓞 K) N i) ⊤ hpre.ge ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom) s := by
      rw [← hp]
      simp only [AffineSchemePoint.sectionEvaluation,Scheme.Hom.comp_appLE,
        Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv,CommRingCat.hom_comp,
        RingHom.comp_apply,Category.assoc,Scheme.Hom.appLE,← Functor.map_comp]
    _ = crossArithmeticRatioValue C E σ t i ha (i.succAbove r) := by
      have hg := congrArg (fun g => g.hom s)
        (Scheme.germ_stalkClosedPointTo qA[t] (standardOpen (𝓞 K) N i) ha)
      simpa only [crossArithmeticRatioValue,Scheme.Hom.appLE,CommRingCat.hom_comp,
        RingHom.comp_apply,Functor.mapIso_hom,Iso.trans_hom,Iso.op_hom,eqToIso.hom,
        Category.assoc] using hg.symm

/-- Original projective point separation, proved on actual affine point
maps after deriving the necessary source-chart membership. -/
theorem originalPoint_homogeneous_equations_separate (j t : J) (hjt : j ≠ t) :
    ∃ r, MvPolynomial.eval ξ[t] (ℓ[j] r) ≠ 0 := by
  by_contra h
  push_neg at h
  have hm := originalPoint_equations_zero_target_mem_source_chart C E σ j t h
  have ha := crossArithmetic_mem_of_coordinate_ne_zero C E σ t i[j]
    (originalPoint_equations_zero_sourceCoordinate_ne_zero C E σ j t h)
  let U := complexProjectiveAmbientChartOpen C₀ σ i[j]
  letI : Algebra ℂ Γ(Pσ,U) := affineSectionAlgebra fσ U
  let q := crossOriginalChartLift C E σ t i[j] hm
  let qj := (separation36% originalPointChartLift) C E σ j
  let e := complexProjectiveAmbientPolynomialAlgEquiv C₀ σ i[j]
  let φ := (AffineSchemePoint.toAffineComplexPoint fσ
    (complexProjectiveAmbientChart_isAffine C₀ σ i[j]) q).toAlgHom
  let φj := (AffineSchemePoint.toAffineComplexPoint fσ
    (complexProjectiveAmbientChart_isAffine C₀ σ i[j]) qj).toAlgHom
  have he : φ.comp e.toAlgHom = φj.comp e.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro r
    change (AffineSchemePoint.toAffineComplexPoint fσ
      (complexProjectiveAmbientChart_isAffine C₀ σ i[j]) q)
        (e (MvPolynomial.X r)) =
      (separation36% originalPointCoordinates) C E σ j r
    rw [crossOriginalChartLift_coordinate C E σ t i[j] hm ha]
    have hc := crossArithmeticRatioValue_comp C E σ t i[t] i[j] (i[j].succAbove r)
      (crossArithmeticChart_mem C E σ t) ha
    rw [crossArithmeticRatioValue_original,crossArithmeticRatioValue_original] at hc
    apply (mul_left_cancel₀ (originalPoint_equations_zero_sourceCoordinate_ne_zero C E σ j t h))
    rw [hc,originalPoint_equations_zero_proportional C E σ j t h]
    simp only [separation36% originalPointHomogeneousCoordinates,
      Fin.insertNth_apply_succAbove]
    exact mul_comm _ _
  have hq : q = qj := by
    apply (AffineSchemePoint.equivAffineComplexPoint fσ
      (complexProjectiveAmbientChart_isAffine C₀ σ i[j])).injective
    apply AffineComplexPoint.ext
    intro s
    obtain ⟨p,rfl⟩ := e.surjective s
    exact AlgHom.congr_fun he p
  have hamb : qσ[t] = qσ[j] := by
    have hh := congrArg (fun z : AffineSchemePoint fσ U => z.val ≫ U.ι) hq
    simpa only [crossOriginalChartLift_comp,separation36% originalPointChartLift_comp] using hh
  have hpoint : primeHorizontalOriginalPoint C₀ E σ t =
      primeHorizontalOriginalPoint C₀ E σ j := by
    apply Subtype.ext
    exact (cancel_mono (complexFibreProjectiveEmbedding C₀ σ)).mp hamb
  exact hjt ((primeHorizontalOriginalPoint_injective C₀ E σ) hpoint).symm

/-- The off-diagonal original point-K ideal contains a unit in the actual
evaluation stalk. This is independent of every diagonal coefficient. -/
theorem originalPointCrossStalkEquations_offDiagonal_unit (j t : J) (hjt : j ≠ t) :
    ∃ r, IsUnit (originalPointCrossStalkEquations C E σ j t r) := by
  obtain ⟨r,hr⟩ := originalPoint_homogeneous_equations_separate C E σ j t hjt
  exact ⟨r,originalPointCrossStalkEquations_isUnit_of_eval_ne C E σ j t r hr⟩

/-- Literal original κ/H cone Ext vanishing away from its source point,
with no omitted denominator hypothesis and no supplied compatibility square. -/
theorem originalPointCrossStalkConeTopExt_offDiagonal
    (j t : J) (hjt : j ≠ t)
    (ψ : EquationHomTerm ((separation36% originalPointAmbientStalk) C E σ t) N N) :
    originalPointCrossStalkConeTopExt C E σ j t ψ = 0 :=
  originalPointCrossStalkConeTopExt_eq_zero_of_unit C E σ j t
    (originalPointCrossStalkEquations_offDiagonal_unit C E σ j t hjt) ψ

end ArithCoh.Faltings.RRPointOriginalApplication
