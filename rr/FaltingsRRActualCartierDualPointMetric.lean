import FaltingsRRActualCartierInverseDual
import RequestProject.RelativeCanonical.GeometricComplexPointDualFrame
import RequestProject.RelativeCanonical.GeometricFibreWeightedHermitian

/-! Actual canonical dual metric on the original inverse-Cartier point
factor. Immediate tensor consumer: the ORIGINAL inverse unit has exactly
the dual Green coefficient;no point-isometry/frame scalar is supplied. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace CartierDualPoint
private theorem iso_section {X : Scheme.{0}} {F G : X.Modules}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (e : F ≅ G)
    (U : X.Opens) (hr : Set.range p ⊆ (U : Set X)) (s : Γ(F,U)) :
    ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      ((Scheme.Modules.pullback p).mapIso e)).toLinearEquiv
      (geometricComplexPointSection F p U hr s) =
      geometricComplexPointSection G p U hr (e.hom.app U s) := by
  let T := (Scheme.Modules.pullback p).map e.hom
  let ηF := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let ηG := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app G
  let htop : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hr ⟨x,rfl⟩
  have hu : T.app (p ⁻¹ᵁ U) (ηF.app U s) = ηG.app U (e.hom.app U s) :=
    congrArg (fun q : F ⟶ (Scheme.Modules.pushforward p).obj
      ((Scheme.Modules.pullback p).obj G) => q.app U s)
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality e.hom).symm
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf T).naturality (homOfLE htop).op) (ηF.app U s)
  change T.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE htop).op
    (ηF.app U s)) = ((Scheme.Modules.pullback p).obj G).presheaf.map
      (homOfLE htop).op (ηG.app U (e.hom.app U s))
  change T.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map (homOfLE htop).op
      (ηF.app U s)) = ((Scheme.Modules.pullback p).obj G).presheaf.map (homOfLE htop).op
      (T.app (p ⁻¹ᵁ U) (ηF.app U s)) at hn
  rw [hn,hu]
end CartierDualPoint
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

/-- SAME canonical dual map after actual pullback and moduleSpecGamma. -/
def actualHorizontalCartierInverseDualPointIso :
    GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
      (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) ≃ₗ[ℂ]
    GeometricComplexPointFibre (dual (immersionIdealSheaf E.ι))
      (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    ((Scheme.Modules.pullback (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)).mapIso
      (actualCartierInverseDualIso C E))).toLinearEquiv

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

include V hV in
private theorem cartierPoint_range :
    Set.range (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) ⊆
      (actualResidueFrameOpen C E k : Set C.X) := by
  letI : Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
    actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  rintro _ ⟨x,rfl⟩
  exact actualHorizontalResidueDivisorPoint_range_open C E σ i
    (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) ⟨x,rfl⟩

/-- The true inverse point vector fixed BEFORE its Green metric. -/
def actualHorizontalCartierInversePointUnit :=
  geometricComplexPointSection (lineInverse (immersionIdealSheaf E.ι) E.cartier)
    (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)
    (actualResidueFrameOpen C E k) (cartierPoint_range C E σ i k V hV)
    (((actualResidueInverseCoordinates C E k).e (actualResidueFrameOpen C E k) le_rfl).symm 1)

/-- The actual canonical dual coordinate,composed with SAME canonical
inverse-to-dual point map. Its scalar is fixed by dual evaluation. -/
def actualHorizontalCartierInverseDualPointCoordinate :
    GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
      (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) ≃ₗ[ℂ] ℂ := by
  let p := actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι
  let U := actualResidueFrameOpen C E k
  let hr := cartierPoint_range C E σ i k V hV
  let pU := IsOpenImmersion.lift U.ι p (by simpa using hr)
  let hp : pU ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  exact (actualHorizontalCartierInverseDualPointIso C E σ i).trans
    (geometricComplexPointDualFrameCoordinates (immersionIdealSheaf E.ι) p U pU hp
      (actualResidueCartierGenerator C E k U le_rfl)
      (actualResidueCartierGenerator_isFrame C E k U le_rfl))

/-- Whole genuine map sends original inverse point unit to canonical dual
point unit;the coordinate is literally ONE,not an assumed normalization. -/
theorem actualHorizontalCartierInverseDualPointCoordinate_unit :
    actualHorizontalCartierInverseDualPointCoordinate C E σ i k V hV
      (actualHorizontalCartierInversePointUnit C E σ i k V hV) = 1 := by
  unfold actualHorizontalCartierInverseDualPointCoordinate actualHorizontalCartierInversePointUnit
  dsimp only [LinearEquiv.trans_apply,actualHorizontalCartierInverseDualPointIso]
  rw [CartierDualPoint.iso_section,actualCartierInverseDualIso_generator]
  exact geometricComplexPointFibreCoordinates_section _ _ _ _ _ _ _ _

/-- Canonical dual fibre metric,transported through SAME proved evaluation
map. H is the dual Green coefficient supplied by its existing pole formula
at the tensor call site;this theorem does not assert that formula as input. -/
def actualHorizontalCartierInverseDualPointCore (H : ℝ) (hH : 0 < H) :
    InnerProductSpace.Core ℂ
      (GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
        (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)) :=
  geometricFibreWeightedHermitianCore _ _
    (actualHorizontalCartierInverseDualPointCoordinate C E σ i k V hV) H⁻¹ (inv_pos.mpr hH)

/-- EVERY actual inverse point vector has the literal canonical dual frame
norm under SAME evaluation map. -/
theorem actualHorizontalCartierInverseDualPointCore_norm (H : ℝ) (hH : 0 < H)
    (v : GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
      (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)) :
    letI := actualHorizontalCartierInverseDualPointCore C E σ i k V hV H hH
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
          (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖v‖ = ‖actualHorizontalCartierInverseDualPointCoordinate C E σ i k V hV v‖ * H := by
  rw [geometricFibreWeightedHermitianCore_norm,div_inv_eq_mul]

/-- The original inverse point unit has exactly the dual Green coefficient.
No unit value,metric/frame scalar or point-map compatibility is supplied. -/
theorem actualHorizontalCartierInverseDualPointCore_unit_norm (H : ℝ) (hH : 0 < H) :
    letI := actualHorizontalCartierInverseDualPointCore C E σ i k V hV H hH
    letI : NormedAddCommGroup
        (GeometricComplexPointFibre (lineInverse (immersionIdealSheaf E.ι) E.cartier)
          (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖actualHorizontalCartierInversePointUnit C E σ i k V hV‖ = H := by
  rw [actualHorizontalCartierInverseDualPointCore_norm,
    actualHorizontalCartierInverseDualPointCoordinate_unit,norm_one,one_mul]
end ArithCoh.Faltings.RiemannRochConstruction
