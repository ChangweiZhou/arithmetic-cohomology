import FaltingsRRActualResiduePointCoefficient
import FaltingsRRActualResidueGlobalIndependence

/-! Intrinsic actual point residue map. Immediate consumer: frame independence
of the actual omegaAdj(E)|E Green point norm and its native determinant.
The point pullback of a global original section is independent of the open
used to evaluate it;no frame/evaluation comparison is supplied. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueIntrinsicPoint
private theorem pointUnit_restrict {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (hr : Set.range p ⊆ (U : Set X)) (s : Γ(F,⊤)) :
    let M := (Scheme.Modules.pullback p).obj F
    let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
    M.presheaf.map (homOfLE (show ⊤ ≤ p ⁻¹ᵁ U from fun x _ => hr ⟨x,rfl⟩)).op
      (η.app U (F.presheaf.map (homOfLE le_top).op s)) =
    M.presheaf.map (homOfLE (show ⊤ ≤ p ⁻¹ᵁ ⊤ from fun _ _ => trivial)).op (η.app ⊤ s) := by
  dsimp only
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf η).naturality (homOfLE (le_top : U ≤ ⊤)).op) s
  change η.app U (F.presheaf.map (homOfLE le_top).op s) =
    ((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE (p.preimage_mono (le_top : U ≤ ⊤))).op (η.app ⊤ s) at hn
  rw [hn,← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl
end ResidueIntrinsicPoint
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

/-- Global original section enters its OWN point pullback adjunction. -/
def actualHorizontalResidueGlobalPointSection
    (s : Γ(actualHorizontalResidueRestriction C E,⊤)) :
    actualHorizontalResiduePointFibre C E σ i :=
  ((Scheme.Modules.pullback (actualHorizontalResidueDivisorPoint C E σ i)).obj
    (actualHorizontalResidueRestriction C E)).presheaf.map
      (homOfLE (show ⊤ ≤ actualHorizontalResidueDivisorPoint C E σ i ⁻¹ᵁ ⊤ from
        fun _ _ => trivial)).op
    ((((Scheme.Modules.pullbackPushforwardAdjunction (actualHorizontalResidueDivisorPoint C E σ i)).unit.app
      (actualHorizontalResidueRestriction C E)).app ⊤) s)

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- Native section evaluation loses ALL dependence on the chosen frame open
at the level of genuine point-fibre vectors,before scalar coordinates. -/
theorem actualHorizontalResidueLocalPointSection_global
    (s : Γ(actualHorizontalResidueRestriction C E,⊤)) :
    actualHorizontalResidueLocalPointSection C E k V hV σ i
      ((actualHorizontalResidueRestriction C E).presheaf.map (homOfLE le_top).op s) =
      actualHorizontalResidueGlobalPointSection C E σ i s := by
  letI : Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
    actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  exact ResidueIntrinsicPoint.pointUnit_restrict (actualHorizontalResidueRestriction C E)
    (actualHorizontalResidueDivisorPoint C E σ i) (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)
    (actualHorizontalResidueDivisorPoint_range_open C E σ i _) s

/-- Actual residue functional on the TRUE point fibre;J is actual evaluated
original Jacobian. No residue functional or normalization premise. -/
def actualHorizontalResiduePointTraceLinear :
    actualHorizontalResiduePointFibre C E σ i →ₗ[ℂ] ℂ :=
  (actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
    (actualHorizontalResidueJacobian C E k V hV hj ha))⁻¹ •
      (actualHorizontalResiduePointFibreCoordinate C E k V hV σ i).toLinearMap

/-- Every actual original global section evaluates as its SAME global
geometric residue under the corresponding genuine support embedding. -/
theorem actualHorizontalResiduePointTraceLinear_global
    (s : Γ(actualHorizontalResidueRestriction C E,⊤)) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResiduePointTraceLinear C E σ i k V hV hj ha
      (actualHorizontalResidueGlobalPointSection C E σ i s) =
    actualHorizontalResidueSupportEmbedding C E σ i
      (actualHorizontalGlobalJacobianResidue C E k V hV hj ha s) := by
  letI : Algebra K ℂ := σ.toAlgebra
  rw [← actualHorizontalResidueLocalPointSection_global C E σ i k V hV s]
  change (actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
      (actualHorizontalResidueJacobian C E k V hV hj ha))⁻¹ *
    actualHorizontalResiduePointFibreCoordinate C E k V hV σ i
      (actualHorizontalResidueLocalPointSection C E k V hV σ i
        ((actualHorizontalResidueRestriction C E).presheaf.map (homOfLE le_top).op s)) = _
  rw [← div_eq_inv_mul]
  rw [actualHorizontalResiduePointFibreCoordinate_div_jacobian]
  apply congrArg (actualHorizontalResidueSupportEmbedding C E σ i)
  unfold actualHorizontalGlobalJacobianResidue
  congr 1
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl
end ArithCoh.Faltings.RiemannRochConstruction
