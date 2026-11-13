import FaltingsRRActualResiduePointSectionEvaluation
import FaltingsRRActualResiduePointScalarEvaluation

/-! Actual original section coefficient at SAME produced support point.
Immediate intrinsic FRR receiver: tau(coefficient/J) and SAME omegaAdj map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResiduePointCoefficient
private theorem pointSection_smul {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : X.Opens)
    (hr : Set.range p ⊆ (U : Set X)) (r : Γ(X,U)) (s : Γ(F,U)) :
    let h : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hr ⟨x,rfl⟩
    let η := ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F)
    let M := (Scheme.Modules.pullback p).obj F
    M.presheaf.map (homOfLE h).op (η.app U (r • s)) =
      (p.appLE U ⊤ h r) • M.presheaf.map (homOfLE h).op (η.app U s) := by
  dsimp only
  have hu := (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).val.app
    (op U)).hom.map_smul r s
  change (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U (r • s)) =
    @SMul.smul Γ(Spec (CommRingCat.of ℂ),p ⁻¹ᵁ U)
      Γ((Scheme.Modules.pullback p).obj F,p ⁻¹ᵁ U) inferInstance
      (p.app U r) (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U s) at hu
  rw [hu]
  exact Scheme.Modules.map_smul ((Scheme.Modules.pullback p).obj F)
    (homOfLE (show ⊤ ≤ p ⁻¹ᵁ U from fun x _ => hr ⟨x,rfl⟩))
    (p.app U r) (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U s)
end ResiduePointCoefficient
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
omit [IsIntegral E.D] in
private theorem raw_coordinate_one (k : actualResidueFrameIndex C) :
    (actualHorizontalResidueRestrictionCoordinates C E k).e
      (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) le_rfl
      (actualHorizontalResidueRestrictionRawGenerator C E k) = 1 := by
  unfold actualHorizontalResidueRestrictionRawGenerator
  with_reducible exact FrameTransport.actualHorizontalResidueRestriction_generator C E k

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

/-- Scalar multiplication is transported by the ACTUAL point scheme map. -/
theorem actualHorizontalResidueLocalPointSection_smul
    (r : Γ(E.D,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k))
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)) :
    letI : Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
      actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
    actualHorizontalResidueLocalPointSection C E k V hV σ i (r • s) =
      actualHorizontalResidueOpenPointEvaluation C E σ i
        (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) r •
      actualHorizontalResidueLocalPointSection C E k V hV σ i s := by
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  let p := actualHorizontalResidueDivisorPoint C E σ i
  let hr := actualHorizontalResidueDivisorPoint_range_open C E σ i U
  let h : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hr ⟨x,rfl⟩
  let F := actualHorizontalResidueRestriction C E
  let η := ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F)
  let M := (Scheme.Modules.pullback p).obj F
  change M.presheaf.map (homOfLE h).op (η.app U (r • s)) =
    @SMul.smul Γ(Spec (CommRingCat.of ℂ),⊤) Γ(M,⊤) inferInstance
      ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom
        ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv (p.appLE U ⊤ h r)))
      (M.presheaf.map (homOfLE h).op (η.app U s))
  rw [show (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom
      ((StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv (p.appLE U ⊤ h r)) =
      p.appLE U ⊤ h r from ConcreteCategory.congr_hom
        (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv_hom_id _]
  exact ResiduePointCoefficient.pointSection_smul F p U hr r s

/-- Whole actual point/frame map equals evaluation of the ORIGINAL frame
coefficient. Both frame normalizations are produced from SAME raw generator. -/
theorem actualHorizontalResiduePointFibreCoordinate_coefficient
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)) :
    letI : Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
      actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
    actualHorizontalResiduePointFibreCoordinate C E k V hV σ i
      (actualHorizontalResidueLocalPointSection C E k V hV σ i s) =
      actualHorizontalResidueOpenPointEvaluation C E σ i
        (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)
        ((actualHorizontalResidueRestrictionCoordinates C E k).e
          (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) le_rfl s) := by
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  let A := (actualHorizontalResidueRestrictionCoordinates C E k).e U le_rfl
  let β : Γ(actualHorizontalResidueRestriction C E,U) :=
    actualHorizontalResidueRestrictionRawGenerator C E k
  have hβ : A β = 1 := by
    with_reducible exact raw_coordinate_one C E k
  have hs : s = (A s) • β := by
    apply A.injective
    rw [map_smul,hβ,smul_eq_mul,mul_one]
  conv_lhs => rw [hs]
  rw [actualHorizontalResidueLocalPointSection_smul,map_smul,
    actualHorizontalResiduePointFibreCoordinate_raw_generator,smul_eq_mul,mul_one]

/-- Actual sheaf point-fibre coefficient is SAME generic-field embedding of
actual rational frame coefficient,not an assumed residue comparison. -/
theorem actualHorizontalResiduePointFibreCoordinate_eq_embedding
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)) :
    letI : Nonempty (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
      actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResiduePointFibreCoordinate C E k V hV σ i
      (actualHorizontalResidueLocalPointSection C E k V hV σ i s) =
      actualHorizontalResidueSupportEmbedding C E σ i
        (actualHorizontalResidueGenericCoefficientOn C E k
          (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) le_rfl s) := by
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  letI : Algebra K ℂ := σ.toAlgebra
  rw [actualHorizontalResiduePointFibreCoordinate_coefficient,
    actualHorizontalResidueOpenPointEvaluation_eq_embedding]
  rfl

/-- The existing SAME coefficient/J residue is its ACTUAL original point
frame coordinate divided by the ACTUAL original Jacobian point value. -/
theorem actualHorizontalResiduePointFibreCoordinate_div_jacobian
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResiduePointFibreCoordinate C E k V hV σ i
      (actualHorizontalResidueLocalPointSection C E k V hV σ i s) /
      actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
        (actualHorizontalResidueJacobian C E k V hV hj ha) =
      actualHorizontalResidueSupportEmbedding C E σ i
        (actualHorizontalLocalJacobianResidue C E k V hV hj ha
          ((actualHorizontalResidueRestriction C E).presheaf.map
            (homOfLE (show (E.ι ≫ C.embedding) ⁻¹ᵁ V.1 ≤
              E.ι ⁻¹ᵁ actualResidueFrameOpen C E k from fun _ hx => hV hx)).op s)) := by
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  let W := (E.ι ≫ C.embedding) ⁻¹ᵁ V.1
  let h : W ≤ U := fun _ hx => hV hx
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
  have hc := actualHorizontalResidueGenericCoefficientOn_restrict C E k U W le_rfl h s
  rw [actualHorizontalResiduePointFibreCoordinate_eq_embedding,
    actualHorizontalResidueOpenPointEvaluation_eq_embedding,
    actualHorizontalLocalJacobianResidue,hc,map_div₀]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
