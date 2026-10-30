import FaltingsRRActualResiduePointScalarEvaluation
import RequestProject.Archimedean.ComplexFibrePointLineTransitions
import FaltingsRRActualNativeFibreDerivations
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor ArithCoh.Archimedean
open ArithCoh.Archimedean.AffineSchemePoint
open ArithCoh.Jorgenson.OmegaAdjKaehler
namespace ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar

def nativeEvaluation {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (W : X.Opens) (q : AffineSchemePoint f W) : Γ(X,W) →+* ℂ :=
  (W.topIso.inv ≫ q.val.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
private def pointScalar {X : Scheme.{0}} (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (U : X.Opens) (hr : Set.range p ⊆ (U : Set X)) : Γ(X,U) →+* ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv.hom.comp
    (p.appLE U ⊤ (fun x _ => hr ⟨x,rfl⟩)).hom

private theorem pointScalar_comp {X Y : Scheme.{0}} (f : X ⟶ Y)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U : Y.Opens)
    (hr : Set.range (p ≫ f) ⊆ (U : Set Y)) (s : Γ(Y,U)) :
    pointScalar (p ≫ f) U hr s =
      pointScalar p (f ⁻¹ᵁ U) (fun _ hx => hr (by obtain ⟨x,rfl⟩ := hx; exact ⟨x,rfl⟩))
        (f.app U s) := by
  unfold pointScalar
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((p ≫ f).appLE U ⊤ _ s) = _
  rw [Scheme.Hom.comp_appLE]
  rfl

private theorem pointScalar_restrict {X : Scheme.{0}}
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (U V : X.Opens) (hUV : U ≤ V)
    (hrU : Set.range p ⊆ (U : Set X)) (hrV : Set.range p ⊆ (V : Set X)) (s : Γ(X,V)) :
    pointScalar p U hrU (X.presheaf.map (homOfLE hUV).op s) = pointScalar p V hrV s := by
  let ht : ⊤ ≤ p ⁻¹ᵁ U := fun x _ => hrU ⟨x,rfl⟩
  have h := ConcreteCategory.congr_hom (p.map_appLE ht (homOfLE hUV).op) s
  exact congrArg (fun a => (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv a) h

private theorem pointScalar_congr {X : Scheme.{0}}
    (p q : Spec (CommRingCat.of ℂ) ⟶ X) (hp : p = q)
    (U : X.Opens) (hrp : Set.range p ⊆ (U : Set X))
    (hrq : Set.range q ⊆ (U : Set X)) (s : Γ(X,U)) :
    pointScalar p U hrp s = pointScalar q U hrq s := by
  subst q
  rfl

private theorem pointScalar_square {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : Spec (CommRingCat.of ℂ) ⟶ X) (q : Spec (CommRingCat.of ℂ) ⟶ Y)
    (hp : p ≫ f = q ≫ g) (U : Z.Opens)
    (hrp : Set.range (p ≫ f) ⊆ (U : Set Z))
    (hrq : Set.range (q ≫ g) ⊆ (U : Set Z)) (s : Γ(Z,U)) :
    pointScalar p (f ⁻¹ᵁ U) (fun _ hx => hrp (by obtain ⟨x,rfl⟩ := hx;exact ⟨x,rfl⟩)) (f.app U s) =
    pointScalar q (g ⁻¹ᵁ U) (fun _ hx => hrq (by obtain ⟨x,rfl⟩ := hx;exact ⟨x,rfl⟩)) (g.app U s) :=
  (pointScalar_comp f p U hrp s).symm.trans
    ((pointScalar_congr _ _ hp U hrp hrq s).trans (pointScalar_comp g q U hrq s))


private theorem specGamma_same : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv := by
  have hInv : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom := by
    rw [Scheme.ΓSpecIso_inv,StructureSheaf.globalSectionsIso_hom]
  apply (cancel_epi (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).mp
  rw [Iso.inv_hom_id,hInv,Iso.hom_inv_id]

private theorem pointScalar_original {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (U : X.Opens) (q : AffineSchemePoint f U)
    (a : Γ(X,U)) :
    pointScalar (q.val ≫ U.ι) U
      (by rintro _ ⟨x,rfl⟩; exact (q.val x).property) a =
    nativeEvaluation f U q a := by
  have ht : U.ι.appLE U ⊤ (fun x _ => x.property) = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE,Scheme.Opens.topIso_inv]
    congr 1
  have hq : q.val.appLE ⊤ ⊤ (fun _ _ => trivial) = q.val.appTop := by
    simp [Scheme.Hom.appLE]
  have he : (q.val ≫ U.ι).appLE U ⊤ (fun x _ => (q.val x).property) =
      U.topIso.inv ≫ q.val.appTop := by
    rw [← Scheme.Hom.appLE_comp_appLE q.val U.ι U ⊤ ⊤
      (fun x _ => x.property) (fun _ _ => trivial),ht,hq]
  change (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((q.val ≫ U.ι).appLE U ⊤ (fun x _ => (q.val x).property) a) = _
  rw [he]
  unfold nativeEvaluation
  rw [specGamma_same]
  rfl


variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)
  (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
  (hpW : (actualHorizontalResidueSupportPoint C E σ i).val default ∈ W)

def nativeSupportLift := complexRationalPointLift C.toProjectiveFlatRelativeCurve σ W
  (actualHorizontalResidueSupportPoint C E σ i) hpW

theorem nativeSupportSquare : actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι =
    ((nativeSupportLift C E σ i W hpW).val ≫ W.ι) ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ := by
  have h := congrArg Subtype.val (complexRationalPointLift_inclusion C.toProjectiveFlatRelativeCurve σ W
    (actualHorizontalResidueSupportPoint C E σ i) hpW)
  change (nativeSupportLift C E σ i W hpW).val ≫ W.ι =
    (actualHorizontalResidueSupportPoint C E σ i).val at h
  rw [h]
  exact (actualHorizontalResidueDivisorPoint_arithmetic C E σ i).symm

variable (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hWV : W ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ (C.embedding ⁻¹ᵁ V.1))

theorem nativeDivisorPoint_range (W : (complexFibre C.toProjectiveFlatRelativeCurve σ).Opens)
    (hpW : (actualHorizontalResidueSupportPoint C E σ i).val default ∈ W)
    (hWV : W ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ (C.embedding ⁻¹ᵁ V.1)) : Set.range (actualHorizontalResidueDivisorPoint C E σ i) ⊆
    (((E.ι ≫ C.embedding) ⁻¹ᵁ V.1) : Set E.D) := by
  rintro _ ⟨z,rfl⟩
  have h := congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ C.X => C.embedding (f z))
    (nativeSupportSquare C E σ i W hpW)
  change C.embedding ((actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) z) ∈ V.1
  apply (congrArg (fun y : ArithCoh.Projective.space (𝓞 K) C.dimension => y ∈ V.1) h).mpr
  exact hWV ((nativeSupportLift C E σ i W hpW).val z).property

/-- SAME actual ambient section through the produced complex/E point square. -/
theorem nativeAmbientEvaluation (r : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1)) :
    nativeEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
      (nativeSupportLift C E σ i W hpW) (ambientToFibre C σ V.1 hWV r) =
    pointScalar (actualHorizontalResidueDivisorPoint C E σ i) ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
      (nativeDivisorPoint_range C E σ i V W hpW hWV) ((E.ι ≫ C.embedding).app V.1 r) := by
  let q := nativeSupportLift C E σ i W hpW
  let p := q.val ≫ W.ι
  let pe := actualHorizontalResidueDivisorPoint C E σ i
  let U := C.embedding ⁻¹ᵁ V.1
  have hs : pe ≫ E.ι = p ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ :=
    nativeSupportSquare C E σ i W hpW
  have hp : Set.range p ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) := by
    rintro _ ⟨z,rfl⟩;exact (q.val z).property
  have hpg : Set.range (p ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⊆ (U : Set C.X) := by
    rintro _ ⟨z,rfl⟩;exact hWV (q.val z).property
  have hpe : Set.range (pe ≫ E.ι) ⊆ (U : Set C.X) := by rw [hs];exact hpg
  have hpb : Set.range p ⊆ (fibreOpen C σ V.1 : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) := by
    rintro _ ⟨z,rfl⟩;exact hWV (q.val z).property
  have he := pointScalar_square E.ι (complexFibreι C.toProjectiveFlatRelativeCurve σ) pe p hs U hpe hpg
    (C.embedding.app V.1 r)
  have hr := pointScalar_restrict p W (fibreOpen C σ V.1) hWV hp hpb
    ((complexFibreι C.toProjectiveFlatRelativeCurve σ).app U (C.embedding.app V.1 r))
  have ho := pointScalar_original (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W q
    (ambientToFibre C σ V.1 hWV r)
  exact ho.symm.trans (hr.trans he.symm)

variable (k : actualResidueFrameIndex C)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)

/-- The original native Jacobian nonvanishing,through the produced SAME support square. -/
theorem nativeJacobian_ne_zero :
    nativeEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
      (nativeSupportLift C E σ i W hpW)
      (ambientToFibre C σ V.1 hWV
        (ResidueJacobianCoordinates.ambientJacobian C k.1 k.2.1 hj ha
          (actualResidueAmbientEquation C E k V hV))) ≠ 0 := by
  let U := (E.ι ≫ C.embedding) ⁻¹ᵁ V.1
  letI : Nonempty U := ⟨⟨(actualHorizontalResidueDivisorPoint C E σ i) default,
    nativeDivisorPoint_range C E σ i V W hpW hWV ⟨default,rfl⟩⟩⟩
  rw [nativeAmbientEvaluation C E σ i W hpW V hWV]
  change actualHorizontalResidueOpenPointEvaluation C E σ i U
    (actualHorizontalResidueJacobian C E k V hV hj ha) ≠ 0
  exact actualHorizontalResidueJacobian_point_ne_zero C E k V hV hj ha σ i

/-- Vanishing of SAME arithmetic Cartier section,without a point-ideal premise. -/
theorem nativeCartier_zero :
    nativeEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
      (nativeSupportLift C E σ i W hpW)
      (ambientToFibre C σ V.1 hWV (actualResidueAmbientEquation C E k V hV)) = 0 := by
  have hz : (E.ι ≫ C.embedding).app V.1 (actualResidueAmbientEquation C E k V hV) = 0 := by
    rw [Scheme.Hom.comp_app]
    change E.ι.app (C.embedding ⁻¹ᵁ V.1)
      (C.embedding.app V.1 (actualResidueAmbientEquation C E k V hV)) = 0
    rw [actualResidueAmbientEquation_lifts]
    exact ((actualResidueCartierNativeBasis C E k _ hV) ()).property
  rw [nativeAmbientEvaluation C E σ i W hpW V hWV,hz,map_zero]


include hpW in
/-- Produced original curve-open membership for the SAME actual support square. -/
theorem nativeCurvePoint_range (U : C.X.Opens)
    (hWU : W ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ U) :
    Set.range (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) ⊆ (U : Set C.X) := by
  rw [nativeSupportSquare C E σ i W hpW]
  rintro _ ⟨z,rfl⟩
  exact hWU ((nativeSupportLift C E σ i W hpW).val z).property

/-- Curve-section scalar attachment for the actual Cartier frame unit.
Immediate consumer:original Green coefficient covariance joins SAME actual
inverse-point coordinate covariance. No point-square/evaluation premise. -/
theorem nativeCurveEvaluation (U : C.X.Opens)
    (hWU : W ≤ complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ U)
    (u : Γ(C.X,U)) :
    nativeEvaluation (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W
      (nativeSupportLift C E σ i W hpW)
      ((complexFibre C.toProjectiveFlatRelativeCurve σ).presheaf.map (homOfLE hWU).op
        ((complexFibreι C.toProjectiveFlatRelativeCurve σ).app U u)) =
    pointScalar (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι) U
      (nativeCurvePoint_range C E σ i W hpW U hWU) u := by
  let q := nativeSupportLift C E σ i W hpW
  let pc := q.val ≫ W.ι
  let pa := actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι
  have hs : pa = pc ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ := nativeSupportSquare C E σ i W hpW
  have hp : Set.range pc ⊆ (W : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) := by
    rintro _ ⟨z,rfl⟩;exact (q.val z).property
  have hpc : Set.range pc ⊆ ((complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ U) : Set (complexFibre C.toProjectiveFlatRelativeCurve σ)) := by
    rintro _ ⟨z,rfl⟩;exact hWU (q.val z).property
  have hcomp : Set.range (pc ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) ⊆ (U : Set C.X) := by
    rintro _ ⟨z,rfl⟩;exact hWU (q.val z).property
  have he := pointScalar_congr pa (pc ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ) hs U
    (nativeCurvePoint_range C E σ i W hpW U hWU) hcomp u
  have hc := pointScalar_comp (complexFibreι C.toProjectiveFlatRelativeCurve σ) pc U hcomp u
  have hr := pointScalar_restrict pc W (complexFibreι C.toProjectiveFlatRelativeCurve σ ⁻¹ᵁ U)
    hWU hp hpc ((complexFibreι C.toProjectiveFlatRelativeCurve σ).app U u)
  have ho := pointScalar_original (complexFibreMap C.toProjectiveFlatRelativeCurve σ) W q
    ((complexFibre C.toProjectiveFlatRelativeCurve σ).presheaf.map (homOfLE hWU).op
      ((complexFibreι C.toProjectiveFlatRelativeCurve σ).app U u))
  exact ho.symm.trans (hr.trans (hc.symm.trans he.symm))
end ArithCoh.Faltings.RiemannRochConstruction.NativeGreenScalar
