import FaltingsOriginalReceivingPositiveLifts
import FaltingsOriginalReceivingAugmented
import FaltingsOriginalRectangleConnectingApplication

/-! CHECKED COMPONENT SOURCE exact original rectangle connecting consumer. The augmentation
input, b′ and c′ are the actual retained unit/tensor images. Its equations and
closedness are supplied by their producers, not assumed. No final δ-square claim. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
local instance (Z : Type) [TopologicalSpace Z] :
    HasSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology Z) (D := AddCommGrpCat.{0})
local instance (Z : Type) [TopologicalSpace Z] :
    HasWeakSheafify (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (Z : TopCat.{0}) : Abelian (Z.Sheaf AddCommGrpCat.{0}) :=
  CategoryTheory.sheafIsAbelian (J := _root_.Opens.grothendieckTopology Z)
    (D := AddCommGrpCat.{0})
local instance (Z : TopCat.{0}) : HasExt.{0} (Z.Sheaf AddCommGrpCat.{0}) :=
  inferInstanceAs (HasExt.{0} (CategoryTheory.Sheaf
    (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0}))

/-- Instantiate the existing standard localization on the actual sheaf category,
including the concrete carrier spelling produced by `abelianKernelSequence`. -/
local instance (Z : Type) [TopologicalSpace Z] :
    HasDerivedCategory.{1} (CategoryTheory.Sheaf
      (_root_.Opens.grothendieckTopology Z) AddCommGrpCat.{0}) :=
  HasDerivedCategory.standard _


local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)

local macro "embeddingScalarRing" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingScalarRing)

local macro "originalPositiveLift%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalPositiveTensorLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticPositiveTensorLift)

local macro "originalDirectRow%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalConnectingDirectRow
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticDirectInsertionRowMorphism)

local macro "originalReceivingPositive%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingPositiveLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingPositiveLifts)

local macro "originalReceivingClosed%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingPositiveLifts
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingPositiveClosed)

local macro "originalReceivingAugmented%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalReceivingAugmented
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalReceivingAugmented)

local macro "originalRectangleConnecting%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalRectangleConnectingApplication
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticOriginalRectangleConnectingClass)

/-- Forgetting the original module pushforward agrees with the original
abelian-sheaf pushforward, checked before any arithmetic data is substituted. -/
private theorem originalModuleAbPushforwardFunctor {X Y : Scheme.{0}} (i : X ⟶ Y) :
    Scheme.Modules.pushforward i ⋙ ArithCoh.TwistGeneration.moduleSheafToAb Y =
      ArithCoh.TwistGeneration.moduleSheafToAb X ⋙
        TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base := rfl

/-- Transport the cochain arrow's actual codomain before inserting the
arithmetic module. Its underlying original morphism is unchanged. -/
private def originalModuleAbPushforward_hom {X Y : Scheme.{0}}
    (i : X ⟶ Y) (M : X.Modules)
    {A : CategoryTheory.Sheaf (_root_.Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (a : A ⟶ (ArithCoh.TwistGeneration.moduleSheafToAb Y).obj
      ((Scheme.Modules.pushforward i).obj M)) :
    A ⟶ (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base).obj
      ((ArithCoh.TwistGeneration.moduleSheafToAb X).obj M) := a

private theorem originalModuleAbPushforward_closed {X Y : Scheme.{0}}
    (i : X ⟶ Y) (M : X.Modules)
    {A B : CategoryTheory.Sheaf (_root_.Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (d : A ⟶ B)
    (c : B ⟶ (ArithCoh.TwistGeneration.moduleSheafToAb Y).obj
      ((Scheme.Modules.pushforward i).obj M)) (h : d ≫ c = 0) :
    d ≫ originalModuleAbPushforward_hom i M c = 0 := h

/-- The same functor comparison on the one composed-arrow equation needed by
both squares of the receiving row. All data here is abstract. -/
private theorem originalModuleAbPushforward_comp_eq {X Y : Scheme.{0}}
    (i : X ⟶ Y) {M N : X.Modules} (f : M ⟶ N)
    {A B : CategoryTheory.Sheaf (_root_.Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (d : A ⟶ B)
    (b : A ⟶ (ArithCoh.TwistGeneration.moduleSheafToAb Y).obj
      ((Scheme.Modules.pushforward i).obj M))
    (a : B ⟶ (ArithCoh.TwistGeneration.moduleSheafToAb Y).obj
      ((Scheme.Modules.pushforward i).obj N))
    (h : b ≫ (ArithCoh.TwistGeneration.moduleSheafToAb Y).map
      ((Scheme.Modules.pushforward i).map f) = d ≫ a) :
    originalModuleAbPushforward_hom i M b ≫
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base).map
        ((ArithCoh.TwistGeneration.moduleSheafToAb X).map f) =
      d ≫ originalModuleAbPushforward_hom i N a := h

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

open CategoryTheory.Abelian

/-- Exactness of the literal module-pushforward/forget row, obtained from
its SAME abelian-pushforward row by the abstract functor/map rfl equality.
Only abstract schemes and an abstract short complex occur in this proof. -/
private theorem originalModuleAbPushforward_shortExact {X Y : Scheme.{0}}
    (i : X ⟶ Y) [IsClosedImmersion i] (S : ShortComplex X.Modules)
    (hS : S.ShortExact) :
    ((S.map (Scheme.Modules.pushforward i)).map
      (ArithCoh.TwistGeneration.moduleSheafToAb Y)).ShortExact := by
  let R := TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
  letI : PreservesLimits R :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
  letI : R.Additive := Functor.additive_of_preserves_binary_products R
  letI : PreservesFiniteColimits R :=
    pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
  have hrow : (S.map (Scheme.Modules.pushforward i)).map
      (ArithCoh.TwistGeneration.moduleSheafToAb Y) =
      (S.map (ArithCoh.TwistGeneration.moduleSheafToAb X)).map R := rfl
  rw [hrow]
  exact (hS.map_of_exact (ArithCoh.TwistGeneration.moduleSheafToAb X)).map_of_exact R

/-- EXACT literal receiver of aT, b′ and c′, with the same map association.
The row is not respelled as an abelian pushforward at the concrete call site. -/
private def originalRectangleTargetRow
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) :
    ShortComplex (CategoryTheory.Sheaf
      (_root_.Opens.grothendieckTopology (directComplexFibre C σ)) AddCommGrpCat.{0}) :=
  ((insertionSequence (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)).map
    (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom)).map
      (ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ))

private theorem originalRectangleTargetRow_shortExact
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalRectangleTargetRow C σ E N).ShortExact := by
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
  exact originalModuleAbPushforward_shortExact (complexFibreDirectIso C σ).hom
    (insertionSequence q M) (ArithCoh.TwistGeneration.kernelSequence_shortExact _)

private def originalRectangleTargetCover :
    ArithCoh.SheafCech.OpenSys (TopCat.of (directComplexFibre C σ)) (Fin (C.dimension + 1)) :=
  RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤

local macro "arithmeticStandardOpens_cov" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_cov)

private theorem originalRectangleTargetCover_cov :
    (originalRectangleTargetCover C σ).O ∅ ≤
      ⨆ k, (originalRectangleTargetCover C σ).O {k} :=
  RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤

/-- The accepted original rectangle proof body on explicitly named SAME data.
This interface eliminates only the long instance-let telescope at application. -/
private theorem originalRectangleConnecting_sameRow
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (a : ArithCoh.CechRes.K (originalRectangleTargetCover C σ) 0 ⟶
      (originalRectangleTargetRow C σ E N).X₃)
    (b : ArithCoh.CechRes.K (originalRectangleTargetCover C σ) 1 ⟶
      (originalRectangleTargetRow C σ E N).X₂)
    (c : ArithCoh.CechRes.K (originalRectangleTargetCover C σ) 2 ⟶
      (originalRectangleTargetRow C σ E N).X₁)
    (hc : ArithCoh.CechRes.dK (originalRectangleTargetCover C σ) 2 ≫ c = 0)
    (hcb : c ≫ (originalRectangleTargetRow C σ E N).f =
      ArithCoh.CechRes.dK (originalRectangleTargetCover C σ) 1 ≫ b)
    (hba : b ≫ (originalRectangleTargetRow C σ E N).g =
      ArithCoh.CechRes.dK (originalRectangleTargetCover C σ) 0 ≫ a) :
    ArithCoh.CechRes.cechClassHom (originalRectangleTargetCover C σ)
      (originalRectangleTargetCover_cov C σ) 0 c hc =
    (CategoryTheory.Abelian.Ext.mk₀
      ((ArithCoh.CechRes.k0Iso (originalRectangleTargetCover C σ)).hom ≫ a)).comp
        (originalRectangleTargetRow_shortExact C σ E N hN).extClass (zero_add 1) := by
  let T := originalRectangleTargetRow C σ E N
  let hT := originalRectangleTargetRow_shortExact C σ E N hN
  let O := originalRectangleTargetCover C σ
  let hcov := originalRectangleTargetCover_cov C σ
  let P := ArithCoh.CechRes.K O
  let d := ArithCoh.CechRes.dK O
  let dd := ArithCoh.CechRes.dK_dK O
  let hepi := ArithCoh.CechRes.epi_π O hcov
  let l := ExtRes.lift P d dd hepi 1 c
    (ExtRes.ι_comp_eq_zero P d dd hepi 0 c hc)
  have hleft : ExtRes.ι P d dd 0 ≫ b = l ≫ T.f := by
    letI := hepi 1
    apply (cancel_epi (ExtRes.π P d dd 1)).1
    rw [← Category.assoc, ExtRes.π_ι]
    rw [← Category.assoc]
    change d 1 ≫ b = (ExtRes.π P d dd 1 ≫ l) ≫ T.f
    rw [ExtRes.π_lift]
    exact hcb.symm
  let t : ExtRes.S P d dd 0 ⟶ T :=
    { τ₁ := l
      τ₂ := b
      τ₃ := a
      comm₁₂ := hleft.symm
      comm₂₃ := hba }
  have hn := ArithCoh.SheafCoh.extClass_naturality
    (ExtRes.S_shortExact P d dd hepi 0) hT t
  have hres : ExtRes.extMap P d dd hepi 0 c hc =
      (Ext.mk₀ a).comp hT.extClass (zero_add 1) := by
    simpa only [ExtRes.extMap, ExtRes.Φ, ExtRes.E, Ext.mk₀_id_comp] using hn
  delta ArithCoh.CechRes.cechClassHom
  rw [hres, ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]


/-- The SAME actual quotient augmentation, named before the final
connecting application so it is checked under its own unchanged budget. -/
private def originalRectangleReceivingA
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (aσ : embeddingScalarRing)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ modAb (restrictQuot E.ι N)) :
    ArithCoh.CechRes.K (originalRectangleTargetCover C σ) 0 ⟶
      (originalRectangleTargetRow C σ E N).X₃ :=
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let O := arithmeticStandardOpens C
  let O' := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ) O ⊤
  let j := RelativeRectangle.first C.f (complexArithmeticBaseMap K σ)
  let p := RelativeRectangle.projection C.f (complexArithmeticBaseMap K σ)
  let Q := restrictQuot E.ι N
  let T := (insertionSequence (arithmeticComplexSupportInclusion C σ E)
    (complexLine C σ N)).map (Scheme.Modules.pushforward (complexFibreDirectIso C σ).hom)
  let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
  let φ := originalDirectRow% C σ E N
  let s := ArithCoh.CechRes.sec (O.O ∅) (modAb Q) ((ArithCoh.CechRes.k0Iso O).hom ≫ q)
  letI : Module Γ(directComplexFibre C σ, O'.O ∅)
      Γ(directComplexLine C σ Q, O'.O ∅) :=
    ((directComplexLine C σ Q).val.obj (op (O'.O ∅))).isModule
  let sD : Γ(directComplexLine C σ Q, O'.O ∅) :=
    (show Γ(directComplexFibre C σ, O'.O ∅) from
      p.appLE ⊤ (O'.O ∅) inf_le_right aσ) •
        (directComplexLine C σ Q).presheaf.map
          (homOfLE (show O'.O ∅ ≤ j ⁻¹ᵁ O.O ∅ from inf_le_left)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app Q).app (O.O ∅) s)
  let sT := φ.τ₃.app (O'.O ∅) sD
  let aT : ArithCoh.CechRes.K O' 0 ⟶ (T.map F).X₃ :=
    (ArithCoh.CechRes.k0Iso O').inv ≫
      (ArithCoh.CechRes.sec (O'.O ∅) ((T.map F).X₃)).symm sT
  aT

/-- The SAME retained positive lift and τ₂ component. -/
private def originalRectangleReceivingB
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (aσ : embeddingScalarRing)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N) :
    ArithCoh.CechRes.K (originalRectangleTargetCover C σ) 1 ⟶
      (originalRectangleTargetRow C σ E N).X₂ :=
  let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
  let φ := originalDirectRow% C σ E N
  originalPositiveLift% C σ N hN 0 aσ b ≫ F.map φ.τ₂

/-- The SAME retained positive lift and τ₁ component. -/
private def originalRectangleReceivingC
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (aσ : embeddingScalarRing)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N)) :
    ArithCoh.CechRes.K (originalRectangleTargetCover C σ) 2 ⟶
      (originalRectangleTargetRow C σ E N).X₁ :=
  let A := twistDown E.ι N
  let hA := locallyRankOne_twistDown E.ι N E.cartier hN
  let F := ArithCoh.TwistGeneration.moduleSheafToAb (directComplexFibre C σ)
  let φ := originalDirectRow% C σ E N
  originalPositiveLift% C σ A hA 1 aσ c ≫ F.map φ.τ₁

private theorem originalRectangleReceivingC_closed
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (aσ : embeddingScalarRing)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hc : ArithCoh.CechRes.dK (arithmeticStandardOpens C) 2 ≫ c = 0) :
    ArithCoh.CechRes.dK (originalRectangleTargetCover C σ) 2 ≫
      originalRectangleReceivingC C σ E N hN aσ c = 0 := by
  unfold originalRectangleReceivingC originalRectangleTargetCover
  exact originalReceivingClosed% C σ E N hN aσ c hc

private theorem originalRectangleReceivingCB
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (aσ : embeddingScalarRing)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hcb : c ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f =
      ArithCoh.CechRes.dK (arithmeticStandardOpens C) 1 ≫ b) :
    originalRectangleReceivingC C σ E N hN aσ c ≫
      (originalRectangleTargetRow C σ E N).f =
    ArithCoh.CechRes.dK (originalRectangleTargetCover C σ) 1 ≫
      originalRectangleReceivingB C σ E N hN aσ b := by
  unfold originalRectangleReceivingC originalRectangleReceivingB
    originalRectangleTargetRow originalRectangleTargetCover
  exact (originalReceivingPositive% C σ E N hN aσ b c hcb).1

private theorem originalRectangleReceivingBA
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (aσ : embeddingScalarRing)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ modAb (restrictQuot E.ι N))
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (hbq : b ≫ (SheafOfModules.toSheaf _).map (insertionSequence E.ι N).g =
      ArithCoh.CechRes.dK (arithmeticStandardOpens C) 0 ≫ q) :
    originalRectangleReceivingB C σ E N hN aσ b ≫
      (originalRectangleTargetRow C σ E N).g =
    ArithCoh.CechRes.dK (originalRectangleTargetCover C σ) 0 ≫
      originalRectangleReceivingA C σ E N hN aσ q := by
  unfold originalRectangleReceivingB originalRectangleReceivingA
    originalRectangleTargetRow originalRectangleTargetCover
  exact originalReceivingAugmented% C σ E N hN aσ q b hbq

/- Freeze only the SAME checked producer applications while composing them.
The definitions remain the literal original cochains, not replacement data. -/
attribute [local irreducible] originalRectangleReceivingA originalRectangleReceivingB
  originalRectangleReceivingC originalRectangleTargetRow originalRectangleTargetCover

/-- The actual original rectangle class, with all receiving equations produced
above. This final application contains no cochain construction telescope. -/
private def arithmeticOriginalReceivingRectangleClass
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (aσ : embeddingScalarRing)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ modAb (restrictQuot E.ι N))
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hc : ArithCoh.CechRes.dK (arithmeticStandardOpens C) 2 ≫ c = 0)
    (hcb : c ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f =
      ArithCoh.CechRes.dK (arithmeticStandardOpens C) 1 ≫ b)
    (hbq : b ≫ (SheafOfModules.toSheaf _).map (insertionSequence E.ι N).g =
      ArithCoh.CechRes.dK (arithmeticStandardOpens C) 0 ≫ q) :=
  originalRectangleConnecting_sameRow C σ E N hN
    (originalRectangleReceivingA C σ E N hN aσ q)
    (originalRectangleReceivingB C σ E N hN aσ b)
    (originalRectangleReceivingC C σ E N hN aσ c)
    (originalRectangleReceivingC_closed C σ E N hN aσ c hc)
    (originalRectangleReceivingCB C σ E N hN aσ b c hcb)
    (originalRectangleReceivingBA C σ E N hN aσ q b hbq)


#print axioms originalModuleAbPushforward_shortExact
#print axioms originalRectangleConnecting_sameRow
#print axioms originalModuleAbPushforwardFunctor
#print axioms originalModuleAbPushforward_comp_eq
#print axioms originalRectangleReceivingC_closed
#print axioms originalRectangleReceivingCB
#print axioms originalRectangleReceivingBA
#print axioms arithmeticOriginalReceivingRectangleClass
#check @arithmeticOriginalReceivingRectangleClass
#print arithmeticOriginalReceivingRectangleClass
end ArithCoh.Faltings.RiemannRochConstruction
