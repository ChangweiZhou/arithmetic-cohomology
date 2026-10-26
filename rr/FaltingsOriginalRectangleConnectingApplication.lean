import FaltingsRROriginalQuotientDefinitions
import FaltingsRiemannRochBaseChange
import RequestProject.ClosedImmersion.DerivedTransport
import RequestProject.DRR.Divisor.SheafLinearH0ExactLESCompatible
import RequestProject.TwistGeneration.KernelSequences

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda

namespace ArithCoh.Faltings.RiemannRochConstruction
/-- The same local sheafification/abelian instances used by DerivedTransport,
restored here because that owner's local instances are not exported. -/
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

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "arithmeticStandardOpens_cov" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_cov)
open CategoryTheory.Abelian ArithCoh.DRR.Divisor

/- CHECKED COMPONENT SOURCE actual target-cover application. This is not the arithmetic δ
square. Append after the actual direct-row owner, inside its original namespace.
The input lifts are the literal tensor/unit images to be supplied by the original
Cech transport. No κ-isomorphism or connecting-compatibility premise is used. -/

/-- The existing ExtRes construction evaluated on the one literal receiving row
and rectangle cover. The arithmetic representative owner remains unchanged. -/
private theorem arithmeticOriginalRectangleConnectingClass
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    let q := arithmeticComplexSupportInclusion C σ E
    let M := complexLine C σ N
    letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
    let S := ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M)
    let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
    let i := (complexFibreDirectIso C σ).hom
    let R := TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
    letI : PreservesLimits R :=
      (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
    letI : R.Additive := Functor.additive_of_preserves_binary_products R
    letI : PreservesFiniteColimits R :=
      pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
    let T := S.map R
    let O := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) ⊤
    let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
      (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤
    ∀ (a : ArithCoh.CechRes.K O 0 ⟶ T.X₃)
      (b : ArithCoh.CechRes.K O 1 ⟶ T.X₂)
      (c : ArithCoh.CechRes.K O 2 ⟶ T.X₁)
      (hc : ArithCoh.CechRes.dK O 2 ≫ c = 0),
      c ≫ T.f = ArithCoh.CechRes.dK O 1 ≫ b →
      b ≫ T.g = ArithCoh.CechRes.dK O 0 ≫ a →
      ArithCoh.CechRes.cechClassHom O hcov 0 c hc =
        (Ext.mk₀ ((ArithCoh.CechRes.k0Iso O).hom ≫ a)).comp
          (hS.map_of_exact R).extClass (zero_add 1) := by
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  letI := closedImmersion_unit_epi q M (complexLine_locallyRankOne C σ N hN)
  let S := ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M)
  let hS : S.ShortExact := ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
  let i := (complexFibreDirectIso C σ).hom
  let R := TopCat.Sheaf.pushforward AddCommGrpCat.{0} i.base
  letI : PreservesLimits R :=
    (TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{0} i.base).rightAdjoint_preservesLimits
  letI : R.Additive := Functor.additive_of_preserves_binary_products R
  letI : PreservesFiniteColimits R :=
    pushforwardAb_preservesFiniteColimits i.base i.isClosedEmbedding
  let T := S.map R
  let hT : T.ShortExact := hS.map_of_exact R
  let O := RelativeCech.rectangleOpenSys C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) ⊤
  let hcov := RelativeCech.rectangleOpenSys_cov C.f (complexArithmeticBaseMap K σ)
    (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) ⊤
  dsimp only
  intro a b c hc hcb hba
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

#print axioms arithmeticOriginalRectangleConnectingClass
end ArithCoh.Faltings.RiemannRochConstruction
