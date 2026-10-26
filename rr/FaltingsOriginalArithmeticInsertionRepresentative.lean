import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SheafLinearH0ExactLESCompatible
import RequestProject.TwistGeneration.KernelSequences

/- The three proof bodies below are copied unchanged from accepted prefix05
source074b5274. Only their cover references are attached to the complete original
owner using its existing private names. No comparison constructor is copied. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.SheafCech ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.ProjectiveFiniteness
open scoped TensorProduct
local macro "arithmeticStandardOpens" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens)
local macro "arithmeticStandardOpens_cov" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_cov)
local macro "arithmeticStandardOpens_affine" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticStandardOpens_affine)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
section OriginalConnectingRepresentative

open ArithCoh.CechRes CategoryTheory.Abelian

private theorem arithmeticCechConnectingRepresentative
    (S : ShortComplex (Sh C.X.toTopCat)) (hS : S.ShortExact)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ S.X₃)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ S.X₂)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ S.X₁)
    (hc : dK (arithmeticStandardOpens C) 2 ≫ c = 0)
    (hcb : c ≫ S.f = dK (arithmeticStandardOpens C) 1 ≫ b)
    (hbq : b ≫ S.g = dK (arithmeticStandardOpens C) 0 ≫ q) :
    ExtRes.extMap (ArithCoh.CechRes.K (arithmeticStandardOpens C))
      (dK (arithmeticStandardOpens C)) (dK_dK (arithmeticStandardOpens C))
      (epi_π (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C)) 0 c hc =
        (Ext.mk₀ q).comp hS.extClass (zero_add 1) := by
  let O := arithmeticStandardOpens C
  let P := ArithCoh.CechRes.K O
  let d := dK O
  let dd := dK_dK O
  let hepi := epi_π O (arithmeticStandardOpens_cov C)
  let l := ExtRes.lift P d dd hepi 1 c
    (ExtRes.ι_comp_eq_zero P d dd hepi 0 c hc)
  have hleft : ExtRes.ι P d dd 0 ≫ b = l ≫ S.f := by
    letI := hepi 1
    apply (cancel_epi (ExtRes.π P d dd 1)).1
    rw [← Category.assoc, ExtRes.π_ι]
    rw [← Category.assoc]
    change d 1 ≫ b = (ExtRes.π P d dd 1 ≫ l) ≫ S.f
    rw [ExtRes.π_lift]
    exact hcb.symm
  let t : ExtRes.S P d dd 0 ⟶ S :=
    { τ₁ := l
      τ₂ := b
      τ₃ := q
      comm₁₂ := hleft.symm
      comm₂₃ := hbq }
  have hn := extClass_naturality (ExtRes.S_shortExact P d dd hepi 0) hS t
  simpa only [ExtRes.extMap, ExtRes.Φ, ExtRes.E, Ext.mk₀_id_comp] using hn

end OriginalConnectingRepresentative

/- CHECKED COMPONENT SOURCE INSERTION FRAGMENT.
Place inside ArithCoh.Faltings.RiemannRochConstruction, after the existing
private arithmeticCechConnectingRepresentative. Its proof/owner is not copied.
Required existing imports beyond the basechange file:
  RequestProject.DRR.Divisor.RelativeCartierCore
  RequestProject.DRR.Divisor.SheafLinearH0ExactCore
  RequestProject.TwistGeneration.KernelSequences
This component passed whole-source current455 and importing audit456; it is
not a completed δ square. -/

open ArithCoh.DRR.Divisor ArithCoh.CechRes CategoryTheory.Abelian

/-- Actual affine-cover lifts for the original insertion sequence. All lift
hypotheses required by arithmeticCechConnectingRepresentative are constructed
from the original lower line's affine acyclicity and the actual exact sequence. -/
private theorem arithmeticOriginalInsertionCechLifts
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N) :
    let S := ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
    ∀ q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶ S.X₃,
      ∃ (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ S.X₂)
        (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ S.X₁),
        dK (arithmeticStandardOpens C) 2 ≫ c = 0 ∧
        c ≫ S.f = dK (arithmeticStandardOpens C) 1 ≫ b ∧
        b ≫ S.g = dK (arithmeticStandardOpens C) 0 ≫ q := by
  let S := ArithCoh.TwistGeneration.abelianKernelSequence
    ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)
  dsimp only
  intro q
  have hS : S.ShortExact := by
    haveI := closedImmersion_unit_epi E.ι N hN
    exact ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _
  letI := hS.mono_f
  let A := twistDown E.ι N
  have hA : LocallyRankOne A := locallyRankOne_twistDown E.ι N E.cartier hN
  letI : A.IsQuasicoherent := isQuasicoherent_of_localRankOneFrames A hA
  have hacyc : ∀ I : Finset (Fin (C.dimension + 1)), I.Nonempty →
      ∀ j, 0 < j → Subsingleton (S.X₁.H' j ((arithmeticStandardOpens C).O I)) := by
    intro I hI j hj
    exact affine_Hq_subsingleton_of_isQuasicoherent A
      (arithmeticStandardOpens_affine C I hI) j hj
  let O := arithmeticStandardOpens C
  have hzero : (Ext.mk₀ (dK O 0 ≫ q)).comp hS.extClass (zero_add 1) = 0 :=
    ArithCoh.CechRes.ext_K_eq_zero O hacyc 0 1 (by decide) _
  obtain ⟨b₀, hb₀⟩ := Ext.covariant_sequence_exact₃ (ArithCoh.CechRes.K O 1)
    hS (Ext.mk₀ (dK O 0 ≫ q)) (zero_add 1) hzero
  obtain ⟨b, hb⟩ := (Ext.mk₀_bijective (ArithCoh.CechRes.K O 1) S.X₂).2 b₀
  have hbq : b ≫ S.g = dK O 0 ≫ q := by
    apply (Ext.mk₀_bijective (ArithCoh.CechRes.K O 1) S.X₃).1
    rw [← Ext.mk₀_comp_mk₀, hb]
    exact hb₀
  have hz : (dK O 1 ≫ b) ≫ S.g = 0 := by
    rw [Category.assoc, hbq, ← Category.assoc, dK_dK, zero_comp]
  let c := hS.exact.lift (dK O 1 ≫ b) hz
  have hcb : c ≫ S.f = dK O 1 ≫ b := hS.exact.lift_f _ _
  have hc : dK O 2 ≫ c = 0 := by
    apply (cancel_mono S.f).1
    rw [zero_comp, Category.assoc, hcb, ← Category.assoc, dK_dK, zero_comp]
  exact ⟨b, c, hc, hcb, hbq⟩

/- The δ-transport continuation must apply the existing representative theorem
above to these actual lifts, then their ORIGINAL tensor/unit images. The
remaining class-projection and quotient endpoint equalities must be proved;
no equality or IsIso κ premise is inserted here. -/

/-- The original representative theorem, now on the actual insertion and with
its degree-zero free-Yoneda augmentation retained. -/
private theorem arithmeticOriginalInsertionCechClass
    (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
    (q : ArithCoh.CechRes.K (arithmeticStandardOpens C) 0 ⟶
      (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).X₃)
    (b : ArithCoh.CechRes.K (arithmeticStandardOpens C) 1 ⟶ modAb N)
    (c : ArithCoh.CechRes.K (arithmeticStandardOpens C) 2 ⟶ modAb (twistDown E.ι N))
    (hc : dK (arithmeticStandardOpens C) 2 ≫ c = 0)
    (hcb : c ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f =
      dK (arithmeticStandardOpens C) 1 ≫ b)
    (hbq : b ≫ (ArithCoh.TwistGeneration.abelianKernelSequence
        ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g =
      dK (arithmeticStandardOpens C) 0 ≫ q) :
    letI := closedImmersion_unit_epi E.ι N hN
    cechClassHom (arithmeticStandardOpens C) (arithmeticStandardOpens_cov C) 0 c hc =
      (Ext.mk₀ ((k0Iso (arithmeticStandardOpens C)).hom ≫ q)).comp
        (ArithCoh.TwistGeneration.abelianKernelSequence_shortExact
          ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).extClass
        (zero_add 1) := by
  letI := closedImmersion_unit_epi E.ι N hN
  rw [cechClassHom, arithmeticCechConnectingRepresentative C _
    (ArithCoh.TwistGeneration.abelianKernelSequence_shortExact _) q b c hc hcb hbq,
    ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]


#print axioms arithmeticCechConnectingRepresentative
#print axioms arithmeticOriginalInsertionCechLifts
#print axioms arithmeticOriginalInsertionCechClass
end ArithCoh.Faltings.RiemannRochConstruction
