import FaltingsRRActualAdjunctionPointPairings
import FaltingsRROriginalIdealSerrePairingNaturality
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization

/-! PRIVATE SOURCE / UNCOMPILED. The two outer adjoint equations of the
literal original complex insertion rows. The scalar kernel coordinate is
EXACTLY originalAdjunctionScalarKernelIso, not a replacement isomorphism.
The dual coordinate is EXACTLY the existing S6 ideal-kernel factor. The
only geometric naturality used is the existing S6 naturality for I -> O,
attached to the official original pairings in the imported application.
No commutation, sign, pairing, metric or determinant equality is a premise.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "outerLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section ActualUnitCoordinate
variable {X : Scheme.{0}}
local instance : MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
  PresheafOfModules.monoidalCategory (R := X.presheaf)

private theorem adjunctionRightUnit_section (F : X.Modules) (W : X.Opens)
    (a : Γ(F,W)) (b : Γ(X,W)) :
    (sheafTensorRightUnitIso F).hom.app W
      (sheafTensorSection F (SheafOfModules.unit X.ringCatSheaf) W
        (a ⊗ₜ[Γ(X,W)] b)) = b • a := by
  rw [sheafTensorSection_post]
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
  let r := (MonoidalCategory.rightUnitor F.val).hom
  have hu : sheafTensorHomEquiv F (SheafOfModules.unit X.ringCatSheaf) F
      (sheafTensorRightUnitIso F).hom = r := by
    change adj.homEquiv _ _
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map r ≫
        adj.counit.app F) = r
    rw [← adj.homEquiv_counit]
    exact (adj.homEquiv _ _).apply_symm_apply r
  rw [hu]
  change (TensorProduct.rid (Γ(X,W)) (Γ(F,W))) (a ⊗ₜ[Γ(X,W)] b) = b • a
  exact TensorProduct.rid_tmul a b
end ActualUnitCoordinate

section ActualKernelArrows
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
local notation "I" => immersionIdealSheaf E.ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "SO" => arithmeticSerreTarget C O hO

/-- Exact tensor-unit normalization of the scalar kernel coordinate used
inside the actual arithmetic adjunction determinant composite. -/
private theorem originalAdjunctionScalarKernel_inv_inclusion :
    (originalAdjunctionScalarKernelIso C E hO).inv ≫
      (insertionSequence E.ι O).f = immersionIdealInclusion E.ι := by
  let t := twistDownIdealTensorIso E.ι O hO
  let r := sheafTensorRightUnitIso I
  have ht : r.hom ≫ immersionIdealInclusion E.ι =
      t.hom ≫ (insertionSequence E.ι O).f := by
    apply sheafTensorSection_hom_ext
    intro W a b
    change (immersionIdealInclusion E.ι).app W
      (r.hom.app W (sheafTensorSection I O W (a ⊗ₜ[Γ(C.X,W)] b))) = _
    rw [adjunctionRightUnit_section]
    rw [Scheme.Modules.Hom.app_smul]
    rw [twistDownIdealTensorIso_section_mul]
    change b * (immersionIdealInclusion E.ι).app W a =
      (immersionIdealInclusion E.ι).app W a * b
    exact mul_comm _ _
  change (r.inv ≫ t.hom) ≫ (insertionSequence E.ι O).f = _
  rw [Category.assoc, ← ht]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem originalAdjunctionDualKernel_hom_inclusion :
    (originalAdjunctionDualKernelIso C E hO).hom ≫
      (insertionSequence E.ι SI).f =
    arithmeticSerreTargetMap C E.cartier hO (immersionIdealInclusion E.ι) := by
  exact arithmeticSerreTargetIdealKernelMap_comp_inclusion C E.ι E.cartier

variable (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "PB" => Scheme.Modules.pullback (complexFibreι C₀ σ)
local notation "φ" => baseHom (complexFibreMap C₀ σ)
local notation "qE" => arithmeticComplexSupportInclusion C₀ σ E
local notation "S0" => insertionSequence qE (complexLine C₀ σ O)
local notation "S1" => insertionSequence qE (complexLine C₀ σ SI)

private theorem originalAdjunctionScalarPointArrow (q : ℕ)
    (x : HR φ (complexLine C₀ σ I) q) :
    PointPair.seqF φ S0 q
      (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ σ E O) q
        (cohomologyEquiv φ ((PB).mapIso
          (originalAdjunctionScalarKernelIso C E hO).symm) q x)) =
    cohomologyLinearMap φ ((PB).map (immersionIdealInclusion E.ι)) q x := by
  have hs : (PB).map (originalAdjunctionScalarKernelIso C E hO).inv ≫
      arithmeticOriginalKernelSheafMap C₀ σ E O ≫ (S0).f =
      (PB).map (immersionIdealInclusion E.ι) := by
    rw [arithmeticOriginalKernelSheafMap_inclusion, ← (PB).map_comp,
      originalAdjunctionScalarKernel_inv_inclusion]
  have h := congrArg (fun f => cohomologyLinearMap φ f q x) hs
  simpa only [PointPair.moduleMap_comp, LinearMap.comp_apply,
    PointPair.seqF, cohomologyEquiv] using h

private theorem originalAdjunctionDualPointArrow (q : ℕ)
    (x : HR φ (complexLine C₀ σ SO) q) :
    PointPair.seqF φ S1 q
      (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C₀ σ E SI) q
        (cohomologyEquiv φ ((PB).mapIso
          (originalAdjunctionDualKernelIso C E hO)) q x)) =
    cohomologyLinearMap φ
      ((PB).map (arithmeticSerreTargetMap C E.cartier hO
        (immersionIdealInclusion E.ι))) q x := by
  have hs : (PB).map (originalAdjunctionDualKernelIso C E hO).hom ≫
      arithmeticOriginalKernelSheafMap C₀ σ E SI ≫ (S1).f =
      (PB).map (arithmeticSerreTargetMap C E.cartier hO
        (immersionIdealInclusion E.ι)) := by
    rw [arithmeticOriginalKernelSheafMap_inclusion, ← (PB).map_comp,
      originalAdjunctionDualKernel_hom_inclusion]
  have h := congrArg (fun f => cohomologyLinearMap φ f q x) hs
  simpa only [PointPair.moduleMap_comp, LinearMap.comp_apply,
    PointPair.seqF, cohomologyEquiv] using h
end ActualKernelArrows

section OriginalOuterRows
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (w : InfinitePlace K)
  (p : (outerLines% actualRRPrime) C.toProjectiveFlatRelativeCurve)
  (hp : (C.f p.1).asIdeal = ⊥)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "E" => (outerLines% actualRRHorizontalCartier) C₀ hregular hdim p hp
local notation "I" => immersionIdealSheaf (E).ι
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "hO" => locallyRankOne_unit C.X
local notation "SI" => arithmeticSerreTarget C I (E).cartier
local notation "SO" => arithmeticSerreTarget C O hO
local notation "φ" => baseHom (complexFibreMap C₀ w.embedding)
local notation "qE" => arithmeticComplexSupportInclusion C₀ w.embedding E
local notation "S0" => insertionSequence qE (complexLine C₀ w.embedding O)
local notation "S1" => insertionSequence qE (complexLine C₀ w.embedding SI)
local notation "i0" => originalAdjunctionIdealPointKernel0 C hregular hdim w p hp
local notation "i1" => originalAdjunctionIdealPointKernel1 C hregular hdim w p hp
local notation "s0" => originalAdjunctionDualPointKernel0 C hregular hdim w p hp
local notation "s1" => originalAdjunctionDualPointKernel1 C hregular hdim w p hp
local notation "PA0" => originalAdjunctionPointPairA0 C hregular hdim w p hp
local notation "PB0" => originalAdjunctionPointPairB0 C hregular hdim w p hp
local notation "PA1" => originalAdjunctionPointPairA1 C hregular hdim w p hp
local notation "PB1" => originalAdjunctionPointPairB1 C hregular hdim w p hp

/-- The exact outer sign is +1, obtained before taking norms. The dummy
linear-equivalence argument retains the literal original carrier parameters. -/
def originalAdjunctionPointPair_f_exponent : ℕ := (fun _ : HR φ (S0).X₁ 0 ≃ₗ[ℂ]
    HR φ (S0).X₁ 0 => 0) ((i0).symm.trans i0)
def originalAdjunctionPointPair_h_exponent : ℕ := (fun _ : HR φ (S0).X₁ 1 ≃ₗ[ℂ]
    HR φ (S0).X₁ 1 => 0) ((i1).symm.trans i1)

/-- The literal f/h' square, with the actual kernel equivalences. -/
theorem originalAdjunctionPointPair_f_adjoint
    (y : HR φ (S1).X₁ 1) (x : HR φ (S0).X₁ 0) :
    PB0 y (PointPair.seqF φ S0 0 x) =
      (-1 : ℂ) ^ originalAdjunctionPointPair_f_exponent C hregular hdim w p hp *
        PA0 (PointPair.seqF φ S1 1 y) x := by
  obtain ⟨x,rfl⟩ := (i0).surjective x
  obtain ⟨y,rfl⟩ := (s1).surjective y
  simp only [originalAdjunctionPointPair_f_exponent, pow_zero, one_mul,
    originalAdjunctionPointPairA0, originalAdjunctionPointPairB0,
    LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply]
  change originalPointSerrePairing0 C O hO w.embedding y
      (PointPair.seqF φ S0 0 (i0 x)) =
    originalPointSerrePairing0 C I (E).cartier w.embedding
      (PointPair.seqF φ S1 1 (s1 y)) x
  rw [show PointPair.seqF φ S0 0 (i0 x) = _ from
      originalAdjunctionScalarPointArrow C E w.embedding 0 x,
    show PointPair.seqF φ S1 1 (s1 y) = _ from
      originalAdjunctionDualPointArrow C E w.embedding 1 y]
  exact (originalPointSerrePairing0_idealInclusion C E w.embedding y x).symm

/-- The literal h/f' square, retaining full H1 on the scalar row. -/
theorem originalAdjunctionPointPair_h_adjoint
    (y : HR φ (S1).X₁ 0) (x : HR φ (S0).X₁ 1) :
    PA1 (PointPair.seqF φ S1 0 y) x =
      (-1 : ℂ) ^ originalAdjunctionPointPair_h_exponent C hregular hdim w p hp *
        PB1 y (PointPair.seqF φ S0 1 x) := by
  obtain ⟨x,rfl⟩ := (i1).surjective x
  obtain ⟨y,rfl⟩ := (s0).surjective y
  simp only [originalAdjunctionPointPair_h_exponent, pow_zero, one_mul,
    originalAdjunctionPointPairA1, originalAdjunctionPointPairB1,
    LinearEquiv.trans_apply, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply]
  change originalPointSerrePairing1 C I (E).cartier w.embedding
      (PointPair.seqF φ S1 0 (s0 y)) x =
    originalPointSerrePairing1 C O hO w.embedding y
      (PointPair.seqF φ S0 1 (i1 x))
  rw [show PointPair.seqF φ S1 0 (s0 y) = _ from
      originalAdjunctionDualPointArrow C E w.embedding 0 y,
    show PointPair.seqF φ S0 1 (i1 x) = _ from
      originalAdjunctionScalarPointArrow C E w.embedding 1 x]
  exact originalPointSerrePairing1_idealInclusion C E w.embedding y x
end OriginalOuterRows
end ArithCoh.Faltings.RiemannRochConstruction
