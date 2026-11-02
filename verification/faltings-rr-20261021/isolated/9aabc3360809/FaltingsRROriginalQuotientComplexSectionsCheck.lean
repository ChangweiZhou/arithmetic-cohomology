import FaltingsRROriginalQuotientDefinitions
import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.Archimedean.OriginalPullbackUnitNaturality
import RequestProject.TwistGeneration.KernelLinearSequencesCore

/-! Exact finite-support component of arithmetic RR.  This file constructs
H0 base change for the original supported restriction quotient using its
actual affine support, and retains the original restriction-unit sections.
It does not assert an unproved global base-change isomorphism of quotient sheaves. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
open ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction
-- Exact private name in the existing accepted original base-change artifact.
local macro "originalEmbeddingTensorScalarIso" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRiemannRochBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.embeddingTensorScalarIso)
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

/-- The actual affine tensor map on the finite support. -/
private def arithmeticSupportTensorSections (N : C.X.Modules) (hN : LocallyRankOne N) :
    let L := (Scheme.Modules.pullback E.ι).obj N
    let Dσ := arithmeticComplexSupport C σ E
    let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
    let B := Γ(Spec (CommRingCat.of ℂ), ⊤)
    letI := (E.ι ≫ C.f).sectionsAlgebra (⊤ : E.D.Opens)
    letI := (complexArithmeticBaseMap K σ).sectionsAlgebra
      (⊤ : (Spec (CommRingCat.of ℂ)).Opens)
    letI : Module (𝓞 K) Γ(L, ⊤) := Module.compHom _ (algebraMap (𝓞 K) Γ(E.D, ⊤))
    letI : Module B Γ(Lσ, ⊤) :=
      Module.compHom _ (arithmeticComplexSupportMap C σ E).appTop.hom
    (B ⊗[𝓞 K] Γ(L, ⊤)) ≃ₗ[B] Γ(Lσ, ⊤) := by
  dsimp only
  let L := (Scheme.Modules.pullback E.ι).obj N
  letI : (L.restrict (isAffineOpen_top E.D).fromSpec).IsQuasicoherent := by
    haveI : ((Scheme.Modules.pullback (isAffineOpen_top E.D).fromSpec).obj L).IsQuasicoherent :=
      isQuasicoherent_of_localRankOneFrames _
        (pullback_locallyRankOne (isAffineOpen_top E.D).fromSpec L
          (pullback_locallyRankOne E.ι N hN))
    exact (SheafOfModules.isQuasicoherent (Spec Γ(E.D, ⊤)).ringCatSheaf).prop_of_iso
      (((Scheme.Modules.restrictFunctorIsoPullback
        (isAffineOpen_top E.D).fromSpec).app L).symm) inferInstance
  let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
  let pσ := arithmeticComplexSupportMap C σ E
  let B := Γ(Spec (CommRingCat.of ℂ), ⊤)
  letI := (E.ι ≫ C.f).sectionsAlgebra (⊤ : E.D.Opens)
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra
    (⊤ : (Spec (CommRingCat.of ℂ)).Opens)
  letI : Module (𝓞 K) Γ(L, ⊤) := Module.compHom _ (algebraMap (𝓞 K) Γ(E.D, ⊤))
  let T (U : (arithmeticComplexSupport C σ E).Opens) : Type :=
    letI : Module B Γ(Lσ, U) := Module.compHom _
      (pσ.appLE ⊤ U (by simpa only [Scheme.Hom.preimage_top] using (le_top : U ≤ ⊤))).hom
    (B ⊗[𝓞 K] Γ(L, ⊤)) ≃ₗ[B] Γ(Lσ, U)
  have e : T (RelativeRectangle.rectangle (E.ι ≫ C.f)
      (complexArithmeticBaseMap K σ) ⊤ ⊤) :=
    RelativeRectangle.tensorModuleEquiv (E.ι ≫ C.f)
      (complexArithmeticBaseMap K σ) L ⊤ (isAffineOpen_top E.D)
        ⊤ (isAffineOpen_top (Spec (CommRingCat.of ℂ)))
  have htop : RelativeRectangle.rectangle (E.ι ≫ C.f)
      (complexArithmeticBaseMap K σ) ⊤ ⊤ = ⊤ := by
    simp only [RelativeRectangle.rectangle, Scheme.Hom.preimage_top, inf_idem]
  have eTop : T ⊤ := htop ▸ e
  letI : Module B Γ(Lσ, ⊤) := Module.compHom _
    (pσ.appLE ⊤ ⊤ (by simpa only [Scheme.Hom.preimage_top] using
      (le_top : (⊤ : (arithmeticComplexSupport C σ E).Opens) ≤ ⊤))).hom
  let a : (B ⊗[𝓞 K] Γ(L, ⊤)) ≃+ Γ(Lσ, ⊤) := eTop.toAddEquiv
  have ha (r : B) (x : B ⊗[𝓞 K] Γ(L, ⊤)) :
      a (r • x) = pσ.appTop.hom r • a x := by
    have hm := eTop.map_smul r x
    let hp : (⊤ : (arithmeticComplexSupport C σ E).Opens) ≤ pσ ⁻¹ᵁ ⊤ := by
      simpa only [Scheme.Hom.preimage_top] using
        (le_top : (⊤ : (arithmeticComplexSupport C σ E).Opens) ≤ ⊤)
    have hs : pσ.appLE ⊤ ⊤ hp = pσ.appTop :=
      Scheme.Hom.appLE_eq_app pσ
    change a (r • x) = (pσ.appLE ⊤ ⊤ hp).hom r • a x at hm
    rw [hs] at hm
    exact hm
  letI : Module B Γ(Lσ, ⊤) := Module.compHom _ pσ.appTop.hom
  exact { a with map_smul' := ha }

private def arithmeticSupportComplexSections (N : C.X.Modules) (hN : LocallyRankOne N) :
    let L := (Scheme.Modules.pullback E.ι).obj N
    let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
    letI := (E.ι ≫ C.f).sectionsAlgebra (⊤ : E.D.Opens)
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : Module (𝓞 K) Γ(L, ⊤) := Module.compHom _ (algebraMap (𝓞 K) Γ(E.D, ⊤))
    letI := (arithmeticComplexSupportMap C σ E).sectionsAlgebra
      (⊤ : (arithmeticComplexSupport C σ E).Opens)
    letI : Module ℂ Γ(Lσ, ⊤) :=
      Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
    (ℂ ⊗[𝓞 K] Γ(L, ⊤)) ≃ₗ[ℂ] Γ(Lσ, ⊤) := by
  dsimp only
  let L := (Scheme.Modules.pullback E.ι).obj N
  letI := (E.ι ≫ C.f).sectionsAlgebra (⊤ : E.D.Opens)
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : Module (𝓞 K) Γ(L, ⊤) := Module.compHom _ (algebraMap (𝓞 K) Γ(E.D, ⊤))
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra
    (⊤ : (Spec (CommRingCat.of ℂ)).Opens)
  let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
  let pσ := arithmeticComplexSupportMap C σ E
  let B := Γ(Spec (CommRingCat.of ℂ), ⊤)
  letI : Module B Γ(Lσ, ⊤) := Module.compHom _ pσ.appTop.hom
  let e := originalEmbeddingTensorScalarIso σ (ModuleCat.of (𝓞 K) Γ(L, ⊤)) ≪≫
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).mapIso
      (arithmeticSupportTensorSections C σ E N hN).toModuleIso
  let a : (ℂ ⊗[𝓞 K] Γ(L, ⊤)) ≃+ Γ(Lσ, ⊤) := e.toLinearEquiv.toAddEquiv
  have ha (c : ℂ) (x : ℂ ⊗[𝓞 K] Γ(L, ⊤)) :
      a (c • x) = pσ.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) • a x := by
    have hm := e.toLinearEquiv.map_smul c x
    change a (c • x) =
      pσ.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) • a x at hm
    exact hm
  letI := pσ.sectionsAlgebra (⊤ : (arithmeticComplexSupport C σ E).Opens)
  letI : Module ℂ Γ(Lσ, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  refine { a with map_smul' := ?_ }
  intro c x
  have hs : algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤) c =
      pσ.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) := by
    change (pσ.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c) = _
    exact congrArg
      (fun f : B ⟶ Γ(arithmeticComplexSupport C σ E, ⊤) =>
        f.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c))
      (Scheme.Hom.appLE_eq_app pσ)
  change a (c • x) = (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤) c) • a x
  rw [hs]
  exact ha c x

#check arithmeticSupportComplexSections
#print axioms arithmeticSupportComplexSections
end ArithCoh.Faltings.RiemannRochConstruction
