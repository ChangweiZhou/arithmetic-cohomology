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

/-- Original H0 of the supported quotient is literal sections on its support. -/
private def supportH0Sections {R : Type} [CommRing R] {D X : Scheme}
    (i : D ⟶ X) (p : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules) :
    letI := (i ≫ p).sectionsAlgebra (⊤ : D.Opens)
    letI : Module R Γ((Scheme.Modules.pullback i).obj N, ⊤) :=
      Module.compHom _ (algebraMap R Γ(D, ⊤))
    HR (baseHom p) (restrictQuot i N) 0 ≃ₗ[R]
      Γ((Scheme.Modules.pullback i).obj N, ⊤) := by
  letI := (i ≫ p).sectionsAlgebra (⊤ : D.Opens)
  letI : Module R Γ((Scheme.Modules.pullback i).obj N, ⊤) :=
    Module.compHom _ (algebraMap R Γ(D, ⊤))
  let e := (fullCechH0Sections (baseAction (baseHom p) (restrictQuot i N)) ⊤).trans
    (globalSectionsLinearEquiv i ((Scheme.Modules.pullback i).obj N) (baseHom p))
  refine e.trans { Equiv.refl _ with map_add' := fun _ _ => rfl, map_smul' := ?_ }
  intro r x
  rfl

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

-- Local component calculation for the exact original pullback comparison.
private theorem originalModuleIso_inv_hom_top {X : Scheme} {M P : X.Modules}
    (e : M ≅ P) (t : Γ(P, ⊤)) :
    e.hom.app ⊤ (e.inv.app ⊤ t) = t := by
  have h := congrArg (fun z : P ⟶ P => z.app ⊤ t) e.inv_hom_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using h

private def arithmeticSupportCoefficientSections (N : C.X.Modules) :
    let L := (Scheme.Modules.pullback E.ι).obj N
    let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
    let Tσ := (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
      (complexLine C σ N)
    letI := (arithmeticComplexSupportMap C σ E).sectionsAlgebra
      (⊤ : (arithmeticComplexSupport C σ E).Opens)
    letI : Module ℂ Γ(Lσ, ⊤) :=
      Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
    letI : Module ℂ Γ(Tσ, ⊤) :=
      Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
    Γ(Lσ, ⊤) ≃ₗ[ℂ] Γ(Tσ, ⊤) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient sections: statement elaborated"
    err.flush
  dsimp only
  let L := (Scheme.Modules.pullback E.ι).obj N
  let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
  let Tσ := (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
    (complexLine C σ N)
  letI := (arithmeticComplexSupportMap C σ E).sectionsAlgebra
    (⊤ : (arithmeticComplexSupport C σ E).Opens)
  letI : Module ℂ Γ(Lσ, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  letI : Module ℂ Γ(Tσ, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  let e₀ : Lσ ≅ Tσ := arithmeticComplexSupportCoefficientIso C σ E N
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient sections: exact sheaf Iso argument accepted"
    err.flush
  let e₁ : ModuleCat.of Γ(arithmeticComplexSupport C σ E, ⊤) Γ(Lσ, ⊤) ≅
      ModuleCat.of Γ(arithmeticComplexSupport C σ E, ⊤) Γ(Tσ, ⊤) :=
    (SheafOfModules.evaluation (arithmeticComplexSupport C σ E).ringCatSheaf
      (op (⊤ : (arithmeticComplexSupport C σ E).Opens))).mapIso e₀
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient sections: exact evaluation Iso accepted"
    err.flush
  exact ((ModuleCat.restrictScalars
    (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))).mapIso e₁).toLinearEquiv

private def arithmeticComplexQuotientH0Sections (N : C.X.Modules) :
    let Tσ := (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
      (complexLine C σ N)
    letI := (arithmeticComplexSupportMap C σ E).sectionsAlgebra
      (⊤ : (arithmeticComplexSupport C σ E).Opens)
    letI : Module ℂ Γ(Tσ, ⊤) :=
      Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
    HR (baseHom (complexFibreMap C σ))
      (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0 ≃ₗ[ℂ]
        Γ(Tσ, ⊤) := by
  dsimp only
  let Tσ := (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
    (complexLine C σ N)
  letI := (arithmeticComplexSupportMap C σ E).sectionsAlgebra
    (⊤ : (arithmeticComplexSupport C σ E).Opens)
  letI : Module ℂ Γ(Tσ, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  let q := arithmeticComplexSupportInclusion C σ E
  let M := complexLine C σ N
  let T (p : arithmeticComplexSupport C σ E ⟶ Spec (CommRingCat.of ℂ)) : Type :=
    letI := p.sectionsAlgebra (⊤ : (arithmeticComplexSupport C σ E).Opens)
    letI : Module ℂ Γ((Scheme.Modules.pullback q).obj M, ⊤) :=
      Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
    HR (baseHom (complexFibreMap C σ)) (restrictQuot q M) 0 ≃ₗ[ℂ]
      Γ((Scheme.Modules.pullback q).obj M, ⊤)
  let e : T (q ≫ complexFibreMap C σ) :=
    supportH0Sections q (complexFibreMap C σ) M
  have hp : q ≫ complexFibreMap C σ = arithmeticComplexSupportMap C σ E :=
    arithmeticComplexSupportInclusion_map C σ E
  exact (show T (arithmeticComplexSupportMap C σ E) from hp ▸ e)


/-- H0 base change for exactly the original arithmetic restriction quotient,
with target the literal supported restriction quotient on the original
complex fibre. Its map is the affine tensor map, not a chosen abstract isomorphism. -/
def arithmeticOriginalQuotientH0 (N : C.X.Modules) (hN : LocallyRankOne N) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    (ℂ ⊗[𝓞 K] HR (baseHom C.f) (restrictQuot E.ι N) 0) ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C σ))
        (restrictQuot (arithmeticComplexSupportInclusion C σ E) (complexLine C σ N)) 0 := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  let L := (Scheme.Modules.pullback E.ι).obj N
  letI := (E.ι ≫ C.f).sectionsAlgebra (⊤ : E.D.Opens)
  letI : Module (𝓞 K) Γ(L, ⊤) := Module.compHom _ (algebraMap (𝓞 K) Γ(E.D, ⊤))
  let Lσ := (Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj L
  let Tσ := (Scheme.Modules.pullback (arithmeticComplexSupportInclusion C σ E)).obj
    (complexLine C σ N)
  letI := (arithmeticComplexSupportMap C σ E).sectionsAlgebra
    (⊤ : (arithmeticComplexSupport C σ E).Opens)
  letI : Module ℂ Γ(Lσ, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  letI : Module ℂ Γ(Tσ, ⊤) :=
    Module.compHom _ (algebraMap ℂ Γ(arithmeticComplexSupport C σ E, ⊤))
  exact ((supportH0Sections E.ι C.f N).baseChange (𝓞 K) ℂ _ _).trans
    ((arithmeticSupportComplexSections C σ E N hN).trans
      ((arithmeticSupportCoefficientSections C σ E N).trans
        (arithmeticComplexQuotientH0Sections C σ E N).symm))

#check arithmeticOriginalQuotientH0
#print axioms arithmeticOriginalQuotientH0
end ArithCoh.Faltings.RiemannRochConstruction
