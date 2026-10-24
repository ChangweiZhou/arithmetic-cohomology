import FaltingsRROriginalQuotientH0Construction07Check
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

-- The exact accepted construction07 owner, not rebuilt adapters.
local macro "arithmeticSupportTensorSections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportTensorSections)
local macro "arithmeticSupportComplexSections" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRROriginalQuotientH0Construction07Check
    `ArithCoh.Faltings.RiemannRochConstruction.arithmeticSupportComplexSections)

section SupportedTensorNormalization
variable (N : C.X.Modules) (hN : LocallyRankOne N)
set_option quotPrecheck false in
local notation "L" => (Scheme.Modules.pullback E.ι).obj N
local notation "Dσ" => arithmeticComplexSupport C σ E
local notation "b" => arithmeticComplexSupportFirst C σ E
local notation "pσ" => arithmeticComplexSupportMap C σ E
set_option quotPrecheck false in
local notation "Lσ" => (Scheme.Modules.pullback b).obj L
local instance : Algebra (𝓞 K) Γ(E.D, ⊤) := (E.ι ≫ C.f).sectionsAlgebra ⊤
local instance : Module (𝓞 K) Γ(L, ⊤) := Module.compHom _ (algebraMap (𝓞 K) Γ(E.D, ⊤))
local instance : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
local instance : Algebra ℂ Γ(Dσ, ⊤) := (pσ).sectionsAlgebra ⊤
local instance : Module ℂ Γ(Lσ, ⊤) := Module.compHom _ (algebraMap ℂ Γ(Dσ, ⊤))

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR tensor07: imported exact accepted adapter; before pure-tensor statement"
  err.flush

/-- Pure tensors are the literal pullback-unit section multiplied by the
original complex structure scalar. -/
private theorem arithmeticSupportComplexSections_tmul (z : ℂ) (x : Γ(L, ⊤)) :
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    arithmeticSupportComplexSections C σ E N hN (z ⊗ₜ[𝓞 K] x) =
      baseHom pσ z •
        (show Γ(Lσ, ⊤) from
          ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app L).app ⊤ x) := by
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI := (complexArithmeticBaseMap K σ).sectionsAlgebra
    (⊤ : (Spec (CommRingCat.of ℂ)).Opens)
  letI : ((L).restrict (isAffineOpen_top E.D).fromSpec).IsQuasicoherent := by
    haveI : ((Scheme.Modules.pullback (isAffineOpen_top E.D).fromSpec).obj L).IsQuasicoherent :=
      isQuasicoherent_of_localRankOneFrames _
        (pullback_locallyRankOne (isAffineOpen_top E.D).fromSpec L
          (pullback_locallyRankOne E.ι N hN))
    exact (SheafOfModules.isQuasicoherent (Spec Γ(E.D, ⊤)).ringCatSheaf).prop_of_iso
      (((Scheme.Modules.restrictFunctorIsoPullback
        (isAffineOpen_top E.D).fromSpec).app L).symm) inferInstance
  let B := Γ(Spec (CommRingCat.of ℂ), ⊤)
  let U₀ := RelativeRectangle.rectangle (E.ι ≫ C.f)
    (complexArithmeticBaseMap K σ) ⊤ ⊤
  let T (U : (Dσ).Opens) : Type :=
    letI : Module B Γ(Lσ, U) := Module.compHom _
      ((pσ).appLE ⊤ U (by simpa only [Scheme.Hom.preimage_top] using (le_top : U ≤ ⊤))).hom
    (B ⊗[𝓞 K] Γ(L, ⊤)) ≃ₗ[B] Γ(Lσ, U)
  let app (U : (Dσ).Opens) (e : T U) : (B ⊗[𝓞 K] Γ(L, ⊤)) → Γ(Lσ, U) := by
    letI : Module B Γ(Lσ, U) := Module.compHom _
      ((pσ).appLE ⊤ U (by simpa only [Scheme.Hom.preimage_top] using (le_top : U ≤ ⊤))).hom
    exact e.toAddEquiv.toFun
  have transport_apply (U : (Dσ).Opens) (h : U = ⊤) (e : T U)
      (t : B ⊗[𝓞 K] Γ(L, ⊤)) :
      app ⊤ (h ▸ e) t =
        (Lσ).presheaf.map (eqToHom h.symm).op (app U e t) := by
    subst U
    change app ⊤ e t = (Lσ).presheaf.map (𝟙 (op ⊤)) (app ⊤ e t)
    rw [CategoryTheory.Functor.map_id]
    rfl
  let e : T U₀ := RelativeRectangle.tensorModuleEquiv (E.ι ≫ C.f)
    (complexArithmeticBaseMap K σ) L ⊤ (isAffineOpen_top E.D)
    ⊤ (isAffineOpen_top (Spec (CommRingCat.of ℂ)))
  have htop : U₀ = ⊤ := by
    simp only [U₀, RelativeRectangle.rectangle, Scheme.Hom.preimage_top, inf_idem]
  change app ⊤ (htop ▸ e)
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x) = _
  rw [transport_apply]
  change (Lσ).presheaf.map (eqToHom htop.symm).op
    (RelativeRectangle.tensorModuleEquiv (E.ι ≫ C.f)
      (complexArithmeticBaseMap K σ) L ⊤ (isAffineOpen_top E.D)
      ⊤ (isAffineOpen_top (Spec (CommRingCat.of ℂ)))
        (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) ⊗ₜ[𝓞 K] x)) = _
  erw [RelativeRectangle.tensorModuleEquiv_tmul]
  rw [Scheme.Modules.map_smul]
  let c : B := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z
  let i : op U₀ ⟶ op (⊤ : (Dσ).Opens) := (eqToHom htop.symm).op
  let hp : U₀ ≤ pσ ⁻¹ᵁ ⊤ := inf_le_right
  have hs : (Dσ).presheaf.map i (((pσ).appLE ⊤ U₀ hp).hom c) =
      (pσ).appTop.hom c := by
    have hm := congrArg (fun k : B ⟶ Γ(Dσ, ⊤) => k c)
      (Scheme.Hom.appLE_map pσ hp i)
    have ht : (pσ).appLE ⊤ ⊤ (i.unop.le.trans hp) = (pσ).appTop :=
      Scheme.Hom.appLE_eq_app pσ
    exact hm.trans (congrArg (fun k : B ⟶ Γ(Dσ, ⊤) => k c) ht)
  let k : op (b ⁻¹ᵁ ⊤) ⟶ op U₀ :=
    (homOfLE (show U₀ ≤ b ⁻¹ᵁ ⊤ from inf_le_left)).op
  let u : Γ(Lσ, ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app L).app ⊤ x
  have hki : k ≫ i = 𝟙 (op (⊤ : (Dσ).Opens)) := Subsingleton.elim _ _
  have hsections : (Lσ).presheaf.map i ((Lσ).presheaf.map k u) = u := by
    change ((Lσ).presheaf.map k ≫ (Lσ).presheaf.map i) u = u
    rw [← CategoryTheory.Functor.map_comp, hki]
    have hid : (Lσ).presheaf.map (𝟙 (op (⊤ : (Dσ).Opens))) =
        𝟙 ((Lσ).presheaf.obj (op (⊤ : (Dσ).Opens))) :=
      (Lσ).presheaf.map_id (op (⊤ : (Dσ).Opens))
    simpa only [AddCommGrpCat.id_apply] using
      congrArg (fun f : Γ(Lσ, ⊤) ⟶ Γ(Lσ, ⊤) => f u) hid
  change (Dσ).presheaf.map i (((pσ).appLE ⊤ U₀ hp).hom c) •
    (Lσ).presheaf.map i ((Lσ).presheaf.map k u) = _
  rw [hs, hsections]
  rfl

end SupportedTensorNormalization
#check arithmeticSupportComplexSections_tmul
#print axioms arithmeticSupportComplexSections_tmul
end ArithCoh.Faltings.RiemannRochConstruction
