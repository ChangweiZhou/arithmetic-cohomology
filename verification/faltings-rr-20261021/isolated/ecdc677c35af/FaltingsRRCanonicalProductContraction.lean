import FaltingsRRCanonicalDualInsertionRow
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization
import RequestProject.SerreLambda.SheafTensorSectionCore
import Lean.Util.CollectAxioms

/- Private final-RR representative attachment, SOURCE ONLY / UNCOMPILED.
The contraction is the inverse of the CHECKED actual original-kernel factor,
not an independently selected perfect pairing. Its two-summand identity is
stated for actual sections and actual inclusion equations. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  {D : Scheme.{0}} (i : D ⟶ C.X)
  (hI : LocallyRankOne (immersionIdealSheaf i))
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))

/-- The actual original ideal contraction into the original S6 target(O). -/
def canonicalIdealContraction :
    sheafTensor (immersionIdealSheaf i)
      (arithmeticSerreTarget C (immersionIdealSheaf i) hI) ⟶
        (canonicalDualInsertionRow C i hI hO).X₁ :=
  (twistDownIdealTensorIso i (arithmeticSerreTarget C (immersionIdealSheaf i) hI)
    (arithmeticSerreTarget_locallyRankOne C _ hI)).hom ≫
    (canonicalDualInsertionRowIso C i hI hO).inv.τ₁

/-- Actual contraction followed by the original S6 arrow is exactly the
original ideal-tensor multiplication into the original target(I). -/
theorem canonicalIdealContraction_comp_inclusion :
    canonicalIdealContraction C i hI hO ≫
      (canonicalDualInsertionRow C i hI hO).f =
    (twistDownIdealTensorIso i (arithmeticSerreTarget C (immersionIdealSheaf i) hI)
      (arithmeticSerreTarget_locallyRankOne C _ hI)).hom ≫
        kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          (arithmeticSerreTarget C (immersionIdealSheaf i) hI)) := by
  let e := canonicalDualInsertionRowIso C i hI hO
  have he := e.inv.comm₁₂
  change e.inv.τ₁ ≫ (canonicalDualInsertionRow C i hI hO).f =
    kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (arithmeticSerreTarget C (immersionIdealSheaf i) hI)) ≫ 𝟙 _ at he
  rw [Category.comp_id] at he
  exact (Category.assoc _ _ _).trans (congrArg (fun f => _ ≫ f) he)

/-- Literal multiplication on every original pure section tensor. -/
theorem canonicalIdealContraction_section (W : C.X.Opens)
    (u : Γ(immersionIdealSheaf i, W))
    (v : Γ(arithmeticSerreTarget C (immersionIdealSheaf i) hI, W)) :
    (canonicalDualInsertionRow C i hI hO).f.app W
      ((canonicalIdealContraction C i hI hO).app W
        (sheafTensorSection _ _ W (u ⊗ₜ[Γ(C.X, W)] v))) =
    (show Γ(C.X, W) from (immersionIdealInclusion i).app W u) • v := by
  have he := congrArg (fun f => f.app W
    (sheafTensorSection _ _ W (u ⊗ₜ[Γ(C.X, W)] v)))
      (canonicalIdealContraction_comp_inclusion C i hI hO)
  exact he.trans (twistDownIdealTensorIso_section_mul i _
    (arithmeticSerreTarget_locallyRankOne C _ hI) W u v)

/-- The actual two-summand representative in target(O), not merely after
inclusion. The hypotheses are the original scalar-boundary and dual-row
boundary equations on this overlap; no trace or pairing identity is assumed. -/
theorem canonicalProduct_twoSummands [IsClosedImmersion i] (W : C.X.Opens)
    (b₀ b₁ : Γ(C.X, W))
    (v₀ v₁ : Γ(arithmeticSerreTarget C (immersionIdealSheaf i) hI, W))
    (u : Γ(immersionIdealSheaf i, W))
    (t c : Γ((canonicalDualInsertionRow C i hI hO).X₁, W))
    (hu : (show Γ(C.X, W) from (immersionIdealInclusion i).app W u) = b₁ - b₀)
    (ht : (canonicalDualInsertionRow C i hI hO).f.app W t = v₁ - v₀)
    (hc : (canonicalDualInsertionRow C i hI hO).f.app W c = b₁ • v₁ - b₀ • v₀) :
    c = b₀ • t + (canonicalIdealContraction C i hI hO).app W
      (sheafTensorSection _ _ W (u ⊗ₜ[Γ(C.X, W)] v₁)) := by
  let S := canonicalDualInsertionRow C i hI hO
  letI : Mono S.f := (canonicalDualInsertionRow_shortExact C i hI hO).mono_f
  let E := SheafOfModules.evaluation C.X.ringCatSheaf (op W)
  have hinj : Function.Injective (E.map S.f) :=
    (ModuleCat.mono_iff_injective (E.map S.f)).mp inferInstance
  apply hinj
  change S.f.app W c = S.f.app W (_ + _)
  rw [map_add, Scheme.Modules.Hom.app_smul, ht,
    canonicalIdealContraction_section, hu, hc, smul_sub, sub_smul]
  abel
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.canonicalIdealContraction_comp_inclusion,
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalIdealContraction_section,
      ``ArithCoh.Faltings.RiemannRochConstruction.canonicalProduct_twoSummands] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
