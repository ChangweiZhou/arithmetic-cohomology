import FaltingsRROriginalQuotientDefinitions
import FaltingsRiemannRochBaseChange
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.DRR.Divisor.SupportedQuotientH1
import RequestProject.ClosedImmersion.PushforwardSectionsCore
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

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
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (E : RelEffCartierDivisor C.f)

private theorem originalModuleIso_inv_hom_top {X : Scheme} {M P : X.Modules}
    (e : M ≅ P) (t : Γ(P, ⊤)) :
    e.hom.app ⊤ (e.inv.app ⊤ t) = t := by
  have h := congrArg (fun z : P ⟶ P => z.app ⊤ t) e.inv_hom_id
  simpa only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app,
    AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using h

theorem arithmeticSupportPullbackComp_cancel_unit
    (N : C.X.Modules) (s : Γ(N, ⊤)) :
    let a := arithmeticComplexSupportFirst C σ E
    ((Scheme.Modules.pullbackComp a E.ι).hom.app N).app ⊤
      (((Scheme.Modules.pullbackComp a E.ι).inv.app N).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ E.ι)).unit.app N).app ⊤ s)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ E.ι)).unit.app N).app ⊤ s := by
  exact originalModuleIso_inv_hom_top
    ((Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι).app N) _


private theorem arithmeticSupport_comp_unit_component
    (N : C.X.Modules) (s : Γ(N, ⊤)) :
    let a := arithmeticComplexSupportFirst C σ E
    ((Scheme.Modules.pullbackComp a E.ι).inv.app N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ E.ι)).unit.app N).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
      ((Scheme.Modules.pullback E.ι).obj N)).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N).app ⊤ s) := by
  run_tac do
    IO.println "RR unit boundary: normalized statement elaborated"
    (← IO.getStdout).flush
  have h := originalPullbackComp_unit (arithmeticComplexSupportFirst C σ E) E.ι N
  run_tac do
    IO.println "RR unit boundary: original composition-unit instantiated"
    (← IO.getStdout).flush
  have ht := congrArg (fun z => z.app ⊤ s) h
  run_tac do
    IO.println "RR unit boundary: original top-section equality instantiated"
    (← IO.getStdout).flush
  exact ht


private theorem arithmeticComplex_comp_unit_component
    (N : C.X.Modules) (s : Γ(N, ⊤)) :
    let b := arithmeticComplexSupportInclusion C σ E
    let j := complexFibreι C σ
    ((Scheme.Modules.pullbackComp b j).inv.app N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (b ≫ j)).unit.app N).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction b).unit.app
      ((Scheme.Modules.pullback j).obj N)).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app N).app ⊤ s) := by
  run_tac do
    IO.println "RR complex unit boundary: normalized statement elaborated"
    (← IO.getStdout).flush
  have h := originalPullbackComp_unit (arithmeticComplexSupportInclusion C σ E)
    (complexFibreι C σ) N
  run_tac do
    IO.println "RR complex unit boundary: original composition-unit instantiated"
    (← IO.getStdout).flush
  have ht := congrArg (fun z => z.app ⊤ s) h
  run_tac do
    IO.println "RR complex unit boundary: original top-section equality instantiated"
    (← IO.getStdout).flush
  exact ht


private theorem arithmeticSupport_coefficient_Iso_app (N : C.X.Modules) :
    (arithmeticComplexSupportCoefficientIso C σ E N).hom =
      (arithmeticComplexSupportPullbackIso C σ E).hom.app N := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient app boundary: statement elaborated"
    err.flush
  exact Iso.app_hom (arithmeticComplexSupportPullbackIso C σ E) N

private theorem arithmeticSupport_pullbackIso_hom_factor :
    (arithmeticComplexSupportPullbackIso C σ E).hom =
      (Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι).hom ≫
        (Scheme.Modules.pullbackCongr
          (arithmeticComplexSupportInclusion_first C σ E).symm).hom ≫
        (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E)
          (complexFibreι C σ)).inv := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient functor factor: exact statement elaborated"
    err.flush
  rfl

-- Checked opaque component law, specialized to exactly the three original maps.
private theorem originalModulesNatTrans_three_app {X Y : Scheme}
    {F₀ F₁ F₂ F₃ : X.Modules ⥤ Y.Modules}
    (α : F₀ ⟶ F₁) (β : F₁ ⟶ F₂) (γ : F₂ ⟶ F₃) (N : X.Modules) :
    (α ≫ β ≫ γ).app N = α.app N ≫ β.app N ≫ γ.app N := by
  rw [CategoryTheory.NatTrans.comp_app, CategoryTheory.NatTrans.comp_app]

private def arithmeticSupportTripleAppWitness (N : C.X.Modules) :=
  originalModulesNatTrans_three_app
    (Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι).hom
    (Scheme.Modules.pullbackCongr
      (arithmeticComplexSupportInclusion_first C σ E).symm).hom
    (Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E)
      (complexFibreι C σ)).inv N

private def arithmeticSupportFactorWitness (N : C.X.Modules) :=
  (CategoryTheory.NatTrans.congr_app
    (arithmeticSupport_pullbackIso_hom_factor C σ E) N).trans
      (arithmeticSupportTripleAppWitness C σ E N)

private theorem originalModulesHom_three_apply {X : Scheme}
    {M₀ M₁ M₂ M₃ : X.Modules}
    (α : M₀ ⟶ M₁) (β : M₁ ⟶ M₂) (γ : M₂ ⟶ M₃) (x : Γ(M₀, ⊤)) :
    (α ≫ β ≫ γ).app ⊤ x = γ.app ⊤ (β.app ⊤ (α.app ⊤ x)) := by
  simp only [Scheme.Modules.Hom.comp_app, AddCommGrpCat.comp_apply]

set_option stderrAsMessages false
run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR coefficient section: before inferred exact application"
  err.flush

-- Inferred proof type: no conversion through the old named-factor wrapper.
private def arithmeticSupport_coefficient_factor_component (N : C.X.Modules)
    (x : Γ((Scheme.Modules.pullback (arithmeticComplexSupportFirst C σ E)).obj
      ((Scheme.Modules.pullback E.ι).obj N), ⊤)) :=
  (congrArg (fun z => z.app ⊤ x)
    (arithmeticSupport_coefficient_Iso_app C σ E N)).trans
      ((congrArg (fun z => z.app ⊤ x) (arithmeticSupportFactorWitness C σ E N)).trans
        (originalModulesHom_three_apply
          ((Scheme.Modules.pullbackComp (arithmeticComplexSupportFirst C σ E) E.ι).hom.app N)
          ((Scheme.Modules.pullbackCongr
            (arithmeticComplexSupportInclusion_first C σ E).symm).hom.app N)
          ((Scheme.Modules.pullbackComp (arithmeticComplexSupportInclusion C σ E)
            (complexFibreι C σ)).inv.app N) x))

#print axioms arithmeticSupport_coefficient_factor_component


private theorem pullbackCongr_unit_top {X Y : Scheme} {f g : X ⟶ Y}
    (h : f = g) (N : Y.Modules) (s : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackCongr h).hom.app N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).app ⊤ s := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR pullback congr unit: generic statement elaborated"
    err.flush
  cases h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Scheme.Modules.Hom.id_app, AddCommGrpCat.id_apply]


private theorem arithmeticSupport_congr_unit_component
    (N : C.X.Modules) (s : Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackCongr
        (arithmeticComplexSupportInclusion_first C σ E).symm).hom.app N).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (arithmeticComplexSupportFirst C σ E ≫ E.ι)).unit.app N).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction
      (arithmeticComplexSupportInclusion C σ E ≫ complexFibreι C σ)).unit.app N).app ⊤ s :=
  pullbackCongr_unit_top (arithmeticComplexSupportInclusion_first C σ E).symm N s

run_cmd do
  let err ← IO.getStderr
  err.putStrLn "RR coefficient unit composite: before original statement"
  err.flush

theorem arithmeticComplexSupportCoefficientIso_unit
    (N : C.X.Modules) (s : Γ(N, ⊤)) :
    (arithmeticComplexSupportCoefficientIso C σ E N).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction
          (arithmeticComplexSupportFirst C σ E)).unit.app
        ((Scheme.Modules.pullback E.ι).obj N)).app ⊤
          (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N).app ⊤ s)) =
    ((Scheme.Modules.pullbackPushforwardAdjunction
        (arithmeticComplexSupportInclusion C σ E)).unit.app (complexLine C σ N)).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction (complexFibreι C σ)).unit.app N).app ⊤ s) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "RR coefficient unit composite: original statement elaborated"
    err.flush
  let a := arithmeticComplexSupportFirst C σ E
  let b := arithmeticComplexSupportInclusion C σ E
  let j := complexFibreι C σ
  let P := (Scheme.Modules.pullback (a ≫ E.ι)).obj N
  let T := (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback j).obj N)
  let u : Γ(P, ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction (a ≫ E.ι)).unit.app N).app ⊤ s
  let v : Γ((Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback E.ι).obj N), ⊤) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app
      ((Scheme.Modules.pullback E.ι).obj N)).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N).app ⊤ s)
  let F : Γ(P, ⊤) → Γ(T, ⊤) := fun x =>
    ((Scheme.Modules.pullbackComp b j).inv.app N).app ⊤
      (((Scheme.Modules.pullbackCongr
        (arithmeticComplexSupportInclusion_first C σ E).symm).hom.app N).app ⊤ x)
  have hA : ((Scheme.Modules.pullbackComp a E.ι).hom.app N).app ⊤ v = u := by
    calc
      _ = ((Scheme.Modules.pullbackComp a E.ι).hom.app N).app ⊤
          (((Scheme.Modules.pullbackComp a E.ι).inv.app N).app ⊤ u) :=
        congrArg (fun x => ((Scheme.Modules.pullbackComp a E.ι).hom.app N).app ⊤ x)
          (arithmeticSupport_comp_unit_component C σ E N s).symm
      _ = u := arithmeticSupportPullbackComp_cancel_unit C σ E N s
  calc
    _ = F (((Scheme.Modules.pullbackComp a E.ι).hom.app N).app ⊤ v) :=
      arithmeticSupport_coefficient_factor_component C σ E N v
    _ = F u := congrArg F hA
    _ = ((Scheme.Modules.pullbackComp b j).inv.app N).app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction (b ≫ j)).unit.app N).app ⊤ s) :=
      congrArg (fun x => ((Scheme.Modules.pullbackComp b j).inv.app N).app ⊤ x)
        (arithmeticSupport_congr_unit_component C σ E N s)
    _ = _ := arithmeticComplex_comp_unit_component C σ E N s

#print axioms arithmeticComplexSupportCoefficientIso_unit
end ArithCoh.Faltings.RiemannRochConstruction
