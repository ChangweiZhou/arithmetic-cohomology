import FaltingsDirectEquivLikeAlias
import FaltingsRiemannRochBaseChange
import RequestProject.PNCohomology.CohomologyIsoCore

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Archimedean.H1BaseChange
open ArithCoh.SheafCoh ArithCoh.SerreLambda ArithCoh.PNCoh
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Only the known coercion-node transport at the original restriction-unit
HR equivalence. Its existing IsIso proof is copied as a proof argument. -/
private theorem originalDirectActualUnit_coercion
    (N : C.X.Modules) (q : ℕ)
    (h : IsIso ((Scheme.Modules.restrictAdjunction
      (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N)))
    (x : HR (baseHom (pullback.snd C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ N) q) :
    letI := h
    let e := HR_linearEquiv_of_iso
      (baseHom (pullback.snd C.f (complexArithmeticBaseMap K σ)))
      (asIso ((Scheme.Modules.restrictAdjunction
        (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N))) q
    @DFunLike.coe _ _ _
      (@EquivLike.toFunLike _ _ _
        (DFinsupp.instEquivLikeLinearEquiv (RingHom.id ℂ) _ _)) e x =
      e.toFun x := by
  letI := h
  exact FaltingsDirectEquivLikeAlias.dfinsupp_apply (RingHom.id ℂ) _ _ _ x

/-- The accepted HR adapter's underlying map, stated with toFun so neither
coercion instance appears in this endpoint. No sheaf-map body is unfolded. -/
private theorem originalDirectActualUnit_toFun
    (N : C.X.Modules) (q : ℕ)
    (h : IsIso ((Scheme.Modules.restrictAdjunction
      (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N)))
    (x : HR (baseHom (pullback.snd C.f (complexArithmeticBaseMap K σ)))
      (directComplexLine C σ N) q) :
    letI := h
    (HR_linearEquiv_of_iso
      (baseHom (pullback.snd C.f (complexArithmeticBaseMap K σ)))
      (asIso ((Scheme.Modules.restrictAdjunction
        (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N))) q).toFun x =
      H'map ((SheafOfModules.toSheaf _).map
        ((Scheme.Modules.restrictAdjunction
          (complexFibreDirectIso C σ).hom).unit.app (directComplexLine C σ N))) q ⊤ x := by
  letI := h
  rfl
#print axioms originalDirectActualUnit_coercion
#print axioms originalDirectActualUnit_toFun
#check originalDirectActualUnit_coercion
#check originalDirectActualUnit_toFun
end ArithCoh.Faltings.RiemannRochConstruction
