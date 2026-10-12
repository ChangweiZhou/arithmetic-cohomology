import RequestProject.Reuse.AnthropicModuleExteriorPower

/-! The actual sheafified wedge of module sections and its exact
restriction and multilinearity laws. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean

universe u

variable {X : Scheme.{u}} (M : X.Modules) (n : ℕ)

 def moduleTopExteriorSectionMap (U : X.Opens) :
    ExteriorAlgebra.exteriorPower Γ(X, U) n Γ(M, U) →ₗ[Γ(X, U)]
      Γ(Scheme.Modules.det n M, U) :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
    ((Scheme.Modules.presheafExteriorPower X n).obj M.val)).app (op U)).hom

 def moduleTopExteriorSection (U : X.Opens) (v : Fin n → Γ(M, U)) :
    Γ(Scheme.Modules.det n M, U) :=
  moduleTopExteriorSectionMap M n U (exteriorPower.ιMulti Γ(X, U) n v)

 theorem moduleTopExteriorSection_restrict
    {U V : X.Opens} (hVU : V ≤ U) (v : Fin n → Γ(M, U)) :
    (Scheme.Modules.det n M).presheaf.map (homOfLE hVU).op
      (moduleTopExteriorSection M n U v) =
    moduleTopExteriorSection M n V
      (fun a => M.presheaf.map (homOfLE hVU).op (v a)) := by
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
    ((Scheme.Modules.presheafExteriorPower X n).obj M.val)
  have h := PresheafOfModules.naturality_apply η (homOfLE hVU).op
    (exteriorPower.ιMulti Γ(X, U) n v)
  exact h.symm.trans (congrArg (η.app (op V))
    (PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) n M.val
      (homOfLE hVU).op v))

end ArithCoh.Archimedean
