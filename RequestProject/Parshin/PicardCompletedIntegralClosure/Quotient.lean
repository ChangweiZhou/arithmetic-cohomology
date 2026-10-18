import RequestProject.Parshin.PicardCompletedIntegralClosure.CoverImage
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedIntegralClosure
open PicardToricIntegration PicardInvariantNormalization
variable {R : Type*} [CommRing R]
local instance quotientBaseAlgebra (s : R) : Algebra (SeriesNode (s^3)) (SeriesNode s) :=
  (completedBaseMap s).toAlgebra

/-- The conductor annihilates the actual additive normalization quotient,
regarded as a module over the completed base, not over the target ring. -/
theorem completed_cover_quotient_annihilated (s : R) (c : SeriesNode (s^3))
    (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c) :
    ∀ x : SeriesNode s ⧸
      (coverAlgHom s c (gamma.map (completedBaseMap s).toMonoidHom) hg).range.toSubmodule,
      (algebraMap R (SeriesNode (s^3)) s)^4 • x = 0 := by
  let f := coverAlgHom s c (gamma.map (completedBaseMap s).toMonoidHom) hg
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
      apply (Submodule.Quotient.mk_eq_zero f.range.toSubmodule).mpr
      change completedBaseMap s ((algebraMap R (SeriesNode (s^3)) s)^4) * x ∈ f.range
      rw [map_pow, completedBaseMap_scalar]
      exact f.mem_range.mpr (completed_cover_conductor s c gamma hg x)
end ArithCoh.Parshin.PicardCompletedIntegralClosure
