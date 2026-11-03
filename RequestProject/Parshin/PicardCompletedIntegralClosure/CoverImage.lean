import RequestProject.Parshin.PicardCompletedIntegralClosure.NodeConductor
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardCompletedIntegralClosure
open PicardToricIntegration PicardInvariantNormalization
variable {R : Type*} [CommRing R]
local instance coverBaseAlgebra (s : R) : Algebra (SeriesNode (s^3)) (SeriesNode s) :=
  (completedBaseMap s).toAlgebra

def coverAlgHom (s : R) (c : SeriesNode (s^3)) (g : (SeriesNode s)ˣ)
    (hg : (g : SeriesNode s)^3 = completedBaseMap s c) :
    CompletedCover s c →ₐ[SeriesNode (s^3)] SeriesNode s :=
  { completedCoverMap s c g hg with commutes' := completedCoverMap_base s c g hg }

/-- The actual completed Picard cover has conductor containing s^4, without
assuming injectivity, domain, grading or normality. The cube root is from T. -/
theorem completed_cover_conductor (s : R) (c : SeriesNode (s^3))
    (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom : (SeriesNode s)ˣ) :
      SeriesNode s)^3 = completedBaseMap s c) :
    ∀ x : SeriesNode s, ∃ b : CompletedCover s c,
      completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg b =
        algebraMap R (SeriesNode s) s ^ 4 * x := by
  let g := gamma.map (completedBaseMap s).toMonoidHom
  let f := coverAlgHom s c g hg
  have hu : seriesU s ^ 2 ∈ f.range := by
    have hy : (g : SeriesNode s) * seriesU s ^ 2 ∈ f.range := by
      simpa only [f, coverAlgHom, AlgHom.coe_mk, completedCoverMap_root] using
        f.mem_range_self (AdjoinRoot.root (completedCoverPolynomial s c))
    have hi : ((g⁻¹ : (SeriesNode s)ˣ) : SeriesNode s) ∈ f.range := by
      exact f.range.algebraMap_mem ((gamma⁻¹ : (SeriesNode (s^3))ˣ) : SeriesNode (s^3))
    have hh := f.range.mul_mem hi hy
    simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh
  have hv : seriesV s ^ 3 ∈ f.range := by
    have hb := f.range.algebraMap_mem (seriesV (s^3))
    change completedBaseMap s (seriesV (s^3)) ∈ f.range at hb
    rwa [completedBaseMap_V] at hb
  intro x
  exact f.mem_range.mp (node_conductor s f.range hu hv x)
end ArithCoh.Parshin.PicardCompletedIntegralClosure
