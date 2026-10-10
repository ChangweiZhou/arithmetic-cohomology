import RequestProject.Parshin.PicardInvariantNormalization.CubicInjection
import RequestProject.Parshin.PicardInvariantNormalization.CompletedGeneration
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization
open PicardToricIntegration MvPowerSeries
variable {R : Type*} [CommRing R]

lemma completedCoverMap_root (s : R) (c : SeriesNode (s^3)) (g : (SeriesNode s)ˣ)
    (hg : (g:SeriesNode s)^3=completedBaseMap s c) :
    completedCoverMap s c g hg (AdjoinRoot.root (completedCoverPolynomial s c)) =
      (g:SeriesNode s)*seriesU s^2 := AdjoinRoot.lift_root _

/-- The existing actual completed-cover map is injective once its target
internal grading, domain, and base embedding have been produced. For a cube unit
lying in the source completed base these premises are not needed: see
`PicardCompletedCharacters.completed_cover_injective`, which assumes only that `s`
is left-regular. -/
theorem completedCoverMap_injective (s : R) [IsDomain (SeriesNode s)]
    (G : ZMod 3 → AddSubgroup (SeriesNode s)) [GradedRing G]
    (hf : Function.Injective (completedBaseMap s))
    (hbase : ∀ b, completedBaseMap s b ∈ G 0)
    (hu : seriesU s ∈ G 1) (hun : seriesU s ≠ 0)
    (c : SeriesNode (s^3)) (g : (SeriesNode s)ˣ)
    (hg : (g:SeriesNode s)^3=completedBaseMap s c) (hgrade : (g:SeriesNode s) ∈ G 0) :
    Function.Injective (completedCoverMap s c g hg) := by
  letI := (completedBaseMap s).domain_nontrivial
  apply cubic_map_injective G (completedBaseMap s) hf hbase (seriesU (s^3)^2*c)
    ((g:SeriesNode s)*seriesU s^2)
  · simpa using SetLike.GradedMul.mul_mem hgrade (SetLike.pow_mem_graded 2 hu)
  · exact mul_ne_zero g.ne_zero (pow_ne_zero _ hun)
  · exact completedCoverMap_base s c g hg
  · exact completedCoverMap_root s c g hg

lemma completedBaseMap_scalar (s r : R) :
    completedBaseMap s (algebraMap R (SeriesNode (s^3)) r) =
      algebraMap R (SeriesNode s) r := by
  change completedBaseMap s (Ideal.Quotient.mk _ (C r)) = Ideal.Quotient.mk _ (C r)
  rw [completedBaseMap_mk, expand_C]

/-- Any subfield containing the completed cubic-cover image contains the
whole completed node, provided the cube unit is from the completed base.
The proof uses all-series residue decomposition after rational recovery. -/
theorem completedCover_subfield_generation {K : Type*} [Field K]
    (s : R) (c : SeriesNode (s^3)) (gamma : (SeriesNode (s^3))ˣ)
    (hg : ((gamma.map (completedBaseMap s).toMonoidHom: (SeriesNode s)ˣ):SeriesNode s)^3 =
      completedBaseMap s c)
    (h : SeriesNode s →+* K) (hun : h (seriesU s) ≠ 0) (M : Subfield K)
    (hc : ∀ a, h (completedCoverMap s c (gamma.map (completedBaseMap s).toMonoidHom) hg a) ∈ M) :
    ∀ t, h t ∈ M := by
  let g := gamma.map (completedBaseMap s).toMonoidHom
  have hb : ∀ b, h (completedBaseMap s b) ∈ M := by
    intro b
    rw [← completedCoverMap_base s c g hg b]
    exact hc _
  have hgamma : h (g:SeriesNode s) ∈ M := hb (gamma:SeriesNode (s^3))
  have hgn : h (g:SeriesNode s) ≠ 0 :=
    (g.isUnit.map h).ne_zero
  have hy : h (g:SeriesNode s) * h (seriesU s)^2 ∈ M := by
    have hh := hc (AdjoinRoot.root (completedCoverPolynomial s c))
    simpa only [completedCoverMap_root, map_mul, map_pow] using hh
  have hu : h (seriesU s) ∈ M := by
    have hz : h (seriesU s)^3 ∈ M := by
      simpa only [completedBaseMap_U, map_pow] using (hb (seriesU (s^3)))
    have hh := M.div_mem (M.mul_mem hz hgamma) hy
    rw [(toric_fraction_recovery (h (seriesU s)) (h (seriesV s))
      (h (algebraMap R (SeriesNode s) s)) (h (g:SeriesNode s)) hun hgn
      (by rw [← map_mul, series_node_relation])).1] at hh
    exact hh
  have hv : h (seriesV s) ∈ M := by
    have hs : h (algebraMap R (SeriesNode s) s) ∈ M := by
      simpa only [completedBaseMap_scalar] using (hb (algebraMap R (SeriesNode (s^3)) s))
    have hh := M.div_mem hs hu
    rw [(toric_fraction_recovery (h (seriesU s)) (h (seriesV s))
      (h (algebraMap R (SeriesNode s) s)) (h (g:SeriesNode s)) hun hgn
      (by rw [← map_mul, series_node_relation])).2] at hh
    exact hh
  exact completed_subfield_generation s h M hb hu hv
end ArithCoh.Parshin.PicardInvariantNormalization
