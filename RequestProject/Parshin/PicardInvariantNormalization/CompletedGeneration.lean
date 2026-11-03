import RequestProject.Parshin.PicardToricIntegration.CompletedChart
import Mathlib.Algebra.Field.Subfield.Basic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization
open MvPowerSeries PicardToricIntegration
variable {R : Type*} [CommRing R]

lemma residue_monomial (r : CubeResidue) :
    monomial (residueExponent r) (1:R) =
      (X (0 : Fin 2))^(r 0).val * (X (1 : Fin 2))^(r 1).val := by
  rw [monomial_one_eq, Finsupp.prod_fintype]
  · simp [residueExponent, Fin.prod_univ_two]
  · simp

/-- Every element of the completed node is a finite sum over the completed
base, with actual residue monomials. This is stronger than recovering U,V. -/
theorem completed_residue_span (s : R) (t : SeriesNode s) :
    ∃ a : CubeResidue → SeriesNode (s^3),
      t = ∑ r, completedBaseMap s (a r) * seriesU s^(r 0).val * seriesV s^(r 1).val := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective t
  refine ⟨fun r => Ideal.Quotient.mk _ (cubeSlice p r), ?_⟩
  nth_rw 1 [nine_series_decomposition p]
  simp only [map_sum, map_mul, residue_monomial, map_pow, completedBaseMap_mk,
    seriesU, seriesV]
  congr 1
  funext r
  ring

/-- The complete formal node, not merely its polynomial coordinate subring,
is in any subfield containing the completed base and both toric generators. -/
theorem completed_subfield_generation {K : Type*} [Field K]
    (s : R) (h : SeriesNode s →+* K) (M : Subfield K)
    (hbase : ∀ b, h (completedBaseMap s b) ∈ M)
    (hu : h (seriesU s) ∈ M) (hv : h (seriesV s) ∈ M) :
    ∀ t, h t ∈ M := by
  intro t
  obtain ⟨a,ha⟩ := completed_residue_span s t
  rw [ha, map_sum]
  apply M.sum_mem
  intro r _
  simp only [map_mul, map_pow]
  exact M.mul_mem (M.mul_mem (hbase _) (M.pow_mem hu _)) (M.pow_mem hv _)

/-- Explicit fraction recovery, used only with a supplied nonzero toric U. -/
theorem toric_fraction_recovery {K : Type*} [Field K]
    (u v s g : K) (hu : u ≠ 0) (hg : g ≠ 0) (hrel : u*v=s) :
    u^3*g/(g*u^2)=u ∧ s/u=v := by
  constructor
  · field_simp
  · rw [← hrel]
    exact mul_div_cancel_left₀ v hu
end ArithCoh.Parshin.PicardInvariantNormalization
