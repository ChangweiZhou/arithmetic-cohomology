module

public import RequestProject.Archimedean.ChartDbarWeakCommutation
public import RequestProject.Archimedean.ChartDpartialEnergy

/-!
# The complementary weak derivative reuses the actual dbar core

Conjugation acts continuously on the original L2 classes. It transports the
exact weak partial identity to the proved weak dbar identity, including a.e.
compact support. No new approximation or regularity hypothesis is introduced.
-/

@[expose] public noncomputable section

open TopologicalSpace MeasureTheory Set Filter
open scoped Distributions ContDiff Topology

namespace ArithCoh.Archimedean

def chartL2Conj : ChartL2 →L[ℝ] ChartL2 :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 2 volume

theorem coeFn_chartL2Conj (u : ChartL2) :
    chartL2Conj u =ᵐ[volume] fun z => star (u z) :=
  Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL u

theorem chartL2Conj_involutive (u : ChartL2) : chartL2Conj (chartL2Conj u) = u := by
  apply Lp.ext
  filter_upwards [coeFn_chartL2Conj (chartL2Conj u), coeFn_chartL2Conj u] with z h1 h2
  rw [h1, h2, star_star]

theorem chartL2Conj_inner_test (u : ChartL2) (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    inner ℂ (chartL2Conj u) (chartTestL2 t) =
      star (inner ℂ u (chartTestL2 (chartConj ⊤ t))) := by
  rw [chartL2_inner_test, chartL2_inner_test]
  have hs : star (∫ z, star (u z) * (chartConj ⊤ t) z) =
      ∫ z, star (star (u z) * (chartConj ⊤ t) z) := by
    simpa only [Complex.star_def] using
      (integral_conj (f := fun z => star (u z) * (chartConj ⊤ t) z)).symm
  rw [hs]
  apply integral_congr_ae
  filter_upwards [coeFn_chartL2Conj u] with z hz
  simp only [hz, star_star, chartConj_apply, star_mul, mul_comm]

theorem chartConj_neg_dpartial (t : 𝓓((⊤ : Opens ℂ), ℂ)) :
    chartConj ⊤ (-(chartDpartial ⊤ t)) = -(chartDbar ⊤ (chartConj ⊤ t)) := by
  apply TestFunction.ext
  intro z
  change star (-(chartDpartial ⊤ t z)) = -(chartDbar ⊤ (chartConj ⊤ t) z)
  rw [chartDpartial_eq_conj_dbar_conj, chartConj_apply, star_neg, star_star]

def ChartHasWeakDpartial (u v : ChartL2) : Prop :=
  ∀ t : 𝓓((⊤ : Opens ℂ), ℂ), inner ℂ v (chartTestL2 t) =
    inner ℂ u (chartTestL2 (-(chartDbar ⊤ t)))

theorem ChartHasWeakDpartial.conj {u v : ChartL2} (h : ChartHasWeakDpartial u v) :
    ChartHasWeakDbar (chartL2Conj u) (chartL2Conj v) := by
  intro t
  rw [chartL2Conj_inner_test, chartL2Conj_inner_test, chartConj_neg_dpartial]
  exact congrArg star (h (chartConj ⊤ t))

/-- The actual complementary weak derivative gives a point in the accepted
closed dbar graph after conjugation of both original L2 coordinates. -/
theorem chartDpartial_conjugate_closedGraph_of_weak_compactSupport {u v : ChartL2}
    {K : Set ℂ} (hK : IsCompact K)
    (hu : ∀ᵐ z ∂volume, z ∉ K → u z = 0) (hweak : ChartHasWeakDpartial u v) :
    (chartL2Conj u, chartL2Conj v) ∈ chartDbarClosedGraph := by
  apply chartDbarClosedGraph_of_weak_compactSupport hK _ hweak.conj
  filter_upwards [coeFn_chartL2Conj u, hu] with z hz hs
  intro hnot
  rw [hz, hs hnot, star_zero]

end ArithCoh.Archimedean
