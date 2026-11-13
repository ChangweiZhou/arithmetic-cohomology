module

public import RequestProject.Archimedean.ChartFrameDbarCovariance
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Abstract line atlases: the only X_σ data the global analytic stack uses

The global analytic stack on X_σ (`RequestProject/Archimedean/ComplexFibre*`) is parameterized
by `(C σ hSmooth L)` but, above the algebraic layer, uses that data only through:
* the topological space of complex points and its compactness/Hausdorffness;
* the frame-chart index type and the frame charts (`complexFibreLineFrameChart`), with
  analytic transitions;
* the line frame coefficients `g_ij` (`complexFibreLineFrameCoefficient`): zero off the
  overlap, analytic on it, `g_ii = 1`, and the cocycle `g_ij g_jk = g_ik`.

`LineAtlas M` packages exactly these. This file redefines, in the namespace
`ArithCoh.Archimedean.AtlasPort`, the base names of the stack (same names, the four
arguments `C σ hSmooth L` replaced by one `S : LineAtlas M`), so that the global files can be
ported mechanically (see `RequestProject/Jorgenson/Surface/AtlasPort.lean`).
-/

@[expose] public noncomputable section

open Topology TopologicalSpace
open scoped ContDiff

namespace ArithCoh.Archimedean.AtlasPort

/-- A compact Hausdorff space with charts to `ℂ` having analytic transitions, and a
holomorphic line cocycle on the overlaps (convention `i-coordinate = g_ij * j-coordinate`). -/
structure LineAtlas (M : Type) [TopologicalSpace M] where
  ι : Type
  chart : ι → OpenPartialHomeomorph M ℂ
  cover : ∀ p : M, ∃ i, p ∈ (chart i).source
  transition_analytic : ∀ i j,
    AnalyticOnNhd ℂ ((chart i).symm.trans (chart j)) ((chart i).symm.trans (chart j)).source
  coeff : ι → ι → ℂ → ℂ
  coeff_zero : ∀ i j z, z ∉ ((chart i).symm.trans (chart j)).source → coeff i j z = 0
  coeff_analytic : ∀ i j, AnalyticOnNhd ℂ (coeff i j) ((chart i).symm.trans (chart j)).source
  coeff_self : ∀ i z, z ∈ (chart i).target → coeff i i z = 1
  coeff_comp : ∀ i j k z, z ∈ ((chart i).symm.trans (chart j)).source →
    (chart i).symm z ∈ (chart k).source →
      coeff i j z * coeff j k (((chart i).symm.trans (chart j)) z) = coeff i k z
  compact : CompactSpace M
  t2 : T2Space M

variable {M : Type} [TopologicalSpace M] (S : LineAtlas M)

/-- The frame-chart index type. -/
abbrev ComplexFibreLineFrameChartIndex : Type := S.ι

/-- The frame charts. -/
def complexFibreLineFrameChart (i : S.ι) : OpenPartialHomeomorph M ℂ := S.chart i

theorem complexFibreLineFrameChart_transition_analyticOnNhd (i j : S.ι) :
    let T := (complexFibreLineFrameChart S i).symm.trans (complexFibreLineFrameChart S j)
    AnalyticOnNhd ℂ T T.source := S.transition_analytic i j

theorem complexFibreLineFrameChart_sources_cover :
    (⋃ i, (complexFibreLineFrameChart S i).source) = Set.univ :=
  Set.eq_univ_of_forall fun p => by
    obtain ⟨i, hi⟩ := S.cover p
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

theorem complexFibreLineFrameChart_exists_at (p : M) :
    ∃ i : S.ι, p ∈ (complexFibreLineFrameChart S i).source := S.cover p

/-- The line frame coefficients. -/
def complexFibreLineFrameCoefficient (i j : S.ι) : ℂ → ℂ := S.coeff i j

theorem complexFibreLineFrameCoefficient_eq_zero_off_overlap (i j : S.ι) (z : ℂ) :
    z ∉ ((complexFibreLineFrameChart S i).symm.trans
      (complexFibreLineFrameChart S j)).source →
      complexFibreLineFrameCoefficient S i j z = 0 := S.coeff_zero i j z

theorem complexFibreLineFrameCoefficient_self (i : S.ι) (z : ℂ) :
    z ∈ (complexFibreLineFrameChart S i).target →
      complexFibreLineFrameCoefficient S i i z = 1 := S.coeff_self i z

theorem complexFibreLineFrameCoefficient_comp_transport (i j k : S.ι) (z : ℂ) :
    let φi := complexFibreLineFrameChart S i
    let φj := complexFibreLineFrameChart S j
    let φk := complexFibreLineFrameChart S k
    z ∈ (φi.symm.trans φj).source → φi.symm z ∈ φk.source →
      complexFibreLineFrameCoefficient S i j z *
          complexFibreLineFrameCoefficient S j k ((φi.symm.trans φj) z) =
        complexFibreLineFrameCoefficient S i k z := S.coeff_comp i j k z

theorem complexFibreLineFrameCoefficient_mul_reverse_transport (i j : S.ι) (z : ℂ) :
    let T := (complexFibreLineFrameChart S i).symm.trans (complexFibreLineFrameChart S j)
    z ∈ T.source →
      complexFibreLineFrameCoefficient S i j z *
        complexFibreLineFrameCoefficient S j i (T z) = 1 := by
  intro T hz
  have h := S.coeff_comp i j i z hz ((S.chart i).map_target hz.1)
  rw [S.coeff_self i z hz.1] at h
  exact h

theorem complexFibreLineFrameCoefficient_ne_zero (i j : S.ι) (z : ℂ) :
    z ∈ ((complexFibreLineFrameChart S i).symm.trans
      (complexFibreLineFrameChart S j)).source →
      complexFibreLineFrameCoefficient S i j z ≠ 0 := by
  intro hz h0
  have h := complexFibreLineFrameCoefficient_mul_reverse_transport S i j z hz
  simp only [h0, zero_mul] at h
  exact zero_ne_one h

theorem complexFibreLineFrameCoefficient_analyticOnNhd (i j : S.ι) :
    let T := (complexFibreLineFrameChart S i).symm.trans (complexFibreLineFrameChart S j)
    AnalyticOnNhd ℂ (complexFibreLineFrameCoefficient S i j) T.source :=
  S.coeff_analytic i j

theorem complexRationalPoint_compactSpace (S : LineAtlas M) : CompactSpace M := S.compact

theorem complexRationalPoint_t2Space (S : LineAtlas M) : T2Space M := S.t2

/-- Real smoothness of a scalar on points, measured on the frame charts. -/
def ComplexFibreFrameSmoothWeight (ρ : M → ℝ) : Prop :=
  ∀ i : S.ι, ContDiffOn ℝ ∞ (fun z => ρ ((complexFibreLineFrameChart S i).symm z))
    (complexFibreLineFrameChart S i).target

end ArithCoh.Archimedean.AtlasPort
