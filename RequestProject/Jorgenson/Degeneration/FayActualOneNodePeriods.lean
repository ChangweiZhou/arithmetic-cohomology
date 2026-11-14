module

public import RequestProject.Jorgenson.Degeneration.FayBPeriodLimits
public import RequestProject.Jorgenson.ForwardRiemannThetaDegeneration

/-! # OneNodePeriods from actual normalized plumbing-cycle integrals

Every matrix entry is the actual integral of a constructed normalized global
form on an actual closed B-cycle. All four block limits and the punctured
parameter convergence are proved, with only fixed-normalization classical
data supplied. No varying period matrix or degeneration limit is an input.
The compatible topological symplectic-marking theorem remains separate.
-/

@[expose] public noncomputable section

open Set Topology Filter

namespace ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection

open ArithCoh.Jorgenson.Surface Differentials Plumbing Conformal
open ArithCoh.Jorgenson

universe u v
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {B : BaseCharts X} {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}
variable (N : NormalizedSeedCollection (ι := ι) B S e₁ e₂)
variable {r : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
variable (P : FixedBPeriodData N r hr hr1)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
variable (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)

def oneNodePeriods : Theta.OneNodePeriods ι where
  α := ℕ
  F := atTop
  Ω := N.bPeriodMatrix P hcharts hfirst hsecond
  τ n := (N.parameter n).value
  Ω0 := P.oldPeriodMatrix
  a := P.coupling
  c := P.cornerConstant
  tau := sequenceParameter_tendsto_punctured N.fixed
  topLim := N.bPeriodMatrix_top_limit P hcharts hfirst hsecond
  colLim := N.bPeriodMatrix_col_limit P hcharts hfirst hsecond
  rowLim := N.bPeriodMatrix_row_limit P hcharts hfirst hsecond
  cornerLim := N.bPeriodMatrix_corner_limit P hcharts hfirst hsecond

theorem oneNodePeriods_matrix (n : ℕ) (i j : ι ⊕ Unit) :
    (N.oneNodePeriods P hcharts hfirst hsecond).Ω n i j =
      (N.bCycles P hcharts hfirst hsecond n i).integral (N.form hcharts hfirst hsecond n j) := rfl

theorem oneNodePeriods_geometricBasis
    (F : FixedNormalizedFirstKindBasis B S e₁ e₂ N.oldSegments N.oldA)
    (n : ℕ) (i j : ι ⊕ Unit) :
    (N.oneNodePeriods P hcharts hfirst hsecond).Ω n i j =
      (N.bCycles P hcharts hfirst hsecond n i).classIntegral
        (N.geometricBasis F hcharts hfirst hsecond n j) :=
  N.bPeriodMatrix_geometricBasis P hcharts hfirst hsecond F n i j

/-- The existing theta degeneration theorem now applies to the actual cycle
periods; its remaining hypotheses concern only the fixed normalization. -/
theorem actual_theta_norm_limit
    (hpos : ∀ x : ι → ℝ, x ≠ 0 → 0 < Theta.quad (Theta.imMat P.oldPeriodMatrix) x)
    (htheta : 0 < Theta.thetaNormSq P.oldPeriodMatrix) :
    Tendsto (fun n => -Real.log (Theta.thetaNormSq (N.bPeriodMatrix P hcharts hfirst hsecond n)) -
      (Real.log (2 * Real.pi / -Real.log (‖(N.parameter n).value‖ ^ 2)) / 2 + Real.log 2 / 2 -
        Real.log (Theta.thetaNormSq P.oldPeriodMatrix))) atTop (𝓝 0) :=
  (N.oneNodePeriods P hcharts hfirst hsecond).theorem_2_4 hpos htheta

/-- Corollary 2.3 for the actual cycle-integral matrices, assuming only the
fixed normalization's positive imaginary determinant. -/
theorem actual_inverse_imaginary_det_limit
    (hdet : 0 < (Theta.imMat P.oldPeriodMatrix).det) :
    Tendsto (fun n => -Real.log (Theta.imMat (N.bPeriodMatrix P hcharts hfirst hsecond n)).det -
      (Real.log (2 * Real.pi / -Real.log (‖(N.parameter n).value‖ ^ 2)) + Real.log 2 -
        Real.log (Theta.imMat P.oldPeriodMatrix).det)) atTop (𝓝 0) :=
  (N.oneNodePeriods P hcharts hfirst hsecond).corollary_2_3 hdet

end ArithCoh.Jorgenson.Degeneration.Fay.NormalizedSeedCollection
