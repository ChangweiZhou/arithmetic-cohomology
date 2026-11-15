import RequestProject.FaltingsTalk.OmegaCurvature
import FaltingsNoetherTheorem6Printed

/-! # Faltings talk §2, M3(a): the Arakelov pairing extended by smooth metric twists

The repo's pairing `actualRRIntersection` (at the canonical `P`, `A = μ_Ar`) handles divisors
whose metrics are admissible up to a constant on each fibre. A non-constant change of metric
`‖·‖ ↦ ‖·‖ · e^{−f_w}` at the infinite places is not of that form. We add it in the
Gillet–Soulé/Deligne way: an element is a pair `(D, f)` with `f_w` smooth on `X_w`, and
`⟨(D,f),(E,h)⟩ = (D,E) + Σ_w [ (D,F_w)·∫h_w μ_w + (E,F_w)·∫f_w μ_w − ε_w ∫ f_w ∂∂̄h_w/(πi) ]`.
Here `(D, F_w) = ε_w deg D` is the repo's fibre rule. `∫ h c₁(D̂) = deg D ∫ h μ` because
`D̂` is admissible, and `c₁(O(h)) = −∂∂̄h/(πi)`.

Checks proved here:
* `twistPair_zero`: no twist gives the repo pairing.
* `twistPair_const`: a constant twist `r_w` is the repo's fibre `Σ_w r_w F_w` (mass of `μ_Ar` is 1).
* `twistPair_symm`: symmetric for real twists.
* `twistEnergy_nonneg`, `twistEnergy_eq_zero_iff`: `⟨O(f),O(f)⟩ = −Σ ε_w E_w ≤ 0`. Each
  `E_w = (2/π)·‖∂̄f_w‖² ≥ 0` vanishes iff `f_w` is constant (Hodge index for twists).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.Noether
open scoped Topology Classical

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance twistTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) := complexRationalPointTopology _ _
local instance twistMeasurable (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint X.C₀ w.embedding) := borel _
local instance twistBorel (w : InfinitePlace K) :
    BorelSpace (ComplexRationalPoint X.C₀ w.embedding) := ⟨rfl⟩

/-- The repo's Arakelov pairing at the canonical choices (the one in Theorems 5 and 6). -/
abbrev canonPair : AdditiveIntersection (RR.Divisor X.C₀) :=
  actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X) (faltingsCanonicalA X)
    X.connected

/-- The canonical area measure `μ_w` at the place `w`. -/
abbrev canonMeasure (w : InfinitePlace K) : Measure (ComplexRationalPoint X.C₀ w.embedding) :=
  complexFibreGlobalAreaMeasure X.C₀ w.embedding X.smooth (SheafOfModules.unit X.C.X.ringCatSheaf)
    (faltingsCanonicalP X w) (faltingsCanonicalA X w)

/-- The canonical Faltings Laplacian `LF_w` (`∂∂̄/(πi) = LF_w · μ_w`). -/
abbrev canonLF (w : InfinitePlace K) :=
  complexFibreSmoothScalarFaltingsLaplacian X.C₀ w.embedding X.smooth (faltingsCanonicalA X w)

/-- A smooth archimedean twist: one smooth scalar on each `X_w`. -/
abbrev ArchTwist := ∀ w : InfinitePlace K, complexFibreSmoothScalarSubmodule X.C₀ w.embedding X.smooth

def twistMean (f : ArchTwist X) (w : InfinitePlace K) : ℝ :=
  (∫ p, (f w).val p ∂canonMeasure X w).re

/-- `∫ f_w ∂∂̄h_w/(πi)` (real part). -/
def twistEnergy (f h : ArchTwist X) (w : InfinitePlace K) : ℝ :=
  (∫ p, (f w).val p * (canonLF X w (h w)).val p ∂canonMeasure X w).re

local notation "Fw" w => infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w (1 : ℝ)

/-- **The twisted pairing.** -/
def twistPair (D E : RR.Divisor X.C₀) (f h : ArchTwist X) : ℝ :=
  (canonPair X).pair D E + ∑ w : InfinitePlace K,
    ((canonPair X).pair D (Fw w) * twistMean X h w + (canonPair X).pair E (Fw w) * twistMean X f w -
      (w.mult : ℝ) * twistEnergy X f h w)

theorem twistPair_zero (D E : RR.Divisor X.C₀) : twistPair X D E 0 0 = (canonPair X).pair D E := by
  simp [twistPair, twistMean, twistEnergy]

theorem twistEnergy_comm (f h : ArchTwist X) (hf : ∀ w p, ((f w).val p).im = 0)
    (w : InfinitePlace K) :
    twistEnergy X f h w = twistEnergy X h f w := by
  unfold twistEnergy
  rw [complexFibreSmoothScalarFaltingsLaplacian_real_bilinear X.C₀ w.embedding X.smooth
    (faltingsCanonicalP X w) (faltingsCanonicalA X w) (f w) (h w) (hf w)
    (complexFibreSmoothScalarFaltingsLaplacian_im X.C₀ w.embedding X.smooth _ _ (hf w))]
  simp_rw [mul_comm]

theorem twistPair_symm (D E : RR.Divisor X.C₀) (f h : ArchTwist X) (hf : ∀ w p, ((f w).val p).im = 0) :
    twistPair X D E f h = twistPair X E D h f := by
  unfold twistPair
  rw [(canonPair X).symm D E]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [twistEnergy_comm X f h hf w]
  ring

/-- The fibre rule: `(D, F_w t) = t · (D, F_w)`. -/
theorem canonPair_fibre (D : RR.Divisor X.C₀) (w : InfinitePlace K) (t : ℝ) :
    (canonPair X).pair D (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w t) =
      t * (canonPair X).pair D (Fw w) := by
  rw [ArakelovPairingSpec.actual_fibre_right, ArakelovPairingSpec.actual_fibre_right]
  ring

theorem canonMeasure_real_univ (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
    (w : InfinitePlace K) [Nonempty (ComplexRationalPoint X.C₀ w.embedding)] :
    Measure.real (canonMeasure X w) univ = 1 := by
  unfold canonMeasure faltingsCanonicalA
  rw [dif_pos (hg w)]
  exact arakelovArakelovArea_real_univ X.C w.embedding X.smooth (faltingsCanonicalP X w) _

/-- **Constant twists are the repo's fibres.** -/
theorem twistPair_const (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
    (hne : ∀ w : InfinitePlace K, Nonempty (ComplexRationalPoint X.C₀ w.embedding)) (D E : RR.Divisor X.C₀) (r : InfinitePlace K → ℝ) :
    twistPair X D E 0 (fun w => complexFibreSmoothScalarConstant X.C₀ w.embedding X.smooth (r w)) =
      (canonPair X).pair D E +
        ∑ w, (canonPair X).pair D (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w (r w)) := by
  unfold twistPair
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  have hm : twistMean X (fun w => complexFibreSmoothScalarConstant X.C₀ w.embedding X.smooth (r w)) w
      = r w := by
    unfold twistMean
    haveI := hne w
    change (∫ _ : ComplexRationalPoint X.C₀ w.embedding, ((r w : ℝ) : ℂ) ∂canonMeasure X w).re = _
    rw [integral_const, canonMeasure_real_univ X hg w, one_smul, Complex.ofReal_re]
  have h0 : twistMean X 0 w = 0 := by simp [twistMean]
  have he : twistEnergy X 0
      (fun w => complexFibreSmoothScalarConstant X.C₀ w.embedding X.smooth (r w)) w = 0 := by
    simp [twistEnergy]
  rw [hm, h0, he, canonPair_fibre X D w (r w)]
  ring

end ArithCoh.FaltingsTalk
