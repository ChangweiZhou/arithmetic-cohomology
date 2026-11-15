import RequestProject.FaltingsTalk.GreenChangeTalk
import FaltingsArakelovAdmissibleOmegaFrameChart
import FaltingsRRActualIntersection

/-! # Faltings talk §2, M1(d): the residue metric on ω and the point intersections

For two area densities `A, A'` with `φ` solving `∂∂̄φ/(πi) = ν − μ` (`DensityPoisson`):

* `residueNorm_change`: the residue (adjunction) metric of `G_{A'}` on `ω` is
  `‖·‖_{A'} = ‖·‖_A · exp(−2 φ + Re c)`, `c = ∫φμ + ∫φν`, at every point and vector;
* `logNormDz_change`: `log ‖dz_p‖_{A'}(p) = log ‖dz_p‖_A(p) − 2 φ(p) + Re c`;
* `frameLogNorm_change`: the same for every cotangent frame `dz_c` on its domain (the
  function whose curvature is `OmegaAdmissible`);
* `actualRRPrimeGreenIntersection_change`: the repo's archimedean point-pair intersection
  of two horizontal primes changes by `−#T·Σ_L φ − #L·Σ_T φ + #L·#T·Re c` (so by
  `−(φ(x) + φ(y)) + Re c` per pair of points).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology

namespace ArithCoh.FaltingsTalk

section Omega
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "F" => complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)

local instance omegaChangeTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance omegaChangeMeasurable : MeasurableSpace Pt := borel Pt

/-- **The ω metric**: `‖v‖_{A'} = ‖v‖_A · exp(−2 φ(p) + Re c)`. -/
theorem residueNorm_change (P : ComplexFibreFiniteFramePartition C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A A' : ComplexFibreSmoothAreaDensity C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace Pt) (φ : complexFibreSmoothScalarSubmodule C0 σ hSmooth)
    (hφ : DensityPoisson C0 σ hSmooth P A A' φ) (p : Pt) (v : GeometricComplexPointFibre F p.val) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P A' hConnected).norm p v = (ArakelovOmegaMetric.residueMetric C σ hSmooth P A hConnected).norm p v * Real.exp (-2 * (φ.val p).re + (talkConst C0 σ hSmooth P A A' φ).re) := by
  change arakelovOmegaResidueNorm C σ hSmooth P A' hConnected p v =
    arakelovOmegaResidueNorm C σ hSmooth P A hConnected p v * _
  rw [arakelovOmegaResidueNorm_apply, arakelovOmegaResidueNorm_apply,
    logRegularPart_change C0 σ hSmooth P A A' hConnected φ hφ p p, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Complex.add_re, Complex.sub_re]
  ring

/-- **Pointwise log norm**: `log ‖dz_p‖_{A'}(p) = log ‖dz_p‖_A(p) − 2 φ(p) + Re c`. -/
theorem logNormDz_change (P : ComplexFibreFiniteFramePartition C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A A' : ComplexFibreSmoothAreaDensity C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace Pt) (φ : complexFibreSmoothScalarSubmodule C0 σ hSmooth)
    (hφ : DensityPoisson C0 σ hSmooth P A A' φ) (p : Pt) :
    Real.log ((ArakelovOmegaMetric.residueMetric C σ hSmooth P A' hConnected).norm p (arakelovOmegaDz C σ hSmooth p)) =
      Real.log ((ArakelovOmegaMetric.residueMetric C σ hSmooth P A hConnected).norm p (arakelovOmegaDz C σ hSmooth p)) - 2 * (φ.val p).re + (talkConst C0 σ hSmooth P A A' φ).re := by
  rw [ArakelovOmegaMetric.norm_dz, ArakelovOmegaMetric.norm_dz, Real.log_exp, Real.log_exp,
    logRegularPart_change C0 σ hSmooth P A A' hConnected φ hφ p p]
  simp only [Complex.add_re, Complex.sub_re]
  ring

theorem frameCoefficient_ne_zero (c q : Pt) (h : q.val default ∈ cotangentFrameDom C0 σ hSmooth c) :
    arakelovOmegaFrameCoefficient C σ hSmooth c q h ≠ 0 := by
  intro h0
  have h1 := arakelovFrameCoordAt_change C σ hSmooth c c q h h
  rw [arakelovFrameCoordAt_self, ← arakelovOmegaFrameCoefficient_eq, h0, zero_mul] at h1
  exact one_ne_zero h1

/-- **Frame log norms** (on the frame domain of `c`): `log ‖dz_c‖_{A'} = log ‖dz_c‖_A − 2φ + Re c`;
both vanish off the domain. -/
theorem frameLogNorm_change (P : ComplexFibreFiniteFramePartition C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (A A' : ComplexFibreSmoothAreaDensity C0 σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : PreconnectedSpace Pt) (φ : complexFibreSmoothScalarSubmodule C0 σ hSmooth)
    (hφ : DensityPoisson C0 σ hSmooth P A A' φ) (c q : Pt) :
    (ArakelovOmegaMetric.residueMetric C σ hSmooth P A' hConnected).frameLogNorm C σ hSmooth P A' hConnected c q =
      (ArakelovOmegaMetric.residueMetric C σ hSmooth P A hConnected).frameLogNorm C σ hSmooth P A hConnected c q +
        (if q.val default ∈ cotangentFrameDom C0 σ hSmooth c then
          -2 * (φ.val q).re + (talkConst C0 σ hSmooth P A A' φ).re else 0) := by
  by_cases h : q.val default ∈ cotangentFrameDom C0 σ hSmooth c
  · rw [arakelovOmegaResidueMetric_frameLogNorm C σ hSmooth P A' hConnected c q h,
      arakelovOmegaResidueMetric_frameLogNorm C σ hSmooth P A hConnected c q h, if_pos h,
      logRegularPart_change C0 σ hSmooth P A A' hConnected φ hφ q q]
    have ha := norm_pos_iff.mpr (frameCoefficient_ne_zero C σ hSmooth c q h)
    rw [Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_mul ha.ne' (Real.exp_pos _).ne',
      Real.log_exp, Real.log_exp]
    simp only [Complex.add_re, Complex.sub_re]
    ring
  · unfold ArakelovOmegaMetric.frameLogNorm
    rw [dif_neg h, dif_neg h, if_neg h, add_zero]

end Omega

section PointPair

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance pointPairTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) := complexRationalPointTopology C w.embedding
local instance pointPairMeasurable (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C w.embedding) := borel _

variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A A' : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (φ : ∀ w : InfinitePlace K, complexFibreSmoothScalarSubmodule C w.embedding hSmooth)
  (hφ : ∀ w : InfinitePlace K, DensityPoisson C w.embedding hSmooth (P w) (A w) (A' w) (φ w))
include hφ

/-- **The repo's archimedean point-pair intersection** of two primes at a place `w`: the same
lists of points `L, T` (the ordered horizontal points; empty when a prime is vertical) give
both values, and the value changes by `−#T Σ_L φ − #L Σ_T φ + #L #T Re c`. -/
theorem actualRRPrimeGreenIntersection_change :
    ∀ p q (w : InfinitePlace K), ∃ L T : List (ComplexRationalPoint C w.embedding),
      actualRRPrimeGreenIntersection C hregular hdim hSmooth P A' hConnected p q w =
        actualRRPrimeGreenIntersection C hregular hdim hSmooth P A hConnected p q w -
          T.length * (L.map fun x => ((φ w).val x).re).sum -
          L.length * (T.map fun y => ((φ w).val y).re).sum +
          L.length * T.length *
            (talkConst C w.embedding hSmooth (P w) (A w) (A' w) (φ w)).re := by
  intro p q w
  unfold actualRRPrimeGreenIntersection
  split_ifs
  · exact ⟨_, _, pointPairSum_change C w.embedding hSmooth (P w) (A w) (A' w) (hConnected w)
      (φ w) (hφ w) _ _⟩
  all_goals exact ⟨[], [], by simp⟩

end PointPair

end ArithCoh.FaltingsTalk
