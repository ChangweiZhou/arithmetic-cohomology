import FaltingsArakelovAdmissibleOmegaGreenLaplacian
import FaltingsArakelovAdmissibleOmegaBergmanLocal

/-! # MBerg: the Bergman identity, reduced to one global representation statement

`ArakelovGreenBergmanIdentity` (rr/FaltingsArakelovAdmissibleOmegaResidue.lean) says
`∂_z ∂̄_w H(z, w) = (π/2) Σ_a ω_a(z) conj ω_a(w)` on `N × N`, for every regularization `(N, H)` in
the chart at `x` and every orthonormal basis `(ω_a)`.

## Reduction proved here

`arakelovGreenBergmanIdentity_of_representation`: the identity follows from the named Prop
`ArakelovGreenMixedKernelRepresentation` below, by the orthonormal expansion
`θ = Σ_a ⟪ω_a, θ⟫ ω_a` (`OrthonormalBasis.sum_repr'`) evaluated in the chart at `z`.

## The remaining global step (NOT proved; research-scale relative to this tree)

`ArakelovGreenMixedKernelRepresentation`: for each `w ∈ N`, the mixed derivative
`k(·, w) = ∂_z ∂̄_w H(·, w)` is the chart-`x` coefficient on `N` of a **global** holomorphic
one-form `θ_w`, and `⟪ω, θ_w⟫ = (π/2) conj ω(w)` for every holomorphic `ω`.

This is exactly roadmap §1b MBerg, steps (2)–(4):
* (2) `∂̄_z k = 0`: local, from `Δ_z H(z, w) = -2π A(z)/V` being independent of `w`
  (rr/FaltingsArakelovAdmissibleOmegaGreenLaplacian.lean) and symmetry of third derivatives.
  **Proved here**: `arakelovGreenMixedKernel_differentiableAt_fst`
  (calculus in rr/FaltingsArakelovAdmissibleOmegaBergmanLocal.lean);
* (3) gluing: `z ↦ ∂_z ∂̄_w log G(z, w)` in every chart of the partition is a holomorphic
  coefficient (off the diagonal `∂_z ∂̄_w log |q(z, w)| = 0` for holomorphic `q`), and the chart
  coefficients transform as a one-form. This needs JOINT smoothness of `log G` off the diagonal in
  pairs of charts (only continuity is in `ArakelovGreenJointRegularity`; the separately-harmonic
  argument of rr/FaltingsArakelovAdmissibleOmegaRegularityHarmonic.lean applies there as well);
* (4) Stokes with a hole: `θ_w ∧ conj ω = d(η_w conj ω)` on `X ∖ D_ε(w)` with
  `η_w(z) = ∂̄_w log G(z, w)`; the boundary circle gives `(π/2) conj ω(w)`. The tree's global
  Stokes theorem (RequestProject/Theta/Surface/Stokes.lean, `wedgeIntegral_eq_zero`) is for smooth
  forms on a surface without excision, on a different surface interface; neither the excised version
  nor a bridge to `ComplexRationalPoint` exists.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical InnerProductSpace
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaBergPointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaBergPointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

/-- **Named Prop (NOT proved; MBerg steps (2)–(4)): the mixed kernel is the Bergman
representative.** For every regularization `(N, H)` at `x` and `w ∈ N` there is a global
holomorphic one-form `θ_w` whose chart-`x` coefficient on `N` is `∂_z ∂̄_w H(·, w)`, and
`⟪ω, θ_w⟫ = (π/2) conj ω(w)` for every holomorphic one-form `ω`. -/
def ArakelovGreenMixedKernelRepresentation : Prop :=
  ∀ (x : Pt) (N : Set ℂ) (H : ℂ × ℂ → ℝ),
    ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H →
    ∀ w ∈ N, ∃ θ : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P,
      (∀ z ∈ N, θ.val (complexFibreCanonicalUnitFrameChart C₀ σ x) z =
        arakelovMixedWirtinger (fun p => (H p : ℂ)) (z, w)) ∧
      ∀ ω : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P,
        ⟪ω, θ⟫_ℂ = ((Real.pi / 2 : ℝ) : ℂ) *
          star (ω.val (complexFibreCanonicalUnitFrameChart C₀ σ x) w)

/-- Chart coefficients of a finite combination of holomorphic one-forms. -/
theorem arakelovHolomorphicOneForm_sum_val {ι : Type} (s : Finset ι)
    (c : ι → ℂ) (f : ι → ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P)
    (i : ComplexFibreLineFrameChartIndex C₀ σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) :
    (∑ a ∈ s, c a • f a : ComplexFibreHolomorphicOneFormEnergySection C₀ σ hSmooth P).val i z =
      ∑ a ∈ s, c a * (f a).val i z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

/-- **MBerg, reduced** (conditional on the named Prop `ArakelovGreenMixedKernelRepresentation`). -/
theorem arakelovGreenBergmanIdentity_of_representation
    (hRep : ArakelovGreenMixedKernelRepresentation C σ hSmooth P A hConnected) :
    ArakelovGreenBergmanIdentity C σ hSmooth P A hConnected := by
  intro x N H hR ι _ b z hz w hw
  obtain ⟨θ, hθ, hip⟩ := hRep x N H hR w hw
  rw [← hθ z hz]
  conv_lhs => rw [← b.sum_repr' θ]
  rw [arakelovHolomorphicOneForm_sum_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hip (b a)]
  ring

local notation "VA" => Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve
  σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ

/-- **MBerg step (2), proved:** for a regularization `(N, H)`, `z ↦ ∂_z ∂̄_w H(z, w)` is
holomorphic on `N`. -/
theorem arakelovGreenMixedKernel_differentiableAt_fst {x : Pt} {N : Set ℂ} {H : ℂ × ℂ → ℝ}
    (hR : ArakelovGreenRegularPartOn C σ hSmooth P A hConnected x N H) {z w : ℂ} (hz : z ∈ N)
    (hw : w ∈ N) :
    DifferentiableAt ℂ (fun η => arakelovMixedWirtinger (fun p => (H p : ℂ)) (η, w)) z := by
  have hG : ContDiffAt ℝ 4 (fun p => (H p : ℂ)) (z, w) :=
    (arakelovGreenRegularPart_contDiffAt hR hz hw).of_le (by exact_mod_cast arakelovLeInfty 4)
  refine arakelovMixedWirtinger_differentiableAt_fst hG
    (c := fun z' => ((-(2 * Real.pi * A.weight (complexFibreCanonicalUnitFrameChart C₀ σ x) z' / VA) :
      ℝ) : ℂ)) ?_
  filter_upwards [prod_mem_nhds (hR.1.mem_nhds hz) (hR.1.mem_nhds hw)] with q hq
  have hev : (fun η => (H (η, q.2) : ℂ)) =ᶠ[𝓝 q.1] fun η => (H (q.2, η) : ℂ) := by
    filter_upwards [hR.1.mem_nhds hq.1] with η hη
    rw [arakelovGreenRegularPart_symm hR hη hq.2]
  rw [arakelovLaplacian_congr hev]
  exact arakelovGreenRegularPart_laplacian₂ C σ hSmooth P A hConnected hR hq.2 hq.1

end ArithCoh.Faltings.RiemannRochConstruction
