module

public import RequestProject.Archimedean.PresentationComplement
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Nonredundant implicit coordinates for actual complex presentations

The parameter space is the complement of the presentation's distinguished
variables. The actual polynomial family is analytic, and its selected partial
derivative is the accepted Jacobian minor. Its ambient implicit inverse is
analytic at the base point; the subsequent zero-locus chart restricts to an
open target on which that same inverse is analytic throughout.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

variable {S ι σ : Type*} [CommRing S] [Algebra ℂ S]
variable [Fintype ι] [Fintype σ] [DecidableEq ι] [DecidableEq σ]

@[simp]
theorem presentationPolynomials_complex (P : Algebra.PreSubmersivePresentation ℂ S ι σ)
    (j : σ) : presentationPolynomials P j = P.relation j := by
  simp [presentationPolynomials, MvPolynomial.map_id]

/-- Actual equations in complementary and selected coordinates. -/
def presentationComplementFamily (P : Algebra.PreSubmersivePresentation ℂ S ι σ)
    (z : ι → ℂ) (uv : (PresentationComplement P → ℂ) × (σ → ℂ)) : σ → ℂ :=
  fun j => eval (z + (presentationCoordinateSplit P).symm uv) (presentationPolynomials P j)

/-- The derivative obtained from the actual polynomial derivative by the chain rule. -/
def presentationComplementFDeriv (P : Algebra.PreSubmersivePresentation ℂ S ι σ)
    (z : ι → ℂ) : ((PresentationComplement P → ℂ) × (σ → ℂ)) →L[ℂ] (σ → ℂ) :=
  (polynomialMapFDeriv (presentationPolynomials P) z).comp
    (presentationCoordinateSplit P).symm.toContinuousLinearMap

theorem hasFDerivAt_presentationComplementFamily
    (P : Algebra.PreSubmersivePresentation ℂ S ι σ) (z : ι → ℂ) :
    HasFDerivAt (presentationComplementFamily P z) (presentationComplementFDeriv P z) 0 := by
  have h := ((presentationCoordinateSplit P).symm.toContinuousLinearMap.hasFDerivAt
    (x := (0 : (PresentationComplement P → ℂ) × (σ → ℂ)))).const_add z
  have hcomp := (hasFDerivAt_presentationEquations P
    (z + (presentationCoordinateSplit P).symm 0)).comp 0 h
  simpa only [map_zero, add_zero, Function.comp_def, presentationComplementFamily,
    presentationComplementFDeriv] using hcomp

/-- The polynomial family is analytic, not merely infinitely differentiable at one point. -/
theorem contDiff_presentationComplementFamily
    (P : Algebra.PreSubmersivePresentation ℂ S ι σ) (z : ι → ℂ) :
    ContDiff ℂ ω (presentationComplementFamily P z) := by
  apply contDiff_pi.mpr
  intro j
  have hp : ContDiff ℂ ω (fun w : ι → ℂ => eval w (presentationPolynomials P j)) :=
    (AnalyticOnNhd.eval_mvPolynomial (presentationPolynomials P j)).contDiff
  exact hp.comp (contDiff_const.add (presentationCoordinateSplit P).symm.contDiff)

/-- The selected partial derivative is exactly the actual derivative minor. -/
theorem presentationComplementFDeriv_inr
    (P : Algebra.PreSubmersivePresentation ℂ S ι σ) (z : ι → ℂ) :
    (presentationComplementFDeriv P z).comp
        (ContinuousLinearMap.inr ℂ (PresentationComplement P → ℂ) (σ → ℂ)) =
      presentationDerivativeMinor P z := by
  ext v j
  change polynomialMapFDeriv (presentationPolynomials P) z
      ((presentationCoordinateSplit P).symm (0, v)) j = _
  rw [presentationCoordinateSplit_symm_inr]
  rfl

@[simp]
theorem presentationComplementFamily_zero
    (P : Algebra.PreSubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    presentationComplementFamily P (presentationPoint P x) 0 = 0 := by
  ext j
  simpa only [presentationComplementFamily, map_zero, add_zero, Pi.zero_apply] using
    presentationPolynomials_vanish P x j

/-- The actual complementary-coordinate family satisfies the analytic implicit theorem. -/
theorem isContDiffImplicitAt_presentationComplement
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    IsContDiffImplicitAt (𝕜 := ℂ) ω
      (presentationComplementFamily P.toPreSubmersivePresentation
        (presentationPoint P.toPreSubmersivePresentation x))
      (presentationComplementFDeriv P.toPreSubmersivePresentation
        (presentationPoint P.toPreSubmersivePresentation x)) 0 where
  hasFDerivAt := hasFDerivAt_presentationComplementFamily _ _
  contDiffAt := (contDiff_presentationComplementFamily _ _).contDiffAt
  bijective := by
    rw [presentationComplementFDeriv_inr]
    exact presentationDerivativeMinor_bijective P x
  ne_zero := by simp

/-- Recenter and split ambient coordinates using the genuine free/selected decomposition. -/
def presentationAffineSplit (P : Algebra.PreSubmersivePresentation ℂ S ι σ)
    (z : ι → ℂ) : (ι → ℂ) ≃ₜ ((PresentationComplement P → ℂ) × (σ → ℂ)) where
  toFun w := presentationCoordinateSplit P (w - z)
  invFun uv := z + (presentationCoordinateSplit P).symm uv
  left_inv w := by simp [add_comm]
  right_inv uv := by simp
  continuous_toFun := (presentationCoordinateSplit P).continuous.comp
    (continuous_id.sub continuous_const)
  continuous_invFun := continuous_const.add (presentationCoordinateSplit P).symm.continuous

/-- An ambient local homeomorphism whose second component is the actual equation tuple. -/
def presentationAmbientChart (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) :
    OpenPartialHomeomorph (ι → ℂ)
      ((PresentationComplement P.toPreSubmersivePresentation → ℂ) × (σ → ℂ)) :=
  (presentationAffineSplit P.toPreSubmersivePresentation
    (presentationPoint P.toPreSubmersivePresentation x)).transOpenPartialHomeomorph
      (isContDiffImplicitAt_presentationComplement P x).implicitFunctionData.toOpenPartialHomeomorph

theorem presentationAmbientChart_apply (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) (w : ι → ℂ) :
    presentationAmbientChart P x w =
      ((presentationCoordinateSplit P.toPreSubmersivePresentation
          (w - presentationPoint P.toPreSubmersivePresentation x)).1,
        fun j => eval w (P.relation j)) := by
  change (_, presentationComplementFamily P.toPreSubmersivePresentation
    (presentationPoint P.toPreSubmersivePresentation x)
    (presentationCoordinateSplit P.toPreSubmersivePresentation
      (w - presentationPoint P.toPreSubmersivePresentation x))) = _
  congr 1
  funext j
  simp [presentationComplementFamily, add_comm]

theorem presentationAmbientChart_center_mem_source
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    presentationPoint P.toPreSubmersivePresentation x ∈ (presentationAmbientChart P x).source := by
  change presentationCoordinateSplit P.toPreSubmersivePresentation
    (presentationPoint P.toPreSubmersivePresentation x -
      presentationPoint P.toPreSubmersivePresentation x) ∈
    (isContDiffImplicitAt_presentationComplement P x).implicitFunctionData.toOpenPartialHomeomorph.source
  simpa only [sub_self, map_zero] using
    (isContDiffImplicitAt_presentationComplement P x).implicitFunctionData.pt_mem_toOpenPartialHomeomorph_source

@[simp]
theorem presentationAmbientChart_center (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) :
    presentationAmbientChart P x (presentationPoint P.toPreSubmersivePresentation x) = 0 := by
  rw [presentationAmbientChart_apply]
  simp only [sub_self, map_zero, Prod.fst_zero, Prod.mk_eq_zero]
  refine ⟨trivial, ?_⟩
  funext j
  simpa using presentationPolynomials_vanish P.toPreSubmersivePresentation x j

/-- The chosen ambient inverse restricted to the zero-equation slice. -/
def presentationCoordinateInverse (P : Algebra.SubmersivePresentation ℂ S ι σ)
    (x : S →ₐ[ℂ] ℂ) (u : PresentationComplement P.toPreSubmersivePresentation → ℂ) : ι → ℂ :=
  (presentationAmbientChart P x).symm (u, 0)

/-- Analyticity at zero of the actual ambient inverse used by the zero-locus chart. -/
theorem analyticAt_presentationCoordinateInverse
    (P : Algebra.SubmersivePresentation ℂ S ι σ) (x : S →ₐ[ℂ] ℂ) :
    AnalyticAt ℂ (presentationCoordinateInverse P x) 0 := by
  let h := isContDiffImplicitAt_presentationComplement P x
  have hi := h.implicitFunctionData.contDiff_implicitFunction
    (n := ω) contDiffAt_fst h.contDiffAt (by simp)
  change ContDiffAt ℂ ω h.implicitFunctionData.toOpenPartialHomeomorph.symm
    (0, presentationComplementFamily P.toPreSubmersivePresentation
      (presentationPoint P.toPreSubmersivePresentation x) 0) at hi
  rw [presentationComplementFamily_zero] at hi
  have hz : ContDiffAt ℂ ω
      (fun u : PresentationComplement P.toPreSubmersivePresentation → ℂ =>
        (u, (0 : σ → ℂ))) 0 := contDiffAt_id.prodMk contDiffAt_const
  have hs := hi.comp (f := fun u : PresentationComplement P.toPreSubmersivePresentation → ℂ =>
    (u, (0 : σ → ℂ))) 0 hz
  have ha : ContDiffAt ℂ ω (presentationCoordinateInverse P x) 0 :=
    contDiffAt_const.add
      ((presentationCoordinateSplit P.toPreSubmersivePresentation).symm.contDiff.contDiffAt.comp 0 hs)
  exact ha.analyticAt

end ArithCoh.Archimedean
