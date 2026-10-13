module

public import RequestProject.Archimedean.WentworthPlumbingHaarSewingIsometryCore
public import Mathlib.Analysis.Normed.Group.InfiniteSum

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.GCongr

set_option autoImplicit false

/-!
# Conjugation of ACTUAL complex Haar operators by the plumbing seam

The physical angular identification is theta -> phi-theta on
AddCircle(2*pi). Its pullback on the ORIGINAL complete two-sided
complex Haar Hilbert space H was explicitly constructed as a
linear isometry from measure preservation.

For ANY bounded complex Haar operator B, this module forms
  S_phi o B o S_phi
using THAT GEOMETRIC sewing map, and proves this construction
is a complex continuous-linear map on the operator Banach space
with norm ≤ 1. It commutes with every norm-convergent operator
series. In particular, a concrete rank-one nuclear presentation
on the minus cap transfers to the plus cap with no increase
in its total rank-one mass, even if the underlying geometric
harmonic continuation does NOT commute with Fourier rotations.

No abstract unitary assumption and no spectral determinant
hypothesis is introduced. This construction does not by itself
identify the physical Neumann jump of a globally plumbed surface.

SOURCE ONLY; no Lean/lake compilation or recursive axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle

/-- The SAME original analytic sewing L² pullback, regarded
as a bounded complex-linear map, with the true Haar norm. -/
noncomputable def sewingHaarCLM (phi : Angle) : H →L[ℂ] H :=
  (angleExchangeHaarIsometry phi).toContinuousLinearMap

/-- The true physical sewing operator has operator norm ≤ 1,
directly from its original probability-Haar L² isometry. -/
theorem sewingHaarCLM_opNorm_le_one (phi : Angle) :
    ‖sewingHaarCLM phi‖ ≤ 1 := by
  apply (sewingHaarCLM phi).opNorm_le_bound (by norm_num)
  intro x
  change ‖angleExchangeHaarIsometry phi x‖ ≤ 1 * ‖x‖
  rw [angleExchangeHaarIsometry_norm]
  simp

/-- Transport of the SECOND compact exterior boundary operator
through the concrete seam angular identification.  Both sides
are the original complex-Haar boundary space H. -/
def sewingSandwich (phi : Angle) (B : H →L[ℂ] H) :
    H →L[ℂ] H :=
  (sewingHaarCLM phi).comp (B.comp (sewingHaarCLM phi))

/-- Exact norm control of geometric boundary operator conjugation
by the ORIGINAL sewing involution, WITHOUT assuming B is Fourier
diagonal or commutes with the angular reflection. -/
theorem sewingSandwich_norm_le (phi : Angle)
    (B : H →L[ℂ] H) :
    ‖sewingSandwich phi B‖ ≤ ‖B‖ := by
  let U := sewingHaarCLM phi
  have hU : ‖U‖ ≤ 1 := sewingHaarCLM_opNorm_le_one phi
  have hB : ‖B.comp U‖ ≤ ‖B‖ * ‖U‖ :=
    ContinuousLinearMap.opNorm_comp_le B U
  calc
    ‖sewingSandwich phi B‖ =
        ‖U.comp (B.comp U)‖ := rfl
    _ ≤ ‖U‖ * ‖B.comp U‖ :=
      ContinuousLinearMap.opNorm_comp_le U (B.comp U)
    _ ≤ ‖U‖ * (‖B‖ * ‖U‖) :=
      mul_le_mul_of_nonneg_left hB (norm_nonneg U)
    _ ≤ 1 * (‖B‖ * 1) := by
      gcongr
    _ = ‖B‖ := by ring

/-- Conjugation is COMPLEX-linear even though the coordinate
map theta -> phi-theta is orientation reversing. There is NO
complex conjugation of the VALUES of a boundary function. -/
def sewingSandwichLinear (phi : Angle) :
    (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) where
  toFun := sewingSandwich phi
  map_add' := by
    intro B D
    apply ContinuousLinearMap.ext
    intro x
    simp only [sewingSandwich, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, map_add]
  map_smul' := by
    intro c B
    apply ContinuousLinearMap.ext
    intro x
    simp only [sewingSandwich, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, map_smul, RingHom.id_apply]

/-- Norm-one complex-linear action on the original BANACH space
of bounded operators. This is the correct level for transporting
the previously constructed convergent rank-one operator sums. -/
def sewingSandwichCLM (phi : Angle) :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  (sewingSandwichLinear phi).mkContinuous 1 (by
    intro B
    simpa only [one_mul] using sewingSandwich_norm_le phi B)

/-- Termwise sewing of any ORIGINAL norm-convergent operator
series, proved through the genuine continuous operator map;
this is NOT a formally illicit interchange of a distributional
trace with an infinite summation. -/
theorem sewingSandwich_tsum (phi : Angle)
    (F : ℕ → H →L[ℂ] H) (hF : Summable F) :
    sewingSandwich phi (∑' n : ℕ, F n) =
      ∑' n : ℕ, sewingSandwich phi (F n) := by
  exact (sewingSandwichCLM phi).map_tsum hF

/-- The norm of each rank-one transfer summand does not increase
under actual physical angular sewing of the second cap. -/
theorem sewingSandwich_rankOne_norm_le (phi : Angle)
    (u v : H) :
    ‖sewingSandwich phi (InnerProductSpace.rankOne ℂ u v)‖ ≤
      ‖InnerProductSpace.rankOne ℂ u v‖ :=
  sewingSandwich_norm_le phi _

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
