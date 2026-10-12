module

public import RequestProject.Archimedean.WentworthPlumbingHaarSewingSandwich
public import RequestProject.Archimedean.WentworthGeometricTransferRankOneAdjoint
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option autoImplicit false

/-!
# A rank-one geometric DtN correction remains rank ONE after real sewing

A possible false shortcut would be to treat the original geometric
exterior continuation as Fourier-diagonal under the neck twist.
It need NOT commute with the angular reflection.

Instead, the ACTUAL Haar sewing isometry S is applied to the
entire rank-one Hilbert operator:
  S rankOne(u,v) S = rankOne(Su, S†v).

This identity is proved through the original adjoint law for
rank-one composition and complex-linear scalar action of the
genuine sewing operator. It does NOT assume S†=S, although
that follows from the separate full-Haar involution/isometry.
Consequently all four signed rank-one pieces from the SECOND
original compact exterior stay genuinely rank one after
transport to the first cap's physical boundary Haar space.

This supplies the exact source needed to attach a trace-nuclear
rather than just bounded-operator perturbation to the two-cap
sewing model. It is not a Schatten-1 determinant theorem.

SOURCE ONLY, no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

open ArithCoh.Archimedean.WentworthCircle
open InnerProductSpace

/-- EXACT two-sided sewing transport of a rank-one Hilbert
operator. Note the ADJOINT on the second vector: no Fourier
diagonalization or unjustified coefficientwise commutation is used. -/
theorem sewingSandwich_rankOne
    (phi : Angle) (u v : H) :
    sewingSandwich phi (rankOne ℂ u v) =
      rankOne ℂ
        (sewingHaarCLM phi u)
        ((sewingHaarCLM phi).adjoint v) := by
  let U := sewingHaarCLM phi
  change U.comp ((rankOne ℂ u v).comp U) =
    rankOne ℂ (U u) (U.adjoint v)
  rw [InnerProductSpace.rankOne_comp]
  apply ContinuousLinearMap.ext
  intro f
  simp only [ContinuousLinearMap.comp_apply,
    rankOne_apply, map_smul]

/-- The individual physical second-cap rank-one singular-value
mass does NOT increase when its source and target are identified
by the original measure-preserving angular sewing map. -/
theorem sewingSandwich_rankOne_mass_bound
    (phi : Angle) (u v : H) :
    ‖rankOne ℂ
      (sewingHaarCLM phi u)
      ((sewingHaarCLM phi).adjoint v)‖ ≤
      ‖rankOne ℂ u v‖ := by
  rw [← sewingSandwich_rankOne]
  exact sewingSandwich_norm_le phi _

/-- The original sewing conjugation maps every absolutely
summable rank-one operator series into another sum of
LITERAL rank-one operators, with the SAME control of total
nuclear presentation mass. No trace-ideal object is assumed. -/
theorem sewingSandwich_rankOneSeries
    (phi : Angle) (u v : ℕ → H)
    (hSum : Summable (fun n : ℕ =>
      ‖rankOne ℂ (u n) (v n)‖)) :
    Summable (fun n : ℕ =>
      ‖rankOne ℂ
        (sewingHaarCLM phi (u n))
        ((sewingHaarCLM phi).adjoint (v n))‖) := by
  apply Summable.of_nonneg_of_le
    (fun n => norm_nonneg _)
    (fun n => sewingSandwich_rankOne_mass_bound phi (u n) (v n))
    hSum

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
