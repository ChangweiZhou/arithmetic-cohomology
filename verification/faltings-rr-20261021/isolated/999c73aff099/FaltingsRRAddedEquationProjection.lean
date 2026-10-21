import FaltingsRRAddedEquationCartierRow
import RequestProject.SerreLambda.RegularSequenceExt
import RequestProject.BaseLinear.ExtClassNaturalityCore
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B] {n : ℕ} (F : Fin (n + 1) → B)
/-- Literal projection from the appended cone to the old complex, with the
unique alternating sign compatible with its actual negative lower differential. -/
def signedProjection (q : ℕ) :
    EquationTerm B (n + 1) (q + 1) →ₗ[B] EquationTerm B n q :=
  (-1 : B)^q • LinearMap.snd B (EquationTerm B n (q + 1)) (EquationTerm B n q)

@[simp] theorem signedProjection_apply (q : ℕ)
    (x : EquationTerm B n (q + 1)) (y : EquationTerm B n q) :
    signedProjection (B := B) (n := n) q (x,y) = (-1 : B)^q • y := rfl

/-- Actual differential compatibility, before Hom, Ext, or sheafification. -/
theorem signedProjection_differential (q : ℕ) :
    (equationDifferential (oldEquations F) q).comp
        (signedProjection (B := B) (n := n) (q + 1)) =
      (signedProjection (B := B) (n := n) q).comp
        (equationDifferential F (q + 1)) := by
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change equationDifferential (oldEquations F) q ((-1 : B)^(q+1) • y) =
    (-1 : B)^q • (-(equationDifferential (oldEquations F) q y))
  rw [map_smul, pow_succ, mul_neg_one, neg_smul, smul_neg]


run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_BOUNDARY: signed projection"
  h.flush
/-- A literal old boundary in the second component is again an old boundary.
This is the concrete positive-degree syzygy projection. -/
def imageProjection (q : ℕ) :
    EquationImage F (q + 1) →ₗ[B] EquationImage (oldEquations F) q :=
  ((LinearMap.snd B (EquationTerm B n (q + 1)) (EquationTerm B n q)).comp
    (EquationImage F (q + 1)).subtype).codRestrict _ (by
      rintro ⟨z,w,hw⟩
      refine ⟨-w.2, ?_⟩
      have hy := congrArg Prod.snd hw
      simpa only [equationDifferential_succ_succ, map_neg] using hy)

variable (hF : RegularEquationFamily (n + 1) F)

include hF in
private theorem boundaryProjection_kills_kernel :
    LinearMap.ker (equationDifferential F 0) ≤
      LinearMap.ker ((equationAugmentation (oldEquations F)).comp
        (LinearMap.snd B (EquationTerm B n 1) (EquationTerm B n 0))) := by
  rintro ⟨x,y⟩ hz
  obtain ⟨w,hw⟩ := equationDifferential_exact F hF 0 (x,y) hz
  have hy := congrArg Prod.snd hw
  apply (equationAugmentation_exact (oldEquations F) y).mpr
  refine ⟨-w.2, ?_⟩
  simpa only [equationDifferential_succ_succ, map_neg] using hy

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_BOUNDARY: kernel descended"
  h.flush
/-- The first syzygy map is canonical division by the last equation modulo
the original ideal. It is descended from the actual cone projection. -/
def boundaryToOldQuotient :
    EquationImage F 0 →ₗ[B] B ⧸ Ideal.span (Set.range (oldEquations F)) :=
  ((LinearMap.ker (equationDifferential F 0)).liftQ
    ((equationAugmentation (oldEquations F)).comp
      (LinearMap.snd B (EquationTerm B n 1) (EquationTerm B n 0)))
    (boundaryProjection_kills_kernel F hF)).comp
      (equationDifferential F 0).quotKerEquivRange.symm.toLinearMap

/-- On every actual boundary the division map is exactly the old augmentation
of the second component. This is the missing input of the first row square. -/
theorem boundaryToOldQuotient_boundary
    (x : EquationTerm B n 1) (y : EquationTerm B n 0) :
    boundaryToOldQuotient F hF
      ((equationDifferential F 0).rangeRestrict (x,y)) =
        equationAugmentation (oldEquations F) y := by
  change (LinearMap.ker (equationDifferential F 0)).liftQ _
    (boundaryProjection_kills_kernel F hF)
    ((equationDifferential F 0).quotKerEquivRange.symm
      ⟨equationDifferential F 0 (x,y), _⟩) = _
  rw [LinearMap.quotKerEquivRange_symm_apply_image]
  rfl

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_BOUNDARY: quotient division readback"
  h.flush
/-- All the actual syzygy maps, including the quotient division in degree zero. -/
def syzygyProjection : ∀ q,
    equationSyzygy F (q + 1) ⟶ equationSyzygy (oldEquations F) q
  | 0 => ModuleCat.ofHom (boundaryToOldQuotient F hF)
  | q + 1 => ModuleCat.ofHom ((-1 : B)^q • imageProjection F q)

end ArithCoh.Faltings.RRExtraEquation

open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RRExtraEquation.signedProjection_differential,
    ``ArithCoh.Faltings.RRExtraEquation.boundaryToOldQuotient_boundary] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
