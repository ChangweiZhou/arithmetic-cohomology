import FaltingsRRAddedEquationProjection
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B] {n : ℕ} (F : Fin (n + 1) → B)
  (hF : RegularEquationFamily (n + 1) F)
/-- Division on the first actual syzygy satisfies the original multiplication
square. This identity attaches its pushout to the literal Cartier sequence. -/
theorem boundaryToOldQuotient_multiplication (z : EquationImage F 0) :
    cartierMultiplication F (boundaryToOldQuotient F hF z) =
      equationAugmentation (oldEquations F) z.val := by
  obtain ⟨⟨x,y⟩,hz⟩ := z.property
  have he : z = (equationDifferential F 0).rangeRestrict (x,y) :=
    Subtype.ext hz.symm
  rw [he, boundaryToOldQuotient_boundary]
  exact (oldAugmentation_appendedDifferential F x y).symm

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_BOUNDARY: actual multiplication square"
  h.flush
/-- The left square, entirely in the inherited original module structures. -/
private theorem cartierBoundary_leftLinear :
    (cartierMultiplication F).comp (boundaryToOldQuotient F hF) =
      (equationAugmentation (oldEquations F)).comp (EquationImage F 0).subtype :=
  LinearMap.ext (boundaryToOldQuotient_multiplication F hF)

/-- The original augmentation square in those same module structures. -/
private theorem cartierBoundary_rightLinear :
    (cartierProjection F).comp (equationAugmentation (oldEquations F)) =
      equationAugmentation F :=
  LinearMap.ext (cartierProjection_augmentation F)

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED_CARTIER_MAP: both original LINEAR squares elaborated"
  h.flush

/-- The literal row morphism, with the degree-zero component already
written as the actual quotient-division map, avoiding recursive syzygy unfolding. -/
def cartierBoundaryRowMap : equationResolutionRow F 0 ⟶ cartierRow F := by
  run_tac do
    let h ← IO.getStderr
    h.putStrLn "ADDED_CARTIER_MAP: actual row morphism target elaborated"
    h.flush
  refine { τ₁ := ModuleCat.ofHom (boundaryToOldQuotient F hF)
           τ₂ := ModuleCat.ofHom (equationAugmentation (oldEquations F))
           τ₃ := 𝟙 _
           comm₁₂ := ?_
           comm₂₃ := ?_ }
  · run_tac do
      let h ← IO.getStderr
      h.putStrLn "ADDED_CARTIER_MAP: all three literal components elaborated"
      h.flush
    exact congrArg
      (fun u : EquationImage F 0 →ₗ[B] B ⧸ Ideal.span (Set.range (oldEquations F)) =>
        ModuleCat.ofHom u) (cartierBoundary_leftLinear F hF)
  · run_tac do
      let h ← IO.getStderr
      h.putStrLn "ADDED_CARTIER_MAP: original left square accepted"
      h.flush
    exact (congrArg
      (fun u : EquationTerm B (n+1) 0 →ₗ[B] B ⧸ Ideal.span (Set.range F) =>
        ModuleCat.ofHom u) (cartierBoundary_rightLinear F)).trans
          (Category.comp_id _).symm

end ArithCoh.Faltings.RRExtraEquation
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RRExtraEquation.cartierBoundaryRowMap
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
