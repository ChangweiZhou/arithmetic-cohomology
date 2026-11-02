module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.DRR.Divisor.PositiveTwistCommonFramesCore


/-!
# Actual inverse-line comparison for horizontal Serre duality

These are isomorphisms of genuine module sheaves, obtained on common frames
through the proved chart tensor isomorphism. Only their existence is used in
the ensuing Picard-class DRR theorem. No monoidal coherence or canonical
determinant isometry is claimed by this file.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 20000

open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.HorizontalIteration

variable {X : Scheme.{0}}

/-- Commuting two actual line-sheaf tensor factors through common frames. -/
def tensorCommLineIso (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G) :
    sheafTensor F G ≅ sheafTensor G F := by
  let c := commonFrames F G hF hG
  let f := lineFrameIso c.U c.A c.iSup_eq_top
  let g := lineFrameIso c.U c.B c.iSup_eq_top
  let p := productChartCocycle c.cocF c.cocG
  exact sheafTensorIso f.symm g.symm ≪≫
    chartTensorIso (g'' := p) (fun _ _ => rfl) c.iSup_eq_top ≪≫
    (chartTensorIso (g'' := p) (g := c.cocG) (g' := c.cocF)
      (fun _ _ => mul_comm _ _) c.iSup_eq_top).symm ≪≫
    sheafTensorIso g f

/-- Associating three actual line-sheaf factors on one common cover. -/
def tensorAssocLineIso (F G H : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) (hH : LocallyRankOne H) :
    sheafTensor (sheafTensor F G) H ≅ sheafTensor F (sheafTensor G H) := by
  let c := commonFrames F G hF hG
  let hframes := ArithCoh.SerreLambda.localFrames_of_locallyRankOne H hH
  let U : X → X.Opens := fun x => c.U x ⊓ (hframes x).choose
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, c.mem x, (hframes x).choose_spec.1⟩
  let A : ∀ x, ModuleTrivialOn F (U x) := fun x => (c.A x).mono inf_le_left
  let B : ∀ x, ModuleTrivialOn G (U x) := fun x => (c.B x).mono inf_le_left
  let D : ∀ x, ModuleTrivialOn H (U x) := fun x =>
    (hframes x).choose_spec.2.some.mono inf_le_right
  let f := lineFrameIso U A hU
  let g := lineFrameIso U B hU
  let h := lineFrameIso U D hU
  let a := lineFrameCocycle U A
  let b := lineFrameCocycle U B
  let d := lineFrameCocycle U D
  let ab := productChartCocycle a b
  let bd := productChartCocycle b d
  let abd := productChartCocycle ab d
  let left : sheafTensor (sheafTensor F G) H ≅ chartModule U abd :=
    sheafTensorIso (sheafTensorIso f.symm g.symm ≪≫
      chartTensorIso (g'' := ab) (fun _ _ => rfl) hU) h.symm ≪≫
      chartTensorIso (g'' := abd) (fun _ _ => rfl) hU
  let right : sheafTensor F (sheafTensor G H) ≅ chartModule U abd :=
    sheafTensorIso f.symm (sheafTensorIso g.symm h.symm ≪≫
      chartTensorIso (g'' := bd) (fun _ _ => rfl) hU) ≪≫
      chartTensorIso (g'' := abd) (fun i j => by
        change (a.transition i j * b.transition i j) * d.transition i j =
          a.transition i j * (b.transition i j * d.transition i j)
        exact mul_assoc _ _ _) hU
  exact left ≪≫ right.symm

end ArithCoh.DRR.HorizontalIteration
