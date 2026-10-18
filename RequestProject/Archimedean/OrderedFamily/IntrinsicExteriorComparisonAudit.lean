import RequestProject.Archimedean.OrderedFamily.IntrinsicExteriorComparison
import RequestProject.RelativeCanonical.PullbackLocalFramesCore

noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.Mumford.OriginalConormal

#check @determinantLineIntrinsicExteriorIso
#check @conormalExteriorFrame_coordinate_restrict
#check @conormalExteriorFrame_coordinate_cocycle
#check @determinantLineChangeAtlas
#print axioms determinantLineIntrinsicExteriorIso
#print axioms conormalExteriorFrame_coordinate_restrict
#print axioms conormalExteriorFrame_coordinate_cocycle
#print axioms determinantLineChangeAtlas

variable {X : Scheme.{0}} {F : X.Modules} {n : ℕ} {ι : Type}
  (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)
  (hU : (⨆ i, U i) = ⊤)

example : Scheme.Modules.det n F ≅ determinantLine U A :=
  determinantLineIntrinsicExteriorIso U A hU

example : LocallyRankOne (Scheme.Modules.det n F) := by
  apply locallyRankOne_of_iso (determinantLineIntrinsicExteriorIso U A hU)
  intro x
  have hx : x ∈ ⨆ i, U i := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  exact ⟨U i, hi, ⟨chartRestrictIso (determinantCocycle U A) i⟩⟩
