import RequestProject.Archimedean.OrderedFamily.LocalRankExtension

/-! Ordinary-import audit of the actual local rank extension theorem.
The example repeats its full geometric and frame hypotheses explicitly. -/

open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical

example {B : Scheme.{0}} {S : ShortComplex B.Modules} {k : ℕ}
    (hS : S.ShortExact) (hL : LocallyRankOne S.X₁)
    (hP : ∀ x : B, ∃ V : B.Opens, x ∈ V ∧
      Nonempty (ModuleRankFrameOn S.X₃ V k)) :
    ∀ x : B, ∃ V : B.Opens, x ∈ V ∧
      Nonempty (ModuleRankFrameOn S.X₂ V (k + 1)) :=
  ArithCoh.Archimedean.OrderedFamily.locallyRankFrame_middle_of_shortExact hS hL hP

set_option pp.universes true in
#check @ArithCoh.Archimedean.OrderedFamily.locallyRankFrame_middle_of_shortExact

#print axioms ArithCoh.Archimedean.OrderedFamily.locallyRankFrame_middle_of_shortExact
