import RequestProject.DRR.Divisor.InsertionGeometricCore

/-! Three exact original insertion cohomology maps only. No H¹-vanishing
assumption, class identity, splitting, or reconstructed map is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct
namespace ArithCoh.DRR.Divisor
variable {R : Type} [CommRing R] {X : Scheme.{0}}
  {p : X ⟶ Spec (CommRingCat.of R)} (E : RelEffCartierDivisor p)
  (N : X.Modules) (hN : LocallyRankOne N)

/-- The actual degree-zero cohomology map of the divisor kernel inclusion. -/
def acyclicInsertionInjection :
    HR (baseHom p) (twistDown E.ι N) 0 →ₗ[R] HR (baseHom p) N 0 :=
  H'mapR (baseAction (baseHom p) (twistDown E.ι N)) (baseAction (baseHom p) N)
    (ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).f
    (insertion_comm₁ E N) 0 ⊤


/-- The actual restriction map, still expressed as cohomology on `X`. -/
def insertionRestrictionOnX :
    HR (baseHom p) N 0 →ₗ[R] HR (baseHom p) (restrictQuot E.ι N) 0 :=
  H'mapR (baseAction (baseHom p) N) (baseAction (baseHom p) (restrictQuot E.ι N))
    (ArithCoh.TwistGeneration.abelianKernelSequence
      ((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app N)).g
    (insertion_comm₂ E N) 0 ⊤


/-- Restriction to the actual divisor cohomology via closed-immersion transport. -/
def acyclicInsertionRestriction :
    HR (baseHom p) N 0 →ₗ[R]
      HR (baseHom (E.ι ≫ p)) ((Scheme.Modules.pullback E.ι).obj N) 0 :=
  (restrictQuot_linearEquiv E.ι p N 0).toLinearMap ∘ₗ insertionRestrictionOnX E N


end ArithCoh.DRR.Divisor
