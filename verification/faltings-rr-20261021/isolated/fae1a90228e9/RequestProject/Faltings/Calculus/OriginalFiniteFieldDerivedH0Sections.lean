module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.DRR.Divisor.H0LinearSectionsCore


/-! The actual derived degree-zero cohomology is linearly equivalent to literal
sections for the same base-ring homomorphism. Reuse the accepted H0Sec naturality
rather than importing an unrelated cohomology facade. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.Calculus

/-- The exact original base-ring-linear H0-to-sections comparison. -/
noncomputable def originalDerivedH0_sectionsLinearEquiv
    {X : Scheme.{0}} {R : Type} [CommRing R]
    (φ : R →+* Γ(X, ⊤)) (L : X.Modules) :
    letI : Module R Γ(L, ⊤) := Module.compHom Γ(L, ⊤) φ
    HR φ L 0 ≃ₗ[R] Γ(L, ⊤) := by
  letI : Module R Γ(L, ⊤) := Module.compHom Γ(L, ⊤) φ
  let e := H0Sec φ L
  refine { e with map_smul' := ?_ }
  intro r z
  change e (r • z) = (φ r) • e z
  simpa only [e, baseSec, resO_refl] using H0Sec_smul φ L r z

end ArithCoh.Faltings.Calculus
