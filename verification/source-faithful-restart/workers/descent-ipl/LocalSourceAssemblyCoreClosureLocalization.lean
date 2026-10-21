import LocalSourceAssemblyCoreFunctionLocalization
import ActualOriginalAllLogDiagramVerticesCoreCovers

/-! One extension of the WHOLE original core function-field localization to
its ORIGINAL algebraic closure. The same map simultaneously transports every
algebraic-function root and every actual connected cover's geometric points.
No per-cover or per-root embedding is chosen. This is a generic geometric
localization, not point evaluation into p-adic constants and not a claim of a
canonical source arithmetic path or full Lambda diagram. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoreClosureLocalization

open Iut.Anabelian NumberField
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open LocalSourceAssemblyCoreFunctionLocalization

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27
local notation "F" => CoreFunctions h27 D S
local notation "A" => Closure h27 D S
local notation "Ω" => NativeFunctionClosure D w

/-- One actual extension of the already constructed whole function map. -/
def closureValue : A →+* Ω := by
  letI : Algebra F Ω := (functionValue h27 D S w).toAlgebra
  letI : Module.IsTorsionFree F A := DivisionSemiring.to_moduleIsTorsionFree
  letI : Module.IsTorsionFree F Ω := DivisionSemiring.to_moduleIsTorsionFree
  exact (IsAlgClosed.lift : A →ₐ[F] Ω).toRingHom

/-- The chosen whole extension agrees with the SAME original function map. -/
theorem closureValue_base (f : F) :
    closureValue h27 D S w (algebraMap F A f) = functionValue h27 D S w f := by
  letI : Algebra F Ω := (functionValue h27 D S w).toAlgebra
  letI : Module.IsTorsionFree F A := DivisionSemiring.to_moduleIsTorsionFree
  letI : Module.IsTorsionFree F Ω := DivisionSemiring.to_moduleIsTorsionFree
  exact (IsAlgClosed.lift : A →ₐ[F] Ω).commutes f

/-- ALL original algebraic-function root choices keep their literal equations. -/
theorem closureValue_root (n : ℕ) (a : A) (f : F)
    (ha : a ^ n = algebraMap F A f) :
    closureValue h27 D S w a ^ n = functionValue h27 D S w f := by
  rw [← map_pow, ha, closureValue_base]

/-- Whole-field constants still use the original finite-place coefficient map. -/
theorem closureValue_constants (a : WholeField D) :
    closureValue h27 D S w (algebraMap (WholeField D) A a) =
      algebraMap (Iut.localCompletion (D.V.sectFin w)) Ω
        (finiteValue D w a) := by
  rw [IsScalarTower.algebraMap_apply (WholeField D) F A,
    closureValue_base, functionValue_constants]

/-- An actual point on ANY original root-stack cover, localized by the SAME
whole closure map. No covering object is replaced. -/
def localizedPoint (X : Cover h27 D S) (t : Fiber h27 D S X) : X.curve.A →+* Ω :=
  (closureValue h27 D S w).comp t.val.toRingHom

/-- The actual original core marking is retained on every cover point. -/
theorem localizedPoint_core (X : Cover h27 D S) (t : Fiber h27 D S X) (x : S.core.A) :
    localizedPoint h27 D S w X t (X.toCore.f x) =
      functionValue h27 D S w (algebraMap S.core.A F x) := by
  have ht := DFunLike.congr_fun t.property x
  change t.val (X.toCore.f x) = algebraMap S.core.A A x at ht
  change closureValue h27 D S w (t.val (X.toCore.f x)) = _
  rw [ht, IsScalarTower.algebraMap_apply S.core.A F A, closureValue_base]

/-- Naturality on EVERY actual original cover morphism, before any quotient. -/
theorem localizedPoint_natural {X Y : Cover h27 D S} (f : CoverHom h27 D S X Y)
    (t : Fiber h27 D S X) (y : Y.curve.A) :
    localizedPoint h27 D S w Y ((fiber h27 D S).map f t) y =
      localizedPoint h27 D S w X t (f.arrow.f y) := rfl

end Iut.SourceFaithful.LocalSourceAssemblyCoreClosureLocalization

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreClosureLocalization.closureValue_base
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreClosureLocalization.closureValue_root
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreClosureLocalization.closureValue_constants
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreClosureLocalization.localizedPoint_core
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreClosureLocalization.localizedPoint_natural
