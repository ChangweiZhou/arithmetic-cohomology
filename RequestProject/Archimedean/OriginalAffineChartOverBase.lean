import RequestProject.Reuse.AnthropicKaehlerModule
import Mathlib.AlgebraicGeometry.AffineScheme

/-! The original canonical affine chart lies over its original base for the
actual section-algebra structure. The compatibility is derived from the
structural scheme map, rather than supplied as chart data. -/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean
universe u
variable {k : Type u} [CommRing k] {X : Scheme.{u}}
  (f : X ⟶ Spec (CommRingCat.of k))

theorem originalAffineChart_over (U : X.Opens) (hU : IsAffineOpen U) :
    letI := f.sectionsAlgebra U
    hU.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) := by
  letI := f.sectionsAlgebra U
  change hU.fromSpec ≫ f =
    Spec.map ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U le_top)
  rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
  exact (IsAffineOpen.SpecMap_appLE_fromSpec f
    (isAffineOpen_top (Spec (CommRingCat.of k))) hU le_top).symm

end ArithCoh.Archimedean
