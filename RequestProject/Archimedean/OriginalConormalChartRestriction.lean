import RequestProject.Archimedean.ClosedImmersionIdealQuasicoherent

/-! The original affine conormal comparison with the source chart kept in
its independently specified original form. -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean

def originalClosedConormalAffineTensorIsoLE {X Y : Scheme.{u}} (i : X ⟶ Y)
    [IsClosedImmersion i] (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V) (e : V = i ⁻¹ᵁ U) :
    (immersionConormalSheaf i).restrict hV.fromSpec ≅
      tilde ((ModuleCat.extendScalars (i.appLE U V e.le).hom).obj
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.appLE U V e.le).hom))) := by
  subst V
  let T (f : Γ(Y, U) ⟶ Γ(X, i ⁻¹ᵁ U)) :=
    tilde ((ModuleCat.extendScalars f.hom).obj
      (ModuleCat.of Γ(Y, U) (RingHom.ker f.hom)))
  change (immersionConormalSheaf i).restrict hV.fromSpec ≅
    T (i.appLE U (i ⁻¹ᵁ U) le_rfl)
  rw [Scheme.Hom.appLE_eq_app]
  exact originalClosedConormalAffineTensorIso i U hU

end ArithCoh.Archimedean
