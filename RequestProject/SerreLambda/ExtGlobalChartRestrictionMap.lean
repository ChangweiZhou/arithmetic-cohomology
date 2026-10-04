module

public import RequestProject.SerreLambda.ExtAffineConormalMapUnit

/-! The source-ring restriction map for the actual conormal chart models.
It is induced by the original structure-sheaf restriction and literal
Ideal.mapCotangent, using the existing quotient/source-ring identifications. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  {U V : Y.Opens} (h : V ≤ U) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

/-- The genuine quotient/source-ring square, as a square of affine schemes. -/
theorem conormalSourceSpec_square :
    Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op) ≫
      Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom) =
    Spec.map (CommRingCat.ofHom
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  exact (affineQuotientEquiv_restriction i h hU hV x).symm

/-- The canonical pullback comparison for that actual source-ring square. -/
def conormalSourcePullbackComparison
    (M : (Spec (CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))).Modules) :
    (Scheme.Modules.pullback
      (Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op))).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
          (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj M) ≅
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom))).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
          (immersionQuotientRestriction i h)))).obj M) :=
  (Scheme.Modules.pullbackComp
    (Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op))
    (Spec.map (CommRingCat.ofHom
      (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).app M ≪≫
    (Scheme.Modules.pullbackCongr (conormalSourceSpec_square i h hU hV)).app M ≪≫
    (Scheme.Modules.pullbackComp
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom))
      (Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)))).symm.app M

/-- Actual conormal restriction after the canonical source-ring transports.
The coefficient sheaf map underneath is independently induced by mapCotangent. -/
def sourceConormalTildeBaseChangeMap :
    (Scheme.Modules.pullback
      (Spec.map (X.presheaf.map (homOfLE (i.preimage_mono h)).op))).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
          (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
          (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
            (RingHom.ker (i.app U).hom).Cotangent))) ⟶
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom))).obj
        (tilde (ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
          (RingHom.ker (i.app V).hom).Cotangent)) :=
  (conormalSourcePullbackComparison i h hU hV
    (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
      (RingHom.ker (i.app U).hom).Cotangent))).hom ≫
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom))).map
      (X := (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
        (immersionQuotientRestriction i h)))).obj
          (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
            (RingHom.ker (i.app U).hom).Cotangent)))
      (Y := tilde (ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
        (RingHom.ker (i.app V).hom).Cotangent))
      (conormalTildeBaseChangeMap i h)

end ArithCoh.SerreLambda
