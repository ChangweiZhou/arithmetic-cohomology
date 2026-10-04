module

public import RequestProject.SerreLambda.S3BDualCycleCoordinates
public import RequestProject.SerreLambda.ExtAtlasFrameTransition

/-! The prescribed signed cycle coordinate on the actual source section ring.
The quotient/source-ring isomorphism is the original closed-immersion map;
its restriction and frame laws are derived from those actual maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre ArithCoh.Geom
namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
    {c : ℕ} (A : RegularImmersionAtlas i c)

/-- Actual source-ring coefficient of an actual cycle-sheaf section. -/
def s3bDualCycleSourceCoordinate (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ T) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V)
      →+ Γ(X, i ⁻¹ᵁ V) :=
  (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toAddEquiv.toAddMonoidHom.comp
    (s3bDualCycleQuotientCoordinate i L A j t hV hj hL a ha).toAddMonoidHom

@[simp] theorem s3bDualCycleSourceCoordinate_apply (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ T) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V)) :
    s3bDualCycleSourceCoordinate i L A j t hV hj hL a ha z =
      affineQuotientEquiv (i.app V) (i.app_surjective V hV)
        (s3bDualCycleQuotientCoordinate i L A j t hV hj hL a ha z) := rfl

/-- Ambient scalars act through the literal embedding section map. -/
theorem s3bDualCycleSourceCoordinate_smul (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ T) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (r : Γ(space R N, V))
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V)) :
    s3bDualCycleSourceCoordinate i L A j t hV hj hL a ha (r • z) =
      i.app V r * s3bDualCycleSourceCoordinate i L A j t hV hj hL a ha z := by
  rw [s3bDualCycleSourceCoordinate_apply, s3bDualCycleSourceCoordinate_apply,
    map_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_mul]
  rw [show affineQuotientEquiv (i.app V) (i.app_surjective V hV)
      (Ideal.Quotient.mk _ r) = i.app V r from
    RingHom.quotientKerEquivOfSurjective_apply_mk (i.app_surjective V hV) r]

/-- Restriction is the original source structure-sheaf restriction. -/
theorem s3bDualCycleSourceCoordinate_restriction (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {U V : (space R N).Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hj : U ≤ A.U j) (hL : i ⁻¹ᵁ U ≤ T) (h : V ≤ U)
    (a : Fin (N + 1)) (ha : U ≤ stdOpen R N a)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, U)) :
    s3bDualCycleSourceCoordinate i L A j t hV (h.trans hj)
        ((i.preimage_mono h).trans hL) a (h.trans ha)
        ((s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c).presheaf.map
          (homOfLE h).op z) =
      resO (i.preimage_mono h) (s3bDualCycleSourceCoordinate i L A j t hU hj hL a ha z) := by
  rw [s3bDualCycleSourceCoordinate_apply, s3bDualCycleSourceCoordinate_apply,
    s3bDualCycleQuotientCoordinate_restriction i L A j t hU hV hj hL h a ha]
  exact affineQuotientEquiv_restriction i h hU hV _

/-- All three actual geometric factors are retained in the source-ring coordinate change. -/
theorem s3bDualCycleSourceCoordinate_transition (j k : A.ι) {T T' : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    (t' : L.restrict T'.ι ≅ SheafOfModules.unit T'.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k)
    (hL : i ⁻¹ᵁ V ≤ T) (hL' : i ⁻¹ᵁ V ≤ T')
    (a b : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (hb : V ≤ stdOpen R N b)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V)) :
    s3bDualCycleSourceCoordinate i L A j t hV hj hL a ha z =
      ((i.app V (atlasEquationMatrix A j k hV hj hk).det *
        i.app V (omegaCoefficientTransition R N V a b ha hb)) *
        lineTransition (lineCoordinatesOfRestrictionIso t') (lineCoordinatesOfRestrictionIso t)
          (i ⁻¹ᵁ V) hL' hL) *
      s3bDualCycleSourceCoordinate i L A k t' hV hk hL' b hb z := by
  rw [s3bDualCycleSourceCoordinate_apply, s3bDualCycleSourceCoordinate_apply,
    s3bDualCycleQuotientCoordinate_transition i L A j k t t' hV hj hk hL hL' a b ha hb]
  simp only [map_mul, sourceLineTransitionUnit_inv_coe, RingEquiv.apply_symm_apply,
    affineQuotientEquiv, RingHom.quotientKerEquivOfSurjective_apply_mk]

end ArithCoh.SerreLambda
