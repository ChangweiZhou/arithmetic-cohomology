module

public import RequestProject.SerreLambda.ExtAtlasFrameTransition
public import RequestProject.SerreLambda.ExtAtlasExtCoordinates

/-! The actual common-open Ext coordinates obey the existing S5B normal
cocycle. The scalar coordinate comes from the actual signed Ext/conormal
comparison, and its sign is the previously verified exterior-adapter sign. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Geom

/-- Transport a common signed coordinate change through a ring map. -/
theorem signedCoordinateChange {R S : Type*} [CommRing R] [CommRing S]
    (β : R →+* S) (x y ε p q a : R) (z : S)
    (hx : x = ε * p) (hy : y = ε * q) (hp : p = a * q)
    (ha : β a = z) : β x = z * β y := by
  rw [hx, hy, hp, map_mul, map_mul, map_mul, ← ha]
  ring

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c) [(immersionIdealSheaf i).IsQuasicoherent]

/-- The actual signed Ext/conormal frame coordinate on a common affine open. -/
def atlasExtFrameCoordinate (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j)
    (e : Ext (ModuleCat.of Γ(Y, V) (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
      (ModuleCat.of Γ(Y, V) Γ(Y, V)) c) : Γ(X, i ⁻¹ᵁ V) :=
  affineQuotientEquiv (i.app V) (i.app_surjective V hV)
    (dualDeterminantFrame (ExtEquationChange.regularConormalBasisOfIdeal
      (atlasEquationFamilyOn A j h) (atlasEquationFamilyOn_regular A j hV h)
      (RingHom.ker (i.app V).hom) (atlasEquationFamilyOn_ideal A j hV h))
      (equationExtConormalAtIdeal (atlasEquationFamilyOn A j h)
        (atlasEquationFamilyOn_regular A j hV h) (RingHom.ker (i.app V).hom)
        (atlasEquationFamilyOn_ideal A j hV h) e))

/-- Genuine Ext classes satisfy the original global inverse-determinant cocycle. -/
theorem atlasExtFrameCoordinate_cocycle (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k)
    (e : Ext (ModuleCat.of Γ(Y, V) (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))
      (ModuleCat.of Γ(Y, V) Γ(Y, V)) c) :
    atlasExtFrameCoordinate A j hV hj e =
      resO (le_inf (i.preimage_mono hj) (i.preimage_mono hk))
        ((normalDeterminantCocycle (atlasConormalCover A) (atlasConormalCoordinates A)).transition j k) *
      atlasExtFrameCoordinate A k hV hk e := by
  have hx := equationExtConormalAtIdeal_coordinate
    (atlasEquationFamilyOn A j hj) (atlasEquationFamilyOn_regular A j hV hj)
    (RingHom.ker (i.app V).hom) (atlasEquationFamilyOn_ideal A j hV hj) e
  have hy := equationExtConormalAtIdeal_coordinate
    (atlasEquationFamilyOn A k hk) (atlasEquationFamilyOn_regular A k hV hk)
    (RingHom.ker (i.app V).hom) (atlasEquationFamilyOn_ideal A k hV hk) e
  have hp := atlasExtQuotientCoordinate_transition A j k hV hj hk e
  have hd := atlasNormalDeterminantCocycle_equation_matrix A j k hj hk
    (atlasEquationMatrix A j k hV hj hk) (atlasEquationMatrix_spec A j k hV hj hk)
  have ha := (RingHom.quotientKerEquivOfSurjective_apply_mk
    (i.app_surjective V hV) (atlasEquationMatrix A j k hV hj hk).det).trans hd.symm
  have actualResult := signedCoordinateChange
    (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom
    _ _ _ _ _ _ _ hx hy hp ha
  exact actualResult

end ArithCoh.SerreLambda
