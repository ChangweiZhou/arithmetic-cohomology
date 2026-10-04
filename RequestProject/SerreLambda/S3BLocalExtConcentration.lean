module

public import RequestProject.SerreLambda.S3BFramedExtCoordinates
public import RequestProject.SerreLambda.RegularSequenceExtVanishing

/-! The actual affine S3B omega-valued Hom row is concentrated in the
regular-immersion codimension after using genuine local L and omega frames.
This consumes the existing actual regular-sequence Ext vanishing theorem. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

section Rings
variable {B : Type} [CommRing B] {c : ℕ}

theorem equationExtAtIdeal_eq_zero_of_ne_top (f : Fin c → B)
    (hf : RegularEquationFamily c f) (I : Ideal B) (hfI : familyIdeal f = I)
    (q : ℕ) (hq : q ≠ c)
    (x : Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) q) : x = 0 := by
  subst I
  exact equationExt_eq_zero_of_ne_top f hf q hq x

/-- The original signed quotient frame, restricted to the ambient action. -/
def equationExtSignedBaseEquiv (f : Fin c → B)
    (hf : RegularEquationFamily c f) (I : Ideal B) (hfI : familyIdeal f = I) :
    Ext (ModuleCat.of B (B ⧸ I)) (ModuleCat.of B B) c ≃ₗ[B] (B ⧸ I) where
  toEquiv := (equationExtModuleFrameAtIdeal f hf I hfI).toLinearEquiv.toEquiv
  map_add' := (equationExtModuleFrameAtIdeal f hf I hfI).hom.hom.map_add
  map_smul' r x := by
    letI := quotientExtModule I (ModuleCat.of B B) c
    have h := (equationExtModuleFrameAtIdeal f hf I hfI).hom.hom.map_smul
      (Ideal.Quotient.mk I r) x
    simpa only [quotientExt_mk_smul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq] using h

end Rings

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
    {c : ℕ} (A : RegularImmersionAtlas i c)
    (j : A.ι) {U : X.Opens}
    (t : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ U) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

include A j t hV hj hL a ha in
/-- Every actual affine Hom-row class off the codimension is zero. Every
resolution term remains present in this row. -/
theorem s3bAffineHomRow_eq_zero_of_ne_codimension (q : ℕ) (hq : q ≠ c)
    (z : (s3bAffineHomRow R N ((Scheme.Modules.pushforward i).obj L) V).homology q) :
    z = 0 := by
  let e := (s3bAffineHomRowExtEquiv R N ((Scheme.Modules.pushforward i).obj L)
    V hV a ha q).trans
      (framedExtEquiv (RingHom.ker (i.app V).hom)
        (sourceLineCoefficientFrame i L t V hV hL) (omegaCoefficientFrame R N V a ha) q)
  apply e.injective
  rw [map_zero]
  exact equationExtAtIdeal_eq_zero_of_ne_top
    (atlasEquationFamilyOn A j hj) (atlasEquationFamilyOn_regular A j hV hj)
    (RingHom.ker (i.app V).hom) (atlasEquationFamilyOn_ideal A j hV hj) q hq (e z)

/-- In the codimension, the actual affine Hom-row homology identifies
with the actual source quotient as an ambient-ring module, with signed coordinate. -/
def s3bAffineTopExtQuotientEquiv :
    (s3bAffineHomRow R N ((Scheme.Modules.pushforward i).obj L) V).homology c
      ≃ₗ[Γ(space R N, V)] (Γ(space R N, V) ⧸ RingHom.ker (i.app V).hom) :=
  ((s3bAffineHomRowExtEquiv R N ((Scheme.Modules.pushforward i).obj L)
    V hV a ha c).trans
      (framedExtEquiv (RingHom.ker (i.app V).hom)
        (sourceLineCoefficientFrame i L t V hV hL) (omegaCoefficientFrame R N V a ha) c)).trans
    (equationExtSignedBaseEquiv (atlasEquationFamilyOn A j hj)
      (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
      (atlasEquationFamilyOn_ideal A j hV hj))

/-- The equivalence uses precisely the already checked actual coordinate. -/
theorem s3bAffineTopExtQuotientEquiv_apply
    (z : (s3bAffineHomRow R N ((Scheme.Modules.pushforward i).obj L) V).homology c) :
    s3bAffineTopExtQuotientEquiv i L A j t hV hj hL a ha z =
      s3bAtlasLineTopExtCoordinate i L A j t hV hj hL a ha a ha z := rfl

end ArithCoh.SerreLambda
