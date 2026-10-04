module

public import RequestProject.PNSerreDuality.S3BDualSheafRows
public import RequestProject.SerreLambda.S3BDualAffineBasis

/-! On the actual ambient affine basis, the evaluated global dual sheaf
complex has the previously prescribed local Ext homology and concentration. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
    {c : ℕ} (A : RegularImmersionAtlas i c)

/-- The actual evaluated global sheaf complex is concentrated in codimension c
on every member of the proved ambient basis, including the complement of the image. -/
theorem s3bDualSheafSectionHomology_eq_zero_of_ne_codimension
    (V : (space R N).Opens) (hV : s3bDualAdmissibleAffine i L A V)
    (q : ℕ) (hq : q ≠ c)
    (z : (s3bDualSheafSectionComplex R N ((Scheme.Modules.pushforward i).obj L) V).homology q) :
    z = 0 := by
  obtain ⟨hV, a, ha, hcase⟩ := hV
  let e := ((HomologicalComplex.homologyFunctor (ModuleCat Γ(space R N, V)) (.up ℕ) q).mapIso
    (s3bDualSheafSectionHomRowIso R N ((Scheme.Modules.pushforward i).obj L) V a ha)).toLinearEquiv
  apply e.injective
  rw [map_zero]
  rcases hcase with hempty | ⟨j, T, hj, hT, ⟨t⟩⟩
  · exact s3bAffineHomRow_eq_zero_of_preimage_eq_bot i L hV a ha hempty q (e z)
  · exact s3bAffineHomRow_eq_zero_of_ne_codimension i L A j t hV hj hT a ha q hq (e z)

/-- The top section homology of the original global complex has the original
signed equation/line/omega quotient coordinate on a simultaneous chart. -/
def s3bDualSheafTopSectionQuotientEquiv (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ T) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    (s3bDualSheafSectionComplex R N ((Scheme.Modules.pushforward i).obj L) V).homology c
      ≃ₗ[Γ(space R N, V)] (Γ(space R N, V) ⧸ RingHom.ker (i.app V).hom) :=
  (((HomologicalComplex.homologyFunctor (ModuleCat Γ(space R N, V)) (.up ℕ) c).mapIso
    (s3bDualSheafSectionHomRowIso R N ((Scheme.Modules.pushforward i).obj L) V a ha)).toLinearEquiv).trans
    (s3bAffineTopExtQuotientEquiv i L A j t hV hj hL a ha)

end ArithCoh.SerreLambda
