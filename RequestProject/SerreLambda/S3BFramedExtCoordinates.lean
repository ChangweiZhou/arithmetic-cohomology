module

public import RequestProject.SerreLambda.FramedEquationExtCoordinates
public import RequestProject.SerreLambda.AffineLineFrameChanges
public import RequestProject.PNSerreDuality.S3BAffineDualRow

/-! Genuine local L and omegaPN frames in the actual affine S3B Ext row.
The transition includes the original equation determinant, the inverse of
the actual L transition, and the actual omegaPN coefficient transition. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

variable {R : Type} [CommRing R] {N : ℕ} {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    {c : ℕ} (A : RegularImmersionAtlas i c)

/-- The actual local top Ext class, in original equation, L, and canonical
coefficient frames. The verified exterior reversal is retained. -/
def atlasLineTopExtCoordinate (j : A.ι) {U : X.Opens}
    (t : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ U) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (x : Ext
      (ModuleCat.of Γ(space R N, V) Γ((Scheme.Modules.pushforward i).obj L, V))
      (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) c) :
    Γ(space R N, V) ⧸ RingHom.ker (i.app V).hom :=
  framedEquationExtCoordinate (atlasEquationFamilyOn A j hj)
    (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
    (atlasEquationFamilyOn_ideal A j hV hj)
    (sourceLineCoefficientFrame i L t V hV hL) (omegaCoefficientFrame R N V a ha) x

/-- Actual frame changes on the actual top Ext group produce exactly the
normal determinant, omega coefficient, and inverse line factors. -/
theorem atlasLineTopExtCoordinate_transition (j k : A.ι) {U₀ U₁ : X.Opens}
    (t₀ : L.restrict U₀.ι ≅ SheafOfModules.unit U₀.toScheme.ringCatSheaf)
    (t₁ : L.restrict U₁.ι ≅ SheafOfModules.unit U₁.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k)
    (h₀ : i ⁻¹ᵁ V ≤ U₀) (h₁ : i ⁻¹ᵁ V ≤ U₁)
    (a b : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (hb : V ≤ stdOpen R N b)
    (x : Ext
      (ModuleCat.of Γ(space R N, V) Γ((Scheme.Modules.pushforward i).obj L, V))
      (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) c) :
    atlasLineTopExtCoordinate i L A j t₀ hV hj h₀ a ha x =
      (Ideal.Quotient.mk (RingHom.ker (i.app V).hom)
          (atlasEquationMatrix A j k hV hj hk).det *
        Ideal.Quotient.mk (RingHom.ker (i.app V).hom)
          (omegaCoefficientTransition R N V a b ha hb) *
        ((sourceLineTransitionUnit i L t₀ t₁ V hV h₀ h₁)⁻¹).val) *
      atlasLineTopExtCoordinate i L A k t₁ hV hk h₁ b hb x := by
  have actualResult := framedEquationExtCoordinate_change
    (atlasEquationFamilyOn A k hk) (atlasEquationFamilyOn A j hj)
    (atlasEquationFamilyOn_regular A k hV hk) (atlasEquationFamilyOn_regular A j hV hj)
    (RingHom.ker (i.app V).hom)
    (atlasEquationFamilyOn_ideal A k hV hk) (atlasEquationFamilyOn_ideal A j hV hj)
    (atlasEquationMatrix A j k hV hj hk) (atlasEquationMatrix_spec A j k hV hj hk)
    (sourceLineCoefficientFrame i L t₁ V hV h₁)
    (sourceLineCoefficientFrame i L t₀ V hV h₀)
    (omegaCoefficientFrame R N V b hb) (omegaCoefficientFrame R N V a ha)
    (sourceLineTransitionUnit i L t₀ t₁ V hV h₀ h₁)
    (omegaCoefficientTransition R N V a b ha hb)
    (sourceLineCoefficientFrame_change i L t₀ t₁ V hV h₀ h₁)
    (omegaCoefficientFrame_change R N V a b ha hb) x
  exact actualResult

variable [IsNoetherianRing R] [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]

/-- The same coordinate is obtained from the prescribed extMk comparison of
the actual all-column S3B affine Hom row. -/
def s3bAtlasLineTopExtCoordinate (j : A.ι) {U : X.Opens}
    (t : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ U) (r : Fin (N + 1)) (hr : V ≤ stdOpen R N r)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (z : (s3bAffineHomRow R N ((Scheme.Modules.pushforward i).obj L) V).homology c) :
    Γ(space R N, V) ⧸ RingHom.ker (i.app V).hom :=
  atlasLineTopExtCoordinate i L A j t hV hj hL a ha
    (s3bAffineHomRowExtEquiv R N ((Scheme.Modules.pushforward i).obj L) V hV r hr c z)

/-- The actual S3B Hom-row classes have the three geometric frame factors;
no independently supplied scalar transition is assumed. -/
theorem s3bAtlasLineTopExtCoordinate_transition (j k : A.ι) {U₀ U₁ : X.Opens}
    (t₀ : L.restrict U₀.ι ≅ SheafOfModules.unit U₀.toScheme.ringCatSheaf)
    (t₁ : L.restrict U₁.ι ≅ SheafOfModules.unit U₁.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k)
    (h₀ : i ⁻¹ᵁ V ≤ U₀) (h₁ : i ⁻¹ᵁ V ≤ U₁)
    (r : Fin (N + 1)) (hr : V ≤ stdOpen R N r)
    (a b : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (hb : V ≤ stdOpen R N b)
    (z : (s3bAffineHomRow R N ((Scheme.Modules.pushforward i).obj L) V).homology c) :
    s3bAtlasLineTopExtCoordinate i L A j t₀ hV hj h₀ r hr a ha z =
      (Ideal.Quotient.mk (RingHom.ker (i.app V).hom)
          (atlasEquationMatrix A j k hV hj hk).det *
        Ideal.Quotient.mk (RingHom.ker (i.app V).hom)
          (omegaCoefficientTransition R N V a b ha hb) *
        ((sourceLineTransitionUnit i L t₀ t₁ V hV h₀ h₁)⁻¹).val) *
      s3bAtlasLineTopExtCoordinate i L A k t₁ hV hk h₁ r hr b hb z :=
  atlasLineTopExtCoordinate_transition i L A j k t₀ t₁ hV hj hk h₀ h₁ a b ha hb _

end ArithCoh.SerreLambda
