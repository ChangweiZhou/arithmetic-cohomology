module

public import RequestProject.PNSerreDuality.S3BDualCycles
public import RequestProject.SerreLambda.S3BFramedExtRestriction
public import RequestProject.SerreLambda.S3BLocalExtConcentration

/-! The original signed local Ext coordinate is a linear coordinate on actual
cycle-sheaf sections. Its restriction and frame changes come from the original
section/Ext maps and retain every actual coefficient factor. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

section Cycles
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The kernel inclusion commutes with literal section restriction. -/
theorem s3bDualCycleSection_res {U V : (space R N).Opens} (h : V ≤ U) (q : ℕ)
    (z : Γ(s3bDualCycleSheaf R N F q, U)) :
    s3bDualCycleSection R N F V q
        ((s3bDualCycleSheaf R N F q).presheaf.map (homOfLE h).op z) =
      (s3bAffineDualTerm R N F q).presheaf.map (homOfLE h).op
        (s3bDualCycleSection R N F U q z) :=
  modules_app_res (kernel.ι (s3bDualSheafDifferential R N F q)) h z

/-- The original pairing and original resolution do not change with the
chart used to certify their finite-free coordinates. -/
theorem s3bDualCycleExtMap_chart_independent (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a b : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (hb : V ≤ stdOpen R N b) (q : ℕ) :
    s3bDualCycleExtMap R N F V hV a ha q = s3bDualCycleExtMap R N F V hV b hb q := rfl

end Cycles

/-- Equality of the original closed representative gives equality of its actual Ext class. -/
theorem actualExtMk_eq_of_eq {B : Type} [CommRing B] {M W : ModuleCat B}
    (P : ProjectiveResolution M) {q : ℕ} (f g : P.complex.X q ⟶ W)
    (hf : P.complex.d (q + 1) q ≫ f = 0) (hg : P.complex.d (q + 1) q ≫ g = 0)
    (hfg : f = g) : P.extMk f (q + 1) rfl hf = P.extMk g (q + 1) rfl hg := by
  subst g
  rfl

variable {R : Type} [CommRing R] {N : ℕ} [IsNoetherianRing R] {X : Scheme.{0}}
    (i : X ⟶ space R N) [IsClosedImmersion i] (L : X.Modules)
    [((Scheme.Modules.pushforward i).obj L).IsFinitePresentation]
    {c : ℕ} (A : RegularImmersionAtlas i c)

/-- The prescribed signed coordinate of an actual cycle section, bundled linearly. -/
def s3bDualCycleQuotientCoordinate (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ T) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) :
    Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V)
      →ₗ[Γ(space R N, V)] (Γ(space R N, V) ⧸ RingHom.ker (i.app V).hom) :=
  (equationExtSignedBaseEquiv (atlasEquationFamilyOn A j hj)
    (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
    (atlasEquationFamilyOn_ideal A j hV hj)).toLinearMap.comp
      ((framedExtEquiv (RingHom.ker (i.app V).hom)
        (sourceLineCoefficientFrame i L t V hV hL) (omegaCoefficientFrame R N V a ha) c).toLinearMap.comp
        (s3bDualCycleExtMap R N ((Scheme.Modules.pushforward i).obj L) V hV a ha c))

theorem s3bDualCycleQuotientCoordinate_apply (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j)
    (hL : i ⁻¹ᵁ V ≤ T) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V)) :
    s3bDualCycleQuotientCoordinate i L A j t hV hj hL a ha z =
      atlasLineTopExtCoordinate i L A j t hV hj hL a ha
        (s3bDualCycleExtMap R N ((Scheme.Modules.pushforward i).obj L) V hV a ha c z) := rfl

/-- The actual class of the restricted cycle section is actual Ext base change. -/
theorem s3bDualCycleExtMap_restriction (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {U V : (space R N).Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hj : U ≤ A.U j) (hL : i ⁻¹ᵁ U ≤ T) (h : V ≤ U)
    (a : Fin (N + 1)) (ha : U ≤ stdOpen R N a) (q : ℕ)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) q, U)) :
    s3bDualCycleExtMap R N ((Scheme.Modules.pushforward i).obj L) V hV a (h.trans ha) q
        ((s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) q).presheaf.map
          (homOfLE h).op z) =
      atlasLineExtRestriction i L A j t hU hV hj hL h a ha q
        (s3bDualCycleExtMap R N ((Scheme.Modules.pushforward i).obj L) U hU a ha q z) := by
  let F := (Scheme.Modules.pushforward i).obj L
  let y := s3bDualCycleSection R N F U q z
  have hy := s3bDualCycleHom_closed R N F U a ha q z
  have hr := congrArg (s3bAffineHomRowTermEquiv R N F V a (h.trans ha) q)
    (s3bDualCycleSection_res R N F h q z)
  have he := actualExtMk_eq_of_eq
    (s3bAffineSectionResolution R N F V hV a (h.trans ha)) _ _
    (s3bDualCycleHom_closed R N F V a (h.trans ha) q _)
    (s3bAffineHomRowTermEquiv_res_closed R N F h a ha q y hy) hr
  exact he.trans (s3bAffineHomRowExtClass_restriction i L A j t hU hV hj hL h a ha q y hy)

/-- The signed actual cycle coordinate commutes with the actual quotient restriction. -/
theorem s3bDualCycleQuotientCoordinate_restriction (j : A.ι) {T : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    {U V : (space R N).Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hj : U ≤ A.U j) (hL : i ⁻¹ᵁ U ≤ T) (h : V ≤ U)
    (a : Fin (N + 1)) (ha : U ≤ stdOpen R N a)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, U)) :
    s3bDualCycleQuotientCoordinate i L A j t hV (h.trans hj)
        ((i.preimage_mono h).trans hL) a (h.trans ha)
        ((s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c).presheaf.map
          (homOfLE h).op z) =
      immersionQuotientRestriction i h
        (s3bDualCycleQuotientCoordinate i L A j t hU hj hL a ha z) := by
  rw [s3bDualCycleQuotientCoordinate_apply, s3bDualCycleQuotientCoordinate_apply,
    s3bDualCycleExtMap_restriction i L A j t hU hV hj hL h a ha]
  exact atlasLineTopExtCoordinate_restriction i L A j t hU hV hj hL h a ha _

/-- The original equation/source/omega frame-change law holds on actual cycle sections. -/
theorem s3bDualCycleQuotientCoordinate_transition (j k : A.ι) {T T' : X.Opens}
    (t : L.restrict T.ι ≅ SheafOfModules.unit T.toScheme.ringCatSheaf)
    (t' : L.restrict T'.ι ≅ SheafOfModules.unit T'.toScheme.ringCatSheaf)
    {V : (space R N).Opens} (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k)
    (hL : i ⁻¹ᵁ V ≤ T) (hL' : i ⁻¹ᵁ V ≤ T')
    (a b : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (hb : V ≤ stdOpen R N b)
    (z : Γ(s3bDualCycleSheaf R N ((Scheme.Modules.pushforward i).obj L) c, V)) :
    s3bDualCycleQuotientCoordinate i L A j t hV hj hL a ha z =
      (Ideal.Quotient.mk (RingHom.ker (i.app V).hom)
          (atlasEquationMatrix A j k hV hj hk).det *
        Ideal.Quotient.mk (RingHom.ker (i.app V).hom)
          (omegaCoefficientTransition R N V a b ha hb) *
        ((sourceLineTransitionUnit i L t t' V hV hL hL')⁻¹).val) *
      s3bDualCycleQuotientCoordinate i L A k t' hV hk hL' b hb z := by
  rw [s3bDualCycleQuotientCoordinate_apply, s3bDualCycleQuotientCoordinate_apply,
    s3bDualCycleExtMap_chart_independent R N ((Scheme.Modules.pushforward i).obj L) V hV a b ha hb]
  exact atlasLineTopExtCoordinate_transition i L A j k t t' hV hj hk hL hL' a b ha hb _

end ArithCoh.SerreLambda
