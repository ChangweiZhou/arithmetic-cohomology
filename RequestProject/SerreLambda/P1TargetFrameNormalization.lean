module

public import RequestProject.SerreLambda.P1SerreAugmentationCycle
public import RequestProject.SerreLambda.ArithmeticSerreTargetCoordinates
public import RequestProject.SerreLambda.LineInverseCoherence
public import RequestProject.SerreLambda.SerreTargetFramesOmega

/-! The original three P¹ target factors retain their prescribed frame
normalizations under the independently constructed complementary-twist
isomorphism. These are identities of actual section maps, before Ext or
trace is used. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Projective ArithCoh.Geom
open scoped TensorProduct

namespace ArithCoh.SerreLambda

attribute [local irreducible] lineCoordinatesOfRestrictionIso

/-- The canonical identity-pullback comparison cancels the original
pullback adjunction unit, without choosing a scalar on sections. -/
theorem p1PullbackId_section {X : Scheme.{0}} (F : X.Modules) (W : X.Opens)
    (s : Γ(F, W)) :
    ((Scheme.Modules.pullbackId X).app F).hom.app W
      (serrePullbackSection (𝟙 X) F W s) = s := by
  have h := unit_conjugateEquiv (Adjunction.id (C := X.Modules))
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
    (Scheme.Modules.pullbackId X).hom F
  rw [Scheme.Modules.conjugateEquiv_pullbackId_hom] at h
  exact (congrArg (fun f => f.app W s) h).symm

/-- The existing tensor-unit isomorphism evaluates the original section
insertion by scalar multiplication. -/
theorem p1TensorLeftUnit_section {X : Scheme.{0}} (F : X.Modules) (W : X.Opens)
    (r : Γ(X, W)) (s : Γ(F, W)) :
    (sheafTensorLeftUnitIso F).hom.app W
      (sheafTensorSection (SheafOfModules.unit X.ringCatSheaf) F W
        (r ⊗ₜ[Γ(X, W)] s)) = r • s := by
  letI : CategoryTheory.MonoidalCategory (PresheafOfModules.{0} X.ringCatSheaf.val) :=
    PresheafOfModules.monoidalCategory (R := X.presheaf)
  rw [sheafTensorSection_post]
  have h : sheafTensorHomEquiv (SheafOfModules.unit X.ringCatSheaf) F F
      (sheafTensorLeftUnitIso F).hom =
      (CategoryTheory.MonoidalCategory.leftUnitor F.val).hom := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)
    change adj.homEquiv _ _
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map _ ≫
        adj.counit.app F) = _
    exact (adj.homEquiv _ F).apply_symm_apply
      (CategoryTheory.MonoidalCategory.leftUnitor F.val).hom
  rw [h]
  rfl

section TwistInverse
variable (R : Type) [CommRing R] (n : ℤ)
  (hL : LocallyRankOne (PNTwist R 1 n))

/-- The checked inverse-twist comparison preserves the actual original
inverse-line evaluation, including its exact unit normalization. -/
theorem p1TwistInverseIso_evaluation (W : (space R 1).Opens)
    (s : Γ(PNTwist R 1 n, W)) (q : Γ(lineInverse (PNTwist R 1 n) hL, W)) :
    (p1TwistSectionPairing R n).app W s ((p1TwistInverseIso R n hL).inv.app W q) =
      (lineInverseSectionPairing (PNTwist R 1 n) hL).app W s q := by
  have h := pairingToInverseHom_evaluation (p1TwistSectionPairing R n)
    (lineInverseCover (PNTwist R 1 n) hL)
    (lineInverseOriginalCoordinates (PNTwist R 1 n) hL)
    (lineInverseCover_covers (PNTwist R 1 n) hL) W s
    ((p1TwistInverseIso R n hL).inv.app W q)
  change (lineInverseSectionPairing (PNTwist R 1 n) hL).app W s
    ((p1TwistInverseIso R n hL).hom.app W
      ((p1TwistInverseIso R n hL).inv.app W q)) = _ at h
  have he := congrArg
    (fun f : lineInverse (PNTwist R 1 n) hL ⟶ lineInverse (PNTwist R 1 n) hL =>
      f.app W q) (p1TwistInverseIso R n hL).inv_hom_id
  change (p1TwistInverseIso R n hL).hom.app W
    ((p1TwistInverseIso R n hL).inv.app W q) = q at he
  rw [he] at h
  exact h.symm

end TwistInverse

section Arithmetic
variable (K : Type) [Field K] [NumberField K]

/-- The empty normal determinant comparison reads the literal original
normal chart coordinate. -/
theorem p1NormalDeterminant_coordinates
    (j : (p1SerreLCICurve K).regularImmersion.ι)
    (W : (p1SerreLCICurve K).X.Opens) (hW : W ≤ conormalCover (p1SerreLCICurve K) j)
    (x : Γ(arithmeticNormalDeterminant (p1SerreLCICurve K), W)) :
    (p1SerreNormalDeterminantIso K).hom.app W x =
      chartSections (normalDeterminantCocycle (conormalCover (p1SerreLCICurve K))
        (conormalCoordinates (p1SerreLCICurve K))) j hW x := by
  have hinv (r : Γ((p1SerreLCICurve K).X, W)) :
      chartSections (normalDeterminantCocycle (conormalCover (p1SerreLCICurve K))
        (conormalCoordinates (p1SerreLCICurve K))) j hW
        ((p1SerreNormalDeterminantIso K).inv.app W r) = r := by
    change resO (le_inf le_rfl hW) (resO inf_le_left r) = r
    rw [resO_resO, resO_refl]
  have h : (p1SerreNormalDeterminantIso K).inv.app W
      ((p1SerreNormalDeterminantIso K).hom.app W x) = x := by
    exact congrArg (fun f : arithmeticNormalDeterminant (p1SerreLCICurve K) ⟶
      arithmeticNormalDeterminant (p1SerreLCICurve K) => f.app W x)
      (p1SerreNormalDeterminantIso K).hom_inv_id
  have hc := congrArg
    (chartSections (normalDeterminantCocycle (conormalCover (p1SerreLCICurve K))
      (conormalCoordinates (p1SerreLCICurve K))) j hW) h
  rw [hinv] at hc
  exact hc

/-- The original normal comparison with its scalar carrier made explicit. -/
abbrev p1NormalDeterminantScalar (W : (space (𝓞 K) 1).Opens)
    (x : Γ(arithmeticNormalDeterminant (p1SerreLCICurve K), W)) : Γ(space (𝓞 K) 1, W) :=
  (p1SerreNormalDeterminantIso K).hom.app W x

/-- Identity-pullback readback with its original omega section carrier explicit. -/
abbrev p1AmbientCanonicalSection (W : (space (𝓞 K) 1).Opens)
    (y : Γ(arithmeticAmbientCanonical (p1SerreLCICurve K), W)) : Γ(omegaPN (𝓞 K) 1, W) :=
  ((Scheme.Modules.pullbackId (space (𝓞 K) 1)).app (omegaPN (𝓞 K) 1)).hom.app W y

set_option maxHeartbeats 800000 in
/-- An original ambient-frame generator maps under identity pullback to
the original standard omega generator. -/
theorem p1AmbientCanonical_generator (a : Fin 2) (W : (space (𝓞 K) 1).Opens)
    (hW : W ≤ stdOpen (𝓞 K) 1 a) :
    ((Scheme.Modules.pullbackId (space (𝓞 K) 1)).app (omegaPN (𝓞 K) 1)).hom.app W
      (((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame (p1SerreLCICurve K) a)).e
        W hW).symm 1) = (twistChartSections (𝓞 K) 1 (-2) a hW).symm 1 := by
  have hgen : (lineCoordinatesOfRestrictionIso
      (serreTargetAmbientFrame (p1SerreLCICurve K) a)).e W hW
      (serrePullbackSection (𝟙 (space (𝓞 K) 1)) (omegaPN (𝓞 K) 1) W
        ((twistChartSections (𝓞 K) 1 (-2) a hW).symm 1)) = 1 := by
    exact serrePullbackChartCoordinates_generator
      (X := space (𝓞 K) 1) (Y := space (𝓞 K) 1)
      (𝟙 (space (𝓞 K) 1)) (coordinatePowerCocycle (𝓞 K) 1 (-2)) a hW
  have he : ((lineCoordinatesOfRestrictionIso
      (serreTargetAmbientFrame (p1SerreLCICurve K) a)).e W hW).symm 1 =
      serrePullbackSection (𝟙 (space (𝓞 K) 1)) (omegaPN (𝓞 K) 1) W
        ((twistChartSections (𝓞 K) 1 (-2) a hW).symm 1) := by
    apply ((lineCoordinatesOfRestrictionIso
      (serreTargetAmbientFrame (p1SerreLCICurve K) a)).e W hW).injective
    rw [LinearEquiv.apply_symm_apply]
    exact hgen.symm
  rw [he, p1PullbackId_section]

/-- The checked adjunction-twist comparison has the product of its actual
normal scalar and the original identity-pullback omega section. -/
theorem p1OmegaAdj_section (W : (space (𝓞 K) 1).Opens)
    (x : Γ(arithmeticNormalDeterminant (p1SerreLCICurve K), W))
    (y : Γ(arithmeticAmbientCanonical (p1SerreLCICurve K), W)) :
    (PNTwist_p1_iso (𝓞 K) (-2)).inv.app W
      ((p1SerreOmegaAdjIso K).hom.app W
        (sheafTensorSection (arithmeticNormalDeterminant (p1SerreLCICurve K))
          (arithmeticAmbientCanonical (p1SerreLCICurve K)) W (x ⊗ₜ[Γ(space (𝓞 K) 1, W)] y))) =
      p1NormalDeterminantScalar K W x • p1AmbientCanonicalSection K W y := by
  have hmap := sheafTensorSection_map (p1SerreNormalDeterminantIso K).hom
    (p1SerreAmbientCanonicalIso K).hom W x y
  refine (congrArg (fun z => (PNTwist_p1_iso (𝓞 K) (-2)).inv.app W
    ((sheafTensorLeftUnitIso (ArithCoh.P1Geom.P1Twist (𝓞 K) (-2))).hom.app W z)) hmap).trans ?_
  have hunit := p1TensorLeftUnit_section (ArithCoh.P1Geom.P1Twist (𝓞 K) (-2)) W
    (p1NormalDeterminantScalar K W x) ((p1SerreAmbientCanonicalIso K).hom.app W y)
  refine (congrArg ((PNTwist_p1_iso (𝓞 K) (-2)).inv.app W) hunit).trans ?_
  rw [Scheme.Modules.Hom.app_smul]
  congr 1
  exact congrArg (fun f : omegaPN (𝓞 K) 1 ⟶ omegaPN (𝓞 K) 1 => f.app W
    (p1AmbientCanonicalSection K W y)) (PNTwist_p1_iso (𝓞 K) (-2)).hom_inv_id

attribute [local irreducible] p1SerreOmegaAdjIso p1TwistInverseIso p1SerreNormalDeterminantIso

/-- Evaluate the fixed projective tensor isomorphism without unfolding its
sheafification or descent construction. -/
theorem p1ProjectiveTwistTensorIso_section (R : Type) [CommRing R]
    (a b c : ℤ) (hc : a + b = c) (W : (space R 1).Opens)
    (x : Γ(PNTwist R 1 a, W)) (y : Γ(PNTwist R 1 b, W)) :
    (p1ProjectiveTwistTensorIso R a b c hc).hom.app W
      (sheafTensorSection (PNTwist R 1 a) (PNTwist R 1 b) W (x ⊗ₜ[Γ(space R 1, W)] y)) =
      PNTwist_mul R 1 hc W x y :=
  chartTensorIso_section (coordinatePowerCocycle_add_eq R 1 hc) (standardOpen_covers R 1) W x y

variable (n : ℤ) (hL : LocallyRankOne (PNTwist (𝓞 K) 1 n))

/-- Read back only the outer assembly of the independently defined target
comparison. The inner isomorphisms remain named constants. -/
theorem p1SerreTargetTwistIso_hom :
    (p1SerreTargetTwistIso K n hL).hom =
      sheafTensorMap
        ((p1SerreOmegaAdjIso K).hom ≫ (PNTwist_p1_iso (𝓞 K) (-2)).inv)
        (p1TwistInverseIso (𝓞 K) n hL).inv ≫
      (p1ProjectiveTwistTensorIso (𝓞 K) (-2) (-n) (-n - 2) (by omega)).hom := rfl

attribute [local irreducible] p1SerreTargetTwistIso p1ProjectiveTwistTensorIso

/-- The target comparison on one outer tensor, before expanding the
adjunction section into its normal and ambient factors. -/
theorem p1SerreTargetTwistIso_outerSection (W : (space (𝓞 K) 1).Opens)
    (w : Γ(omegaAdj (p1SerreLCICurve K), W))
    (z : Γ(lineInverse (PNTwist (𝓞 K) 1 n) hL, W)) :
    (p1SerreTargetTwistIso K n hL).hom.app W
      (sheafTensorSection (omegaAdj (p1SerreLCICurve K))
        (lineInverse (PNTwist (𝓞 K) 1 n) hL) W (w ⊗ₜ[Γ(space (𝓞 K) 1, W)] z)) =
      PNTwist_mul (𝓞 K) 1 (show (-2 : ℤ) + -n = -n - 2 by omega) W
        ((PNTwist_p1_iso (𝓞 K) (-2)).inv.app W ((p1SerreOmegaAdjIso K).hom.app W w))
        ((p1TwistInverseIso (𝓞 K) n hL).inv.app W z) := by
  simp only [p1SerreTargetTwistIso_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  have hm := sheafTensorSection_map (X := space (𝓞 K) 1)
    ((p1SerreOmegaAdjIso K).hom ≫ (PNTwist_p1_iso (𝓞 K) (-2)).inv)
    (p1TwistInverseIso (𝓞 K) n hL).inv W w z
  refine (congrArg
    (fun u : Γ(sheafTensor (PNTwist (𝓞 K) 1 (-2)) (PNTwist (𝓞 K) 1 (-n)), W) =>
      (p1ProjectiveTwistTensorIso (𝓞 K) (-2) (-n) (-n - 2) (by omega)).hom.app W u)
    hm).trans ?_
  exact p1ProjectiveTwistTensorIso_section (𝓞 K) (-2) (-n) (-n - 2)
    (by omega) W
    ((PNTwist_p1_iso (𝓞 K) (-2)).inv.app W ((p1SerreOmegaAdjIso K).hom.app W w))
    ((p1TwistInverseIso (𝓞 K) n hL).inv.app W z)

set_option maxHeartbeats 800000 in
/-- The actual target comparison on the original triple tensor is precisely
multiplication of the normalized omega and inverse-twist sections. -/
theorem p1TargetTwistIso_tripleSection (W : (space (𝓞 K) 1).Opens)
    (x : Γ(arithmeticNormalDeterminant (p1SerreLCICurve K), W))
    (y : Γ(arithmeticAmbientCanonical (p1SerreLCICurve K), W))
    (z : Γ(lineInverse (PNTwist (𝓞 K) 1 n) hL, W)) :
    (p1SerreTargetTwistIso K n hL).hom.app W
      (serreTargetTripleSection (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL W x y z) =
      PNTwist_mul (𝓞 K) 1 (show (-2 : ℤ) + -n = -n - 2 by omega) W
        (p1NormalDeterminantScalar K W x • p1AmbientCanonicalSection K W y)
        ((p1TwistInverseIso (𝓞 K) n hL).inv.app W z) := by
  refine (p1SerreTargetTwistIso_outerSection K n hL W
    (sheafTensorSection (arithmeticNormalDeterminant (p1SerreLCICurve K))
      (arithmeticAmbientCanonical (p1SerreLCICurve K)) W
      (x ⊗ₜ[Γ(space (𝓞 K) 1, W)] y)) z).trans ?_
  exact congrArg (fun u : Γ(PNTwist (𝓞 K) 1 (-2), W) => PNTwist_mul (𝓞 K) 1
    (show (-2 : ℤ) + -n = -n - 2 by omega) W u
      ((p1TwistInverseIso (𝓞 K) n hL).inv.app W z))
    (p1OmegaAdj_section K W x y)

/-- Geometric multiplication evaluated on the original positive-line
frame generator reads exactly the original Serre-target coordinate. This
is the scalar normalization needed by the empty-equation Ext comparison. -/
theorem p1GeometricEvaluationHom_coordinate
    (t : serreTargetIndex (p1SerreLCICurve K)) (W : (space (𝓞 K) 1).Opens)
    (hW : W ≤ serreTargetCover (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL t)
    (y : Γ(arithmeticSerreTarget (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL, W)) :
    twistChartSections (𝓞 K) 1 (-2) t.2.1
      (hW.trans (serreTargetCover_le_omega (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL t))
      (p1GeometricEvaluationHom K n hL W y
        (((lineInverseOriginalCoordinates (PNTwist (𝓞 K) 1 n) hL t.2.2).e W
          (hW.trans (serreTargetCover_le_inverse (p1SerreLCICurve K)
            (PNTwist (𝓞 K) 1 n) hL t))).symm 1)) =
      (serreTargetCoordinates (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL t).e W hW y := by
  let hω : W ≤ stdOpen (𝓞 K) 1 t.2.1 := hW.trans (serreTargetCover_le_omega (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL t)
  let hi := hW.trans (serreTargetCover_le_inverse (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL t)
  let r : Γ(space (𝓞 K) 1, W) := (serreTargetCoordinates (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL t).e W hW y
  let xN := ((serreTargetNormalCoordinates (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL t).e W hW).symm 1
  let xω := ((serreTargetAmbientCoordinates (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL t).e W hW).symm 1
  let q := ((serreTargetInverseCoordinates (p1SerreLCICurve K)
    (PNTwist (𝓞 K) 1 n) hL t).e W hW).symm r
  let s := ((lineInverseOriginalCoordinates (PNTwist (𝓞 K) 1 n) hL t.2.2).e W hi).symm 1
  have hN : p1NormalDeterminantScalar K W xN = (1 : Γ(space (𝓞 K) 1, W)) := by
    rw [p1NormalDeterminantScalar, p1NormalDeterminant_coordinates K t.1 W
      (hW.trans (serreTargetCover_le_normal (p1SerreLCICurve K)
        (PNTwist (𝓞 K) 1 n) hL t))]
    exact LinearEquiv.apply_symm_apply _ _
  have hΩ : twistChartSections (𝓞 K) 1 (-2) t.2.1 hω
      (p1AmbientCanonicalSection K W xω) = 1 := by
    change twistChartSections (𝓞 K) 1 (-2) t.2.1 hω
      (p1AmbientCanonicalSection K W
        (((lineCoordinatesOfRestrictionIso (serreTargetAmbientFrame (p1SerreLCICurve K) t.2.1)).e
          W hω).symm 1)) = 1
    exact (congrArg (twistChartSections (𝓞 K) 1 (-2) t.2.1 hω)
      (p1AmbientCanonical_generator K t.2.1 W hω)).trans
        (LinearEquiv.apply_symm_apply _ _)
  have hpair : twistChartSections (𝓞 K) 1 n t.2.1 hω s *
      twistChartSections (𝓞 K) 1 (-n) t.2.1 hω
        ((p1TwistInverseIso (𝓞 K) n hL).inv.app W q) = r := by
    rw [← p1TwistSectionPairing_coordinates, p1TwistInverseIso_evaluation,
      lineInverseSectionPairing_coordinates (PNTwist (𝓞 K) 1 n) hL t.2.2 W hi]
    have hs : (lineInverseOriginalCoordinates (PNTwist (𝓞 K) 1 n) hL t.2.2).e W hi s = 1 :=
      LinearEquiv.apply_symm_apply _ _
    have hq : chartSections (inverseLineFrameCocycle
        (lineInverseCover (PNTwist (𝓞 K) 1 n) hL)
        (lineInverseOriginalCoordinates (PNTwist (𝓞 K) 1 n) hL)) t.2.2 hi q = r :=
      LinearEquiv.apply_symm_apply
        ((serreTargetInverseCoordinates (p1SerreLCICurve K)
          (PNTwist (𝓞 K) 1 n) hL t).e W hW) r
    rw [hs, hq, one_mul]
  have hy : serreTargetTripleSection (p1SerreLCICurve K) (PNTwist (𝓞 K) 1 n) hL W
      xN xω q = y := serreTargetTripleSection_generators _ _ _ t W hW y
  change twistChartSections (𝓞 K) 1 (-2) t.2.1 hω
    (p1GeometricEvaluationHom K n hL W y s) = r
  rw [← hy, p1GeometricEvaluationHom_apply, p1TargetTwistIso_tripleSection]
  refine (twistChartSections_mul (𝓞 K) 1
    (show (-n - 2) + n = -2 by omega) t.2.1 hω
    (PNTwist_mul (𝓞 K) 1 (show (-2 : ℤ) + -n = -n - 2 by omega) W
      (p1NormalDeterminantScalar K W xN • p1AmbientCanonicalSection K W xω)
      ((p1TwistInverseIso (𝓞 K) n hL).inv.app W q)) s).trans ?_
  have hm := twistChartSections_mul (𝓞 K) 1
    (show (-2 : ℤ) + -n = -n - 2 by omega) t.2.1 hω
    (p1NormalDeterminantScalar K W xN • p1AmbientCanonicalSection K W xω)
    ((p1TwistInverseIso (𝓞 K) n hL).inv.app W q)
  refine (congrArg (fun u => u * twistChartSections (𝓞 K) 1 n t.2.1 hω s) hm).trans ?_
  rw [hN, one_smul, hΩ, one_mul]
  exact (mul_comm _ _).trans hpair

end Arithmetic

end ArithCoh.SerreLambda
