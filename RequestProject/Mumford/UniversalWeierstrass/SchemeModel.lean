import RequestProject.Mumford.UniversalWeierstrass.Shear
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The projective Weierstrass curve as a Mathlib `Scheme`

Status: see `docs/MUMFORD_UNIVERSAL_WEIERSTRASS_2026-10-26.md` and the committed receipt.

`curve W` is the pushout, in Mathlib's category of schemes, of the two open immersions
`Spec(O(D₊Y ∩ D₊Z)) → Spec(O(D₊Z))` and `Spec(O(D₊Y ∩ D₊Z)) → Spec(O(D₊Y))` induced by the
restriction maps `resZ`, `resY`. These are open immersions because each restriction map is a
localisation (`ovRing_isLocalization`, at `y`, and `ovRing_isLocalizationY`, at `z`). Mathlib
provides pushouts of open immersions and their gluing lemmas. This is the actual projective
Weierstrass cubic, glued from its standard affine charts; no `Proj` of a graded quotient is used
(Mathlib lacks a `GradedRing` instance on quotients).
-/

open CategoryTheory Limits AlgebraicGeometry

noncomputable section

set_option linter.unusedSectionVars false

universe u

namespace ArithCoh.UniversalWeierstrass

variable {k : Type u} [CommRing k] [Nontrivial k] (W : WeierstrassCurve k)

/-- `resY` exhibits the overlap ring as the localisation of the chart at infinity at `z`. -/
theorem ovRing_isLocalizationY :
    letI := (resY W).toRingHom.toAlgebra
    IsLocalization.Away (bz W) (OvRing W) := by
  letI := (resY W).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (resY W (bz W ^ n))
    rw [map_pow]; exact (resY_bz_unit W).pow n
  · intro v
    obtain ⟨n, b, hb⟩ := ov_surj_resY W v
    refine ⟨⟨b, ⟨bz W ^ n, n, rfl⟩⟩, ?_⟩
    change v * resY W (bz W ^ n) = resY W b
    rw [map_pow, hb]
  · intro a b h
    exact ⟨1, by rw [resY_injective W h]⟩

/-- The restriction maps as morphisms of commutative rings. -/
abbrev φZ : CommRingCat.of (ZRing W) ⟶ CommRingCat.of (OvRing W) :=
  CommRingCat.ofHom (resZ W).toRingHom
abbrev φY : CommRingCat.of (YRing W) ⟶ CommRingCat.of (OvRing W) :=
  CommRingCat.ofHom (resY W).toRingHom

instance isOpenImmersion_specZ : IsOpenImmersion (Spec.map (φZ W)) := by
  letI := (resZ W).toRingHom.toAlgebra
  haveI := ovRing_isLocalization W
  exact IsOpenImmersion.of_isLocalization (S := OvRing W) (AdjoinRoot.of (zPoly W) Polynomial.X)

instance isOpenImmersion_specY : IsOpenImmersion (Spec.map (φY W)) := by
  letI := (resY W).toRingHom.toAlgebra
  haveI := ovRing_isLocalizationY W
  exact IsOpenImmersion.of_isLocalization (S := OvRing W) (bz W)

set_option synthInstance.maxHeartbeats 400000 in
instance hasPushout_curve : HasPushout (Spec.map (φZ W)) (Spec.map (φY W)) := inferInstance

/-- **The projective Weierstrass curve** `E_W`, glued from its two standard affine charts. -/
abbrev curve : Scheme.{u} := pushout (Spec.map (φZ W)) (Spec.map (φY W))

/-- The affine chart `D₊(Z) ⊂ E_W`. -/
abbrev ιZ : Spec (CommRingCat.of (ZRing W)) ⟶ curve W := pushout.inl _ _
/-- The chart at infinity `D₊(Y) ⊂ E_W`. -/
abbrev ιY : Spec (CommRingCat.of (YRing W)) ⟶ curve W := pushout.inr _ _
/-- The overlap. -/
abbrev ιOv : Spec (CommRingCat.of (OvRing W)) ⟶ curve W := Spec.map (φZ W) ≫ ιZ W


instance isOpenImmersion_ιZ : IsOpenImmersion (ιZ W) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (Spec.map (φZ W)) (Spec.map (φY W))) _))

instance isOpenImmersion_ιY : IsOpenImmersion (ιY W) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span (Spec.map (φZ W)) (Spec.map (φY W))) _))

/-! ### The standard opens of the glued curve -/

/-- `D₊(Z) ⊂ E_W`. -/
abbrev UZ : (curve W).Opens := ιZ W ''ᵁ ⊤
/-- `D₊(Y) ⊂ E_W`. -/
abbrev UY : (curve W).Opens := ιY W ''ᵁ ⊤
/-- `D₊(Y) ∩ D₊(Z) ⊂ E_W`. -/
abbrev UO : (curve W).Opens := ιOv W ''ᵁ ⊤

lemma ιOv_eq : ιOv W = Spec.map (φY W) ≫ ιY W := pushout.condition

lemma mem_range_of_colimit (x : curve W) :
    x ∈ Set.range (ιZ W) ∨ x ∈ Set.range (ιY W) := by
  obtain ⟨i, xi, rfl⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective
    (span (Spec.map (φZ W)) (Spec.map (φY W))) x
  rcases i with _ | _ | _
  · left
    refine ⟨Spec.map (φZ W) xi, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun h => h xi)
      (colimit.w (span (Spec.map (φZ W)) (Spec.map (φY W))) (WidePushoutShape.Hom.init WalkingPair.left))
  · left; exact ⟨xi, rfl⟩
  · right; exact ⟨xi, rfl⟩

/-- The two charts cover `E_W`. -/
theorem UZ_sup_UY : UZ W ⊔ UY W = ⊤ := by
  refine top_le_iff.mp fun x _ => ?_
  rcases mem_range_of_colimit W x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact Or.inl ⟨a, trivial, rfl⟩
  · exact Or.inr ⟨b, trivial, rfl⟩

/-- Their intersection is the image of the overlap. -/
theorem UZ_inf_UY : UZ W ⊓ UY W = UO W := by
  apply le_antisymm
  · rintro x ⟨⟨a, -, rfl⟩, ⟨b, -, hb⟩⟩
    obtain ⟨j, fi, fj, x', h1, h2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
      (F := span (Spec.map (φZ W)) (Spec.map (φY W)))
      (i := WalkingSpan.left) (j := WalkingSpan.right)).mp hb.symm
    rcases j with _ | _ | _
    · refine ⟨x', trivial, ?_⟩
      rcases fi with _ | _
      exact (Scheme.Hom.comp_apply _ _ x').trans (congrArg _ h1)
    · rcases fj with _ | _
    · rcases fi with _ | _
  · rintro x ⟨c, -, rfl⟩
    refine ⟨⟨Spec.map (φZ W) c, trivial, ?_⟩, ⟨Spec.map (φY W) c, trivial, ?_⟩⟩
    · exact (Scheme.Hom.comp_apply _ _ c).symm
    · rw [ιOv_eq]; exact (Scheme.Hom.comp_apply _ _ c).symm

lemma UO_le_UZ : UO W ≤ UZ W := by rw [← UZ_inf_UY]; exact inf_le_left
lemma UO_le_UY : UO W ≤ UY W := by rw [← UZ_inf_UY]; exact inf_le_right

end ArithCoh.UniversalWeierstrass
