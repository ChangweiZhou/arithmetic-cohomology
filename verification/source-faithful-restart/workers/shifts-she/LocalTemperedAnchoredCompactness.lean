import LocalTemperedLevelNonempty
import LocalTemperedAnchorInvariance
import LocalTemperedEndpointCompactness
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Final.Type

/-!
Concrete corrected balls on the ORIGINAL source-pointed W-category over one source anchor.
The finite bound and nonemptiness come from actual model geometry. Representative
invariance gives refinement stability. Compactness is applied on Over p0; the existing
initial forgetful functor then supplies a family on the entire original pointed category.
No target anchor point, endpoint family, or tempered path is assumed.
Draft pending the serialized compiler check.
-/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold Set TopologicalSpace
open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj
open TemperedFundamentalGroups.GaloisObject TemperedFundamentalGroups.GaloisLimit
open scoped ENNReal

namespace Iut.SourceFaithful.LocalTemperedAnchoredCompactness
open LocalTemperedLevelRigidity LocalTemperedLevelLength

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R] [Subsingleton A]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)
  {x : R}

local notation "Φ₀" => tempFibre O R A V₀ hV₀
local notation "Φ₁" => tempFibre O R A V₁ hV₁
local notation "W₀" => galClassW O R A Ω₀ (Level.IsW x)
local notation "F" => endpointFunctor V₀ hV₀ V₁ hV₁ (x := x)

section Presentation

/-- Preserve the original finite-level Galois property TOGETHER with the presentation
chosen from galClassW. Pres alone deliberately does not store this property. -/
theorem exists_galois_presentation {X : TempObj O R A} (hX : W₀ X) :
    ∃ P : Pres x X, ∀ t t' : P.Lv.L.B →ₐ[R] Ω₀,
      ∃! σ : P.Lv.L.B ≃ₐ[R] P.Lv.L.B,
        t.comp (σ : P.Lv.L.B →ₐ[R] P.Lv.L.B) = t' := by
  obtain ⟨Lv, _, _, _, _, _, hdim, z₀, hP, _, hgal, hidem, hact, hss, hdom, ⟨iso⟩⟩ := hX
  obtain ⟨D⟩ := WData.nonempty_of_isW hP
  exact ⟨⟨Lv, hdim, z₀, D, iso, hidem, hact, hss⟩, hgal⟩

def presentation (p : PtGal Φ₀ W₀) : Pres x p.G :=
  (exists_galois_presentation (Ω₀ := Ω₀) p.mem).choose

theorem presentation_galois (p : PtGal Φ₀ W₀) :
    ∀ t t' : (presentation V₀ hV₀ p).Lv.L.B →ₐ[R] Ω₀,
      ∃! σ : (presentation V₀ hV₀ p).Lv.L.B ≃ₐ[R] (presentation V₀ hV₀ p).Lv.L.B,
        t.comp (σ : (presentation V₀ hV₀ p).Lv.L.B →ₐ[R]
          (presentation V₀ hV₀ p).Lv.L.B) = t' :=
  (exists_galois_presentation (Ω₀ := Ω₀) p.mem).choose_spec

/-- A target isomorphism changes no retained component. This uses the actual induced
homeomorphism on special fibres, preserving the original model map. -/
theorem retained_post_iso {X Y Z : TempObj O R A} (P : Pres x X)
    (a : X ⟶ Y) (e : Y ≅ Z) : P.tateNuG (a ≫ e.hom) = P.tateNuG a := by
  let ei : Y.Lv.c.scheme ≅ Z.Lv.c.scheme :=
    { hom := e.hom.ψ
      inv := e.inv.ψ
      hom_inv_id := congrArg TempObj.Hom.ψ e.hom_inv_id
      inv_hom_id := congrArg TempObj.Hom.ψ e.inv_hom_id }
  let eh := specialFibreHomeomorph ei e.hom.ψ_toSpec
  have hmap : P.tateMapG (a ≫ e.hom) = eh ∘ P.tateMapG a := by
    funext z
    apply Subtype.ext
    change (P.iso.inv ≫ a ≫ e.hom).ψ z.1 = e.hom.ψ ((P.iso.inv ≫ a).ψ z.1)
    rw [← Category.assoc, comp_ψ, Scheme.Hom.comp_apply]
  funext i
  apply propext
  change ¬ CurveConfig.Contr (K := curveConfig P.Lv.Z P.hdim)
      (P.tateMapG (a ≫ e.hom)) i ↔
    ¬ CurveConfig.Contr (K := curveConfig P.Lv.Z P.hdim) (P.tateMapG a) i
  rw [hmap, LocalTemperedAnchorInvariance.contr_homeomorph_postcomp]

end Presentation

section CorrectedBalls
variable [CharZero K] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [IsReduced R]

/-- The ball is a subset of the ORIGINAL target fibre of the ORIGINAL source-pointed
object. Its anchor arrow is an actual representative of the original pointed quotient. -/
def anchoredBall (p₀ : PtGal Φ₀ W₀) (ϖ : O) (B : ℝ≥0∞) (p : Over p₀) :
    Set ((Φ₁).obj p.left.G) :=
  {γ | crossHCW V₀ hV₀ V₁ hV₁ (presentation V₀ hV₀ p.left)
    (actualArrow V₀ hV₀ p.hom) ϖ p.left.g γ B}

/-- Actual pointed-arrow refinement preserves the SAME corrected ball; the Over triangle
is used only in the original source-pointed category, never strengthened to arrow equality. -/
theorem anchoredBall_map (p₀ : PtGal Φ₀ W₀) (ϖ : O) (hϖ : Irreducible ϖ)
    (B : ℝ≥0∞) {p q : Over p₀} (f : p ⟶ q) :
    (F).map f.left '' anchoredBall V₀ hV₀ V₁ hV₁ p₀ ϖ B p ⊆
      anchoredBall V₀ hV₀ V₁ hV₁ p₀ ϖ B q := by
  rintro _ ⟨γ, hγ, rfl⟩
  let P := presentation V₀ hV₀ p.left
  let Q := presentation V₀ hV₀ q.left
  let a := actualArrow V₀ hV₀ f.left
  let b := actualArrow V₀ hV₀ q.hom
  let c := actualArrow V₀ hV₀ p.hom
  have ha : (Φ₀).map a p.left.g = q.left.g := by
    rw [actualArrow_source]
    exact f.left.2.2
  have hsame : (Φ₀).map c p.left.g = (Φ₀).map (a ≫ b) p.left.g := by
    rw [Functor.map_comp_apply, ha, actualArrow_source, actualArrow_source]
    exact p.hom.2.2.trans q.hom.2.2.symm
  have hγ' : crossHCW V₀ hV₀ V₁ hV₁ P (a ≫ b) ϖ p.left.g γ B :=
    (LocalTemperedAnchorInvariance.crossHCW_iff_of_source_eq
      V₀ hV₀ V₁ hV₁ P c (a ≫ b) p.left.g hsame ϖ p.left.g γ B).1 hγ
  have h := crossHCW_map V₀ hV₀ V₁ hV₁ ϖ hϖ P Q a b p.left.g γ B hγ'
  rw [ha] at h
  exact h

/-- Finiteness follows from the original retained-component construction, with the
anchor presentation's isomorphism removed by an actual special-fibre homeomorphism. -/
theorem anchoredBall_finite (p₀ : PtGal Φ₀ W₀) (ϖ : O) (hϖ : Irreducible ϖ)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) (p : Over p₀) :
    (anchoredBall V₀ hV₀ V₁ hV₁ p₀ ϖ B p).Finite := by
  let P := presentation V₀ hV₀ p.left
  let Q := presentation V₀ hV₀ p₀
  let a := actualArrow V₀ hV₀ p.hom
  let m : P.U ⟶ Q.U := P.iso.inv ≫ a ≫ Q.iso.hom
  obtain ⟨t, ht, hnu⟩ := LocalTemperedLevelG1.exists_retained_tree P Q m
  have hret : P.tateNuG a (CurveConfig.lab t) := by
    have hret' : P.tateNuG (a ≫ Q.iso.hom) (CurveConfig.lab t) := hnu
    rw [retained_post_iso P a Q.iso] at hret'
    exact hret'
  exact finite_crossHCW V₀ hV₀ V₁ hV₁ ϖ hϖ P a p.left.g ht hret hB

section Nonempty
variable [IsSepClosed Ω₀] [IsSepClosed Ω₁] [IsAlgClosed Ω₁]
  [ConnectedSpace (Spec (.of R))]

/-- ONE finite bound works for all original objects over the source anchor. The actual
target finite-level Galois property is transported by the existing ordinary etale path. -/
theorem exists_uniform_nonempty_balls (p₀ : PtGal Φ₀ W₀) (ϖ : O) (hϖ : Irreducible ϖ) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ p : Over p₀, (anchoredBall V₀ hV₀ V₁ hV₁ p₀ ϖ B p).Nonempty := by
  let Q := presentation V₀ hV₀ p₀
  obtain ⟨B, hB, hnonempty⟩ :=
    LocalTemperedLevelNonempty.uniform_corrected_nonempty V₀ hV₀ V₁ hV₁ ϖ hϖ Q
  obtain ⟨β⟩ := ActualOriginalThetaAffineSchemePath.nonempty_typeFiberIso R Ω₀ Ω₁
  refine ⟨B, hB, ?_⟩
  intro p
  let P := presentation V₀ hV₀ p.left
  let a := actualArrow V₀ hV₀ p.hom
  let m : P.U ⟶ Q.U := P.iso.inv ≫ a ≫ Q.iso.hom
  haveI := P.Lv.L.etale
  haveI := P.Lv.L.finite
  have hgal : ∀ t t' : P.Lv.L.B →ₐ[R] Ω₁, ∃ σ : P.Lv.L.B ≃ₐ[R] P.Lv.L.B,
      t.comp (σ : P.Lv.L.B →ₐ[R] P.Lv.L.B) = t' := by
    intro t t'
    obtain ⟨σ, hσ, _⟩ := LocalTemperedEndpointClass.level_unique_transitivity β P.Lv.L.B
      (presentation_galois V₀ hV₀ p.left) t t'
    exact ⟨σ, hσ⟩
  obtain ⟨v⟩ := LocalTemperedEndpointCompactness.target_fibre_nonempty V₀ hV₀ V₁ hV₁ p.left
  obtain ⟨γ, hγ⟩ := hnonempty P m hgal ((Φ₀).map P.iso.hom p.left.g) ((Φ₁).map P.iso.hom v)
  refine ⟨(Φ₁).map P.iso.inv γ, ?_⟩
  change crossHCW V₀ hV₀ V₁ hV₁ P a ϖ p.left.g ((Φ₁).map P.iso.inv γ) B
  unfold crossHCW
  rw [Functor.map_inv_hom'_apply]
  have hret : (fun i => ¬ CurveConfig.Contr (K := curveConfig P.Lv.Z P.hdim)
      (Pres.sfm P Q m) i) = P.tateNuG a := by
    change P.tateNuG (a ≫ Q.iso.hom) = P.tateNuG a
    exact retained_post_iso P a Q.iso
  rw [hret] at hγ
  exact hγ

end Nonempty

/-- The actual refinement-stable finite-subset system over the original source anchor. -/
def anchoredSubsetSystem (p₀ : PtGal Φ₀ W₀) (ϖ : O) (hϖ : Irreducible ϖ) (B : ℝ≥0∞) :
    Over p₀ ⥤ Type u where
  obj p := anchoredBall V₀ hV₀ V₁ hV₁ p₀ ϖ B p
  map f := TypeCat.ofHom fun γ =>
    ⟨(F).map f.left γ.1,
      anchoredBall_map V₀ hV₀ V₁ hV₁ p₀ ϖ hϖ B f ⟨γ.1, γ.2, rfl⟩⟩
  map_id p := by
    ext γ
    exact Functor.map_id_apply F p.left γ.1
  map_comp f g := by
    ext γ
    exact Functor.map_comp_apply F f.left g.left γ.1

section CompatibleFamily
variable [IsSepClosed Ω₀] [IsSepClosed Ω₁] [IsAlgClosed Ω₁]
  [ConnectedSpace (Spec (.of R))]

/-- Corrected-ball geometry, compactness on Over p0, and the INITIAL original forgetful
functor construct an actual compatible endpoint family on ALL source-pointed W objects.
The only displayed domination premise is the original independent W10 source theorem. -/
theorem exists_compatible_endpoint_family
    (hdom : IsDominating Φ₀ W₀) (ϖ : O) (hϖ : Irreducible ϖ) :
    ∃ γ : ∀ p : PtGal Φ₀ W₀, (Φ₁).obj p.G,
      LocalTemperedCompatibleExtension.CompatibleEndpointFamily V₀ hV₀ V₁ hV₁ γ := by
  haveI := isCofiltered hdom (isRigid_galClassW V₀ hV₀ (Level.IsW x))
  let p₀ : PtGal Φ₀ W₀ := IsCofiltered.nonempty.some
  obtain ⟨B, hB, hne⟩ := exists_uniform_nonempty_balls V₀ hV₀ V₁ hV₁ p₀ ϖ hϖ
  let S := anchoredSubsetSystem V₀ hV₀ V₁ hV₁ p₀ ϖ hϖ B
  haveI : ∀ p : Over p₀, Finite (S.obj p) :=
    fun p => (anchoredBall_finite V₀ hV₀ V₁ hV₁ p₀ ϖ hϖ hB p).to_subtype
  haveI : ∀ p : Over p₀, Nonempty (S.obj p) := fun p => (hne p).to_subtype
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system S
  let t : (Over.forget p₀ ⋙ F).sections :=
    ⟨fun p => (s p).1, fun f => congrArg Subtype.val (hs f)⟩
  obtain ⟨γ, hγ⟩ := (Functor.bijective_sectionsPrecomp (Over.forget p₀) F).2 t
  exact ⟨γ.1, γ.2⟩

end CompatibleFamily
end CorrectedBalls

end Iut.SourceFaithful.LocalTemperedAnchoredCompactness

#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.exists_galois_presentation
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.presentation
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.presentation_galois
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.retained_post_iso
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.anchoredBall
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.anchoredBall_map
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.anchoredBall_finite
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.exists_uniform_nonempty_balls
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.anchoredSubsetSystem
#print axioms Iut.SourceFaithful.LocalTemperedAnchoredCompactness.exists_compatible_endpoint_family
