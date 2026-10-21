import LocalTemperedLevelRigidity
import LocalTemperedLevelLength

/-!
# Corrected anchor predicates respect the original pointed-arrow quotient

An equality at one source fibre point factors actual Pres arrows by a target
conjHom. Its model map is an actual automorphism of the target model, so it
preserves exactly which source components are contracted. Consequently the
height-corrected endpoint condition respects representative choices and the
anchor triangles of the ORIGINAL PtGal. No target point or endpoint path is
chosen or assumed.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Pi1.Orbifold
open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj
open TemperedFundamentalGroups.GaloisObject TemperedFundamentalGroups.GaloisLimit
open scoped ENNReal

namespace Iut.SourceFaithful.LocalTemperedAnchorInvariance
open LocalTemperedLevelRigidity LocalTemperedLevelLength

section Topology
variable {Z Z₁ Z₂ : Type u} [TopologicalSpace Z]
  [TopologicalSpace Z₁] [TopologicalSpace Z₂] {ι : Type u}
  {C : CurveConfig Z ι}

/-- A target homeomorphism may change the target type, but cannot create or
remove a contracted source component. -/
theorem contr_homeomorph_postcomp (f : Z → Z₁) (e : Z₁ ≃ₜ Z₂) (i : ι) :
    CurveConfig.Contr (K := C) (e ∘ f) i ↔ CurveConfig.Contr (K := C) f i := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨e.symm y,?_⟩
    rw [← Set.image_singleton,← hy,Set.image_comp,← Set.image_comp,
      e.symm_comp_self,Set.image_id]
  · rintro ⟨y,hy⟩
    exact ⟨e y,by rw [Set.image_comp,hy,Set.image_singleton]⟩

end Topology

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

/-- Arrows identified by one actual source point have special-fibre maps
differing by an actual target model action. -/
theorem modelMaps_differ_by_target_action {X Y : TempObj O R A} (P : Pres x X)
    (f f' : X ⟶ Y) (g : (Φ₀).obj X)
    (h : (Φ₀).map f g = (Φ₀).map f' g) :
    ∃ k : Y.Lv.L.H0, P.tateMapG f = (Y.Lv.ρs k) ∘ P.tateMapG f' := by
  have hU : fibreMap V₀ hV₀ (P.iso.inv ≫ f)
      ((Φ₀).map P.iso.hom g) =
    fibreMap V₀ hV₀ (P.iso.inv ≫ f') ((Φ₀).map P.iso.hom g) := by
    simp only [← tempFibre_map_apply,← Functor.map_comp_apply,Iso.hom_inv_id_assoc]
    exact h
  obtain ⟨q,-,-,hq⟩ := exists_rep V₀ hV₀ ((Φ₀).map P.iso.hom g)
  rw [hq] at hU
  obtain ⟨k,hk⟩ := Quotient.exact hU
  have hF : P.iso.inv ≫ f = (P.iso.inv ≫ f') ≫ conjHom Y k :=
    hom_eq_of_preMap_eq V₀ hV₀ P.idem _ _ q (by
      change preMap V₀ hV₀ (P.iso.inv ≫ f) q =
        k • preMap V₀ hV₀ (P.iso.inv ≫ f') q
      exact hk.symm)
  refine ⟨k,?_⟩
  have hpsi := congrArg (fun a : P.U ⟶ Y => a.ψ) hF
  funext z
  apply Subtype.ext
  change (P.iso.inv ≫ f).ψ z.1 =
    (Y.Lv.ρ k).hom ((P.iso.inv ≫ f').ψ z.1)
  rw [hpsi]
  rfl

/-- Retained-component predicates are independent of the actual arrow
representative whenever the source fibre maps agree at its marked point. -/
theorem tateNuG_eq_of_source_eq {X Y : TempObj O R A} (P : Pres x X)
    (f f' : X ⟶ Y) (g : (Φ₀).obj X)
    (h : (Φ₀).map f g = (Φ₀).map f' g) : P.tateNuG f = P.tateNuG f' := by
  obtain ⟨k,hmap⟩ := modelMaps_differ_by_target_action V₀ hV₀ P f f' g h
  funext i
  apply propext
  change ¬ CurveConfig.Contr (K := curveConfig P.Lv.Z P.hdim) (P.tateMapG f) i ↔
    ¬ CurveConfig.Contr (K := curveConfig P.Lv.Z P.hdim) (P.tateMapG f') i
  rw [hmap,CurveConfig.contr_homeomorph_comp]

/-- The SAME corrected cross-endpoint condition descends through the
original source-pointed-arrow equality. The target endpoint stays arbitrary. -/
theorem crossHCW_iff_of_source_eq
    [CharZero K] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [IsReduced R]
    {X Y : TempObj O R A} (P : Pres x X) (f f' : X ⟶ Y)
    (g : (Φ₀).obj X) (h : (Φ₀).map f g = (Φ₀).map f' g)
    (ϖ : O) (u : (Φ₀).obj X) (gamma : (Φ₁).obj X) (L : ℝ≥0∞) :
    crossHCW V₀ hV₀ V₁ hV₁ P f ϖ u gamma L ↔
      crossHCW V₀ hV₀ V₁ hV₁ P f' ϖ u gamma L := by
  unfold crossHCW
  rw [tateNuG_eq_of_source_eq V₀ hV₀ P f f' g h]

/-- All actual representatives of source-pointed arrows to one fixed
source anchor give the same retained-component predicate. In particular,
the Over p0 triangle need only hold in the original pointed category. -/
theorem anchored_tateNuG_eq (p q p₀ : PtGal Φ₀ W₀)
    (a : p ⟶ q) (b : q ⟶ p₀) (c : p ⟶ p₀) (P : Pres x p.G) :
    P.tateNuG (actualArrow V₀ hV₀ c) =
      P.tateNuG (actualArrow V₀ hV₀ a ≫ actualArrow V₀ hV₀ b) := by
  apply tateNuG_eq_of_source_eq V₀ hV₀ P _ _ p.g
  rw [Functor.map_comp_apply,actualArrow_source,actualArrow_source,actualArrow_source]
  rw [a.2.2,b.2.2,c.2.2]

end Iut.SourceFaithful.LocalTemperedAnchorInvariance

#print axioms Iut.SourceFaithful.LocalTemperedAnchorInvariance.contr_homeomorph_postcomp
#print axioms Iut.SourceFaithful.LocalTemperedAnchorInvariance.modelMaps_differ_by_target_action
#print axioms Iut.SourceFaithful.LocalTemperedAnchorInvariance.tateNuG_eq_of_source_eq
#print axioms Iut.SourceFaithful.LocalTemperedAnchorInvariance.crossHCW_iff_of_source_eq
#print axioms Iut.SourceFaithful.LocalTemperedAnchorInvariance.anchored_tateNuG_eq
