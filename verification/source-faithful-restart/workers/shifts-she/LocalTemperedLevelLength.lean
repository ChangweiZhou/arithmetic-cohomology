import TemperedFundamentalGroups.Andre.HeightW
import TemperedFundamentalGroups.Topology.HeightBound
import TemperedFundamentalGroups.SemistableReduction.HarmonicXProof
import TemperedFundamentalGroups.SemistableReduction.TwoComponents

/-!
# Cross-endpoint length control on the actual semistable W-model levels

The two endpoints may have different geometric-point fields and different `R`-algebra maps.
Their fibre elements are compared inside the SAME universal covering tree of each actual
W-model. Existing harmonic model geometry proves refinement monotonicity; finite tree balls
prove finiteness at the target endpoint. No endpoint natural isomorphism or compatible-choice
hypothesis is added.

This is the scheme-level primitive used inside the orbifold induction construction. It does
not supply a uniform bound with nonempty target balls throughout the entire tower.
-/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Pi1.Orbifold Set TopologicalSpace
open TemperedFundamentalGroups
open TemperedFundamentalGroups.TempObj TemperedFundamentalGroups.GaloisObject
open scoped ENNReal
namespace Iut.SourceFaithful.LocalTemperedLevelLength

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K}
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  {Ω₀ Ω₁ : Type u} [Field Ω₀] [Field Ω₁]
  [Algebra K Ω₀] [Algebra R Ω₀] [IsScalarTower K R Ω₀]
  [Algebra K Ω₁] [Algebra R Ω₁] [IsScalarTower K R Ω₁]
  (V₀ : ValuationSubring Ω₀) (hV₀ : V₀.comap (algebraMap K Ω₀) = O)
  (V₁ : ValuationSubring Ω₁) (hV₁ : V₁.comap (algebraMap K Ω₁) = O)
  {x : R}

/-- Tree distance between points at different actual geometric endpoints of the same level. -/
def crossLength (ϖ : O) {X : TempObj O R A} (P : Pres x X)
    (g : (tempFibre O R A V₀ hV₀).obj X) (gamma : (tempFibre O R A V₁ hV₁).obj X) : ℝ≥0∞ :=
  CurveConfig.tlen (P.D.weight ϖ)
    (P.vtx V₀ hV₀ ((tempFibre O R A V₀ hV₀).map P.iso.hom g))
    (P.vtx V₁ hV₁ ((tempFibre O R A V₁ hV₁).map P.iso.hom gamma))

/-- Cross-endpoint lengths decrease along actual model refinements. The harmonicity and
node inputs here are the PROVED pinned geometric theorems. -/
theorem crossLength_map_le (ϖ : O) (hϖ : Irreducible ϖ)
    {X Y : TempObj O R A} (P : Pres x X) (Q : Pres x Y) (a : X ⟶ Y)
    (g : (tempFibre O R A V₀ hV₀).obj X) (gamma : (tempFibre O R A V₁ hV₁).obj X) :
    crossLength V₀ hV₀ V₁ hV₁ ϖ Q
        ((tempFibre O R A V₀ hV₀).map a g) ((tempFibre O R A V₁ hV₁).map a gamma) ≤
      crossLength V₀ hV₀ V₁ hV₁ ϖ P g gamma := by
  let m : P.U ⟶ Q.U := P.iso.inv ≫ a ≫ Q.iso.hom
  have key₀ : ∀ z, (tempFibre O R A V₀ hV₀).map Q.iso.hom
      ((tempFibre O R A V₀ hV₀).map a z) =
        (tempFibre O R A V₀ hV₀).map m ((tempFibre O R A V₀ hV₀).map P.iso.hom z) := fun z => by
    simp only [m, Functor.map_comp_apply, Functor.map_hom_inv'_apply]
  have key₁ : ∀ z, (tempFibre O R A V₁ hV₁).map Q.iso.hom
      ((tempFibre O R A V₁ hV₁).map a z) =
        (tempFibre O R A V₁ hV₁).map m ((tempFibre O R A V₁ hV₁).map P.iso.hom z) := fun z => by
    simp only [m, Functor.map_comp_apply, Functor.map_hom_inv'_apply]
  rw [crossLength, crossLength, key₀, key₁, vtx_map, vtx_map]
  exact CurveConfig.tlen_map_le (continuous_covMap P Q m) (covMap_fst P Q m)
    (fun i hi => curveConfig_contr_or P.hdim Q.hdim (continuous_specialFibreMap _ _)
      (isClosedMap_specialFibreMap m) i hi)
    (curveConfig_injective_C Q.hdim)
    (WData.isHarmonicWeight TemperedFundamentalGroups.SemistableReduction.harmonicXS
      TemperedFundamentalGroups.SemistableReduction.nodeOfTwoComponents
      ϖ hϖ m P.D Q.D P.hdim Q.hdim) _ _

/-- A finite-radius ball in the actual target fibre is finite, even when its centre comes
from the OTHER geometric endpoint. -/
theorem finite_crossLength_le (ϖ : O) (hϖ : Irreducible ϖ)
    {X : TempObj O R A} (P : Pres x X) (g : (tempFibre O R A V₀ hV₀).obj X)
    {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    {gamma | crossLength V₀ hV₀ V₁ hV₁ ϖ P g gamma ≤ L}.Finite := by
  classical
  haveI := P.Lv.L.finite
  haveI := P.Lv.L.etale
  obtain ⟨mu, hmu, hweight⟩ := WData.exists_weight_pos
    TemperedFundamentalGroups.SemistableReduction.harmonicXS
    TemperedFundamentalGroups.SemistableReduction.nodeOfTwoComponents
    ϖ hϖ (X := P.U) P.D P.hdim
  have hT := CurveConfig.finite_tlen_le hmu hweight
    (P.vtx V₀ hV₀ ((tempFibre O R A V₀ hV₀).map P.iso.hom g)) hL
  let S : Set ((tempFibre O R A V₁ hV₁).obj P.U) := {z | CurveConfig.tlen (P.D.weight ϖ)
    (P.vtx V₀ hV₀ ((tempFibre O R A V₀ hV₀).map P.iso.hom g)) (P.vtx V₁ hV₁ z) ≤ L}
  let F : (tempFibre O R A V₁ hV₁).obj P.U → (P.Lv.L.B →ₐ[R] Ω₁) × _ := fun z =>
    ((Quotient.out z : PreFibre Ω₁ V₁ hV₁ P.U).1.1, P.vtx V₁ hV₁ z)
  have hF : Set.InjOn F S := fun z _ z' _ h =>
    P.injective_out_vtx V₁ hV₁ (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have hS : S.Finite := Set.Finite.of_finite_image
    ((Set.finite_univ.prod hT).subset (by rintro _ ⟨z, hz, rfl⟩; exact ⟨trivial, hz⟩)) hF
  refine (hS.preimage (f := (tempFibre O R A V₁ hV₁).map P.iso.hom)
    fun z _ z' _ h => ?_).subset fun z hz => hz
  have h' := congrArg ((tempFibre O R A V₁ hV₁).map P.iso.inv) h
  rwa [Functor.map_hom_inv'_apply, Functor.map_hom_inv'_apply] at h'

/-- Every individual cross-endpoint tree distance is finite. -/
theorem crossLength_ne_top (ϖ : O) {X : TempObj O R A} (P : Pres x X)
    (g : (tempFibre O R A V₀ hV₀).obj X) (gamma : (tempFibre O R A V₁ hV₁).obj X) :
    crossLength V₀ hV₀ V₁ hV₁ ϖ P g gamma ≠ ⊤ := by
  apply CurveConfig.tlen_ne_top
  intro z
  unfold WData.weight
  split_ifs <;> simp

/-- Pointed refinements send an entire fixed-radius target ball into the next ball.
This local refinement stability is derived from the model geometry above. -/
theorem map_crossLength_ball (ϖ : O) (hϖ : Irreducible ϖ)
    {X Y : TempObj O R A} (P : Pres x X) (Q : Pres x Y) (a : X ⟶ Y)
    (g : (tempFibre O R A V₀ hV₀).obj X) (g' : (tempFibre O R A V₀ hV₀).obj Y)
    (ha : (tempFibre O R A V₀ hV₀).map a g = g') (L : ℝ≥0∞) :
    (tempFibre O R A V₁ hV₁).map a ''
        {gamma | crossLength V₀ hV₀ V₁ hV₁ ϖ P g gamma ≤ L} ⊆
      {gamma | crossLength V₀ hV₀ V₁ hV₁ ϖ Q g' gamma ≤ L} := by
  rintro _ ⟨gamma, hgamma, rfl⟩
  rw [← ha]
  exact (crossLength_map_le V₀ hV₀ V₁ hV₁ ϖ hϖ P Q a g gamma).trans hgamma

section HeightCorrected
variable [IsReduced R] [Subsingleton A]

/-- The height-corrected predicate between DIFFERENT geometric endpoints, anchored to the
actual model map to `X₀`. Raw lengths need not have a uniform bound under refinement. -/
def crossHCW {X₀ X : TempObj O R A} (P : Pres x X) (a : X ⟶ X₀) (ϖ : O)
    (g : (tempFibre O R A V₀ hV₀).obj X) (gamma : (tempFibre O R A V₁ hV₁).obj X)
    (L : ℝ≥0∞) : Prop :=
  CurveConfig.HC (P.D.weight ϖ) (P.tateNuG a)
    (P.vtx V₀ hV₀ ((tempFibre O R A V₀ hV₀).map P.iso.hom g))
    (P.vtx V₁ hV₁ ((tempFibre O R A V₁ hV₁).map P.iso.hom gamma)) L

/-- PROVED harmonic/edge-lifting geometry preserves the height-corrected endpoint predicate
under actual model morphisms, with no assumed endpoint isomorphism or stable-set input. -/
theorem crossHCW_map (ϖ : O) (hϖ : Irreducible ϖ)
    {X₀ X Y : TempObj O R A} (P : Pres x X) (Q : Pres x Y) (a : X ⟶ Y) (b : Y ⟶ X₀)
    (g : (tempFibre O R A V₀ hV₀).obj X) (gamma : (tempFibre O R A V₁ hV₁).obj X)
    (L : ℝ≥0∞) (H : crossHCW V₀ hV₀ V₁ hV₁ P (a ≫ b) ϖ g gamma L) :
    crossHCW V₀ hV₀ V₁ hV₁ Q b ϖ
      ((tempFibre O R A V₀ hV₀).map a g) ((tempFibre O R A V₁ hV₁).map a gamma) L := by
  let m : P.U ⟶ Q.U := P.iso.inv ≫ a ≫ Q.iso.hom
  have key₀ : ∀ z, (tempFibre O R A V₀ hV₀).map Q.iso.hom
      ((tempFibre O R A V₀ hV₀).map a z) =
        (tempFibre O R A V₀ hV₀).map m ((tempFibre O R A V₀ hV₀).map P.iso.hom z) := fun z => by
    simp only [m, Functor.map_comp_apply, Functor.map_hom_inv'_apply]
  have key₁ : ∀ z, (tempFibre O R A V₁ hV₁).map Q.iso.hom
      ((tempFibre O R A V₁ hV₁).map a z) =
        (tempFibre O R A V₁ hV₁).map m ((tempFibre O R A V₁ hV₁).map P.iso.hom z) := fun z => by
    simp only [m, Functor.map_comp_apply, Functor.map_hom_inv'_apply]
  unfold crossHCW at H ⊢
  rw [key₀, key₁, vtx_map, vtx_map]
  have hNC := fun i hi => curveConfig_contr_or P.hdim Q.hdim (continuous_specialFibreMap _ _)
    (isClosedMap_specialFibreMap m) i hi
  have hw := WData.isHarmonicWeight TemperedFundamentalGroups.SemistableReduction.harmonicXS
    TemperedFundamentalGroups.SemistableReduction.nodeOfTwoComponents ϖ hϖ m P.D Q.D P.hdim Q.hdim
  refine CurveConfig.hc_map (continuous_covMap P Q m) (covMap_fst P Q m) hNC
    (curveConfig_injective_C Q.hdim) hw (WData.weight_ne_top P.D ϖ)
    (CurveConfig.isWalkLifting_of_isEdgeLifting (continuous_covMap P Q m) (covMap_fst P Q m)
      hNC (curveConfig_injective_C Q.hdim) hw
      (WData.isEdgeLifting TemperedFundamentalGroups.SemistableReduction.harmonicXS
        TemperedFundamentalGroups.SemistableReduction.nodeOfTwoComponents
        ϖ hϖ m P.D Q.D P.hdim Q.hdim)) ?_ _ _ L H
  intro t ht hc hnu hcP
  obtain ⟨i, hi⟩ := ht
  rw [CurveConfig.lab_of hi] at hc hcP
  obtain ⟨i', hi', hii'⟩ := CurveConfig.map_gen_of_not_contr (covMap_fst P Q m) hNC hi hc
  rw [CurveConfig.img, CurveConfig.lab_of hi'] at hnu
  apply hnu
  obtain ⟨y, hy⟩ := hcP
  refine ⟨y, ?_⟩
  have hcomp : P.tateMapG (a ≫ b) = Q.tateMapG b ∘ specialFibreMap m.ψ m.ψ_toSpec := by
    funext z
    apply Subtype.ext
    change (P.iso.inv ≫ a ≫ b).ψ z.1 = (Q.iso.inv ≫ b).ψ (m.ψ z.1)
    simp only [m, comp_ψ, Scheme.Hom.comp_apply]
    congr 1
    have hh := congrArg (fun f => f.ψ) Q.iso.hom_inv_id
    simp only [comp_ψ] at hh
    rw [← Scheme.Hom.comp_apply Q.iso.hom.ψ Q.iso.inv.ψ, hh]
    rfl
  have hy' : Q.tateMapG b '' (specialFibreMap m.ψ m.ψ_toSpec ''
      (curveConfig P.Lv.Z P.hdim).C i) = {y} := by
    rw [← hy, hcomp]
    exact (Set.image_comp _ _ _).symm
  exact (congrArg (fun ss => Q.tateMapG b '' ss) hii').symm.trans hy'

/-- Height-corrected bounded target sets are finite when the fixed model map retains a
component. This uses actual tree geometry and the cross-endpoint finiteness theorem. -/
theorem finite_crossHCW (ϖ : O) (hϖ : Irreducible ϖ)
    {X₀ X : TempObj O R A} (P : Pres x X) (a : X ⟶ X₀)
    (g : (tempFibre O R A V₀ hV₀).obj X)
    {t : (curveConfig P.Lv.Z P.hdim).Tree (universalCovering.root P.hdim P.z₀)}
    (ht : CurveConfig.IsComp t) (hnu : P.tateNuG a (CurveConfig.lab t))
    {L : ℝ≥0∞} (hL : L ≠ ⊤) :
    {gamma | crossHCW V₀ hV₀ V₁ hV₁ P a ϖ g gamma L}.Finite := by
  obtain ⟨M, hM, hdN⟩ := CurveConfig.exists_dN_le (WData.weight_ne_top P.D ϖ)
    (P.tateNuG a) ht hnu
  refine (finite_crossLength_le V₀ hV₀ V₁ hV₁ ϖ hϖ P g
    (L := L + (M + M))
    (ENNReal.add_ne_top.2 ⟨hL, ENNReal.add_ne_top.2 ⟨hM, hM⟩⟩)).subset fun gamma hgamma => ?_
  exact CurveConfig.tlen_le_of_hc_of_le hgamma hdN

end HeightCorrected

end Iut.SourceFaithful.LocalTemperedLevelLength
#print axioms Iut.SourceFaithful.LocalTemperedLevelLength.crossLength
#print axioms Iut.SourceFaithful.LocalTemperedLevelLength.crossLength_map_le
#print axioms Iut.SourceFaithful.LocalTemperedLevelLength.finite_crossLength_le
#print axioms Iut.SourceFaithful.LocalTemperedLevelLength.crossLength_ne_top
#print axioms Iut.SourceFaithful.LocalTemperedLevelLength.map_crossLength_ball
#print axioms Iut.SourceFaithful.LocalTemperedLevelLength.crossHCW
#print axioms Iut.SourceFaithful.LocalTemperedLevelLength.crossHCW_map
#print axioms Iut.SourceFaithful.LocalTemperedLevelLength.finite_crossHCW
