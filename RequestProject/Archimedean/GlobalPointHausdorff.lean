module

public import RequestProject.Archimedean.GlobalPointAffineTopology
public import RequestProject.Archimedean.AffinePointTensorTopology
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Separated schemes have Hausdorff spaces of genuine complex points

The carrier and topology here are exactly the accepted rigid scheme-point
wrapper and its final topology for actual affine section evaluations. The
point-pair map takes values in the Zariski carrier of the actual scheme fibre
product. Its continuity is proved by tensor-product evaluations on affine
opens and then descended through a surjective continuous open affine cover.
In particular, no assertion that arbitrary final topologies preserve products
is used. The scheme diagonal pulls back to equality of genuine complex points.
Algebraic separatedness therefore gives a closed analytic diagonal.

No smoothness, finite-type, analytic compactness, or prior separation hypothesis
on the global complex-point space enters this construction.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

namespace AffineSchemePoint

/-- On an affine open, the underlying scheme point determines the actual point
over `Spec ℂ`. Subtracting the evaluated complex constant recovers each section
evaluation from its vanishing locus. -/
theorem eq_of_underlying_eq {U : X.Opens} (hU : IsAffineOpen U)
    (p q : AffineSchemePoint f U)
    (h : (p.1 ≫ U.ι) default = (q.1 ≫ U.ι) default) : p = q := by
  letI := affineSectionAlgebra f U
  apply (equivAffineComplexPoint f hU).injective
  apply AffineComplexPoint.ext
  intro a
  have hnonzero (s : Γ(X, U)) :
      toAffineComplexPoint f hU p s ≠ 0 ↔ toAffineComplexPoint f hU q s ≠ 0 := by
    rw [toAffineComplexPoint_apply, toAffineComplexPoint_apply,
      sectionEvaluation_ne_zero_iff_mem_basicOpen,
      sectionEvaluation_ne_zero_iff_mem_basicOpen, h]
  let s := a - algebraMap ℂ Γ(X, U) (toAffineComplexPoint f hU p a)
  have hp : toAffineComplexPoint f hU p s = 0 := by
    change (toAffineComplexPoint f hU p).toAlgHom s = 0
    simp [s]
  have hq : toAffineComplexPoint f hU q s = 0 := by
    by_contra hq
    exact (hnonzero s).mpr hq hp
  change (toAffineComplexPoint f hU q).toAlgHom s = 0 at hq
  have he : toAffineComplexPoint f hU q a = toAffineComplexPoint f hU p a := by
    simpa [s, sub_eq_zero] using hq
  exact he.symm

end AffineSchemePoint

namespace GlobalSchemePoint

/-- The underlying Zariski point of the actual over-base scheme morphism. -/
def underlyingPoint (p : GlobalSchemePoint f) : X := p.point.val default

/-- Genuine complex points over the fixed complex base are determined by their
underlying scheme points. The proof uses a common actual affine open. -/
theorem underlyingPoint_injective : Function.Injective (underlyingPoint f) := by
  intro p q hpq
  obtain ⟨U, pU, hpU⟩ := exists_affinePoint f p
  have hp : underlyingPoint f p ∈ U.val := by
    rw [← hpU]
    exact (pU.1 default).property
  have hq : q.point.val default ∈ U.val := by
    change underlyingPoint f q ∈ U.val
    rwa [← hpq]
  obtain ⟨qU, hqU⟩ :=
    (AffineSchemePoint.mem_range_toGlobalPoint_iff f U.val q).mpr hq
  have hU : (pU.1 ≫ U.val.ι) default = (qU.1 ≫ U.val.ι) default := by
    change underlyingPoint f (AffineSchemePoint.toGlobalPoint f U.val pU) =
      underlyingPoint f (AffineSchemePoint.toGlobalPoint f U.val qU)
    rwa [hpU, hqU]
  have h := AffineSchemePoint.eq_of_underlying_eq f U.property pU qU hU
  rw [← hpU, ← hqU, h]

/-- The genuine scheme-valued pair, constructed by the fibre-product universal property. -/
def pairMorphism (p : GlobalSchemePoint f × GlobalSchemePoint f) :
    Spec (CommRingCat.of ℂ) ⟶ pullback f f :=
  pullback.lift p.1.point.val p.2.point.val
    (p.1.point.property.trans p.2.point.property.symm)

@[reassoc (attr := simp)]
theorem pairMorphism_fst (p : GlobalSchemePoint f × GlobalSchemePoint f) :
    pairMorphism f p ≫ pullback.fst f f = p.1.point.val :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem pairMorphism_snd (p : GlobalSchemePoint f × GlobalSchemePoint f) :
    pairMorphism f p ≫ pullback.snd f f = p.2.point.val :=
  pullback.lift_snd _ _ _

/-- The actual point-pair map to the Zariski carrier of the scheme fibre product. -/
def pairUnderlying (p : GlobalSchemePoint f × GlobalSchemePoint f) :
    ↑(pullback f f : Scheme) :=
  pairMorphism f p default

@[simp]
theorem pairUnderlying_fst (p : GlobalSchemePoint f × GlobalSchemePoint f) :
    pullback.fst f f (pairUnderlying f p) = underlyingPoint f p.1 := by
  change (pairMorphism f p ≫ pullback.fst f f) default = _
  rw [pairMorphism_fst]
  rfl

@[simp]
theorem pairUnderlying_snd (p : GlobalSchemePoint f × GlobalSchemePoint f) :
    pullback.snd f f (pairUnderlying f p) = underlyingPoint f p.2 := by
  change (pairMorphism f p ≫ pullback.snd f f) default = _
  rw [pairMorphism_snd]
  rfl

/-- The actual tensor-product affine chart of the scheme fibre product, using
the section scalar structures induced by the same morphism `f`. -/
def affinePairToPullback (U V : X.affineOpens) :
    letI := affineSectionAlgebra f U.val
    letI := affineSectionAlgebra f V.val
    Spec (CommRingCat.of (Γ(X, U.val) ⊗[ℂ] Γ(X, V.val))) ⟶ pullback f f := by
  letI := affineSectionAlgebra f U.val
  letI := affineSectionAlgebra f V.val
  refine (pullbackSpecIso ℂ Γ(X, U.val) Γ(X, V.val)).inv ≫
    pullback.map _ _ f f U.property.fromSpec V.property.fromSpec (𝟙 _) ?_ ?_
  · simpa only [Category.comp_id] using spec_affineSectionScalarMap f U.val U.property
  · simpa only [Category.comp_id] using spec_affineSectionScalarMap f V.val V.property

@[reassoc (attr := simp)]
theorem affinePairToPullback_fst (U V : X.affineOpens) :
    letI := affineSectionAlgebra f U.val
    letI := affineSectionAlgebra f V.val
    affinePairToPullback f U V ≫ pullback.fst f f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
        U.property.fromSpec := by
  letI := affineSectionAlgebra f U.val
  letI := affineSectionAlgebra f V.val
  simp [affinePairToPullback, Category.assoc]

@[reassoc (attr := simp)]
theorem affinePairToPullback_snd (U V : X.affineOpens) :
    letI := affineSectionAlgebra f U.val
    letI := affineSectionAlgebra f V.val
    affinePairToPullback f U V ≫ pullback.snd f f =
      Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫
        V.property.fromSpec := by
  letI := affineSectionAlgebra f U.val
  letI := affineSectionAlgebra f V.val
  simp [affinePairToPullback, Category.assoc]

/-- The algebra-valued tensor pair of the two actual affine scheme points. -/
def affinePairCoordinates (U V : X.affineOpens) :
    letI := affineSectionAlgebra f U.val
    letI := affineSectionAlgebra f V.val
    AffineSchemePoint f U.val × AffineSchemePoint f V.val →
      AffineComplexPoint (Γ(X, U.val) ⊗[ℂ] Γ(X, V.val)) := by
  letI := affineSectionAlgebra f U.val
  letI := affineSectionAlgebra f V.val
  exact fun p => AffineComplexPoint.tensorPair
    (AffineSchemePoint.toAffineComplexPoint f U.property p.1,
      AffineSchemePoint.toAffineComplexPoint f V.property p.2)

/-- Joint continuity uses the tensor-pair theorem for all tensor evaluations. -/
theorem continuous_affinePairCoordinates (U V : X.affineOpens) :
    letI := affineSectionAlgebra f U.val
    letI := affineSectionAlgebra f V.val
    Continuous (affinePairCoordinates f U V) := by
  letI := affineSectionAlgebra f U.val
  letI := affineSectionAlgebra f V.val
  exact AffineComplexPoint.continuous_tensorPair.comp
    ((AffineSchemePoint.homeomorphAffineComplexPoint f U.property).continuous.prodMap
      (AffineSchemePoint.homeomorphAffineComplexPoint f V.property).continuous)

/-- The local tensor construction is the actual scheme-valued pair, as verified
by both fibre-product projections. -/
theorem affinePairMorphism_eq (U V : X.affineOpens)
    (p : AffineSchemePoint f U.val × AffineSchemePoint f V.val) :
    letI := affineSectionAlgebra f U.val
    letI := affineSectionAlgebra f V.val
    Spec.map (CommRingCat.ofHom (affinePairCoordinates f U V p).toAlgHom.toRingHom) ≫
        affinePairToPullback f U V =
      pairMorphism f (AffineSchemePoint.toGlobalPoint f U.val p.1,
        AffineSchemePoint.toGlobalPoint f V.val p.2) := by
  letI := affineSectionAlgebra f U.val
  letI := affineSectionAlgebra f V.val
  apply pullback.hom_ext
  · rw [Category.assoc, affinePairToPullback_fst, pairMorphism_fst]
    change Spec.map (CommRingCat.ofHom
        (AffineComplexPoint.tensorPair
          (AffineSchemePoint.toAffineComplexPoint f U.property p.1,
            AffineSchemePoint.toAffineComplexPoint f V.property p.2)).toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeft :
            Γ(X, U.val) →ₐ[ℂ] Γ(X, U.val) ⊗[ℂ] Γ(X, V.val)).toRingHom) ≫
        U.property.fromSpec = p.1.1 ≫ U.val.ι
    rw [AffineComplexPoint.spec_tensorPair_comp_includeLeft_assoc]
    change Spec.map (affinePointSectionHom U.property p.1.1) ≫
      U.property.fromSpec = _
    rw [spec_affinePointSectionHom]
    simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]
  · rw [Category.assoc, affinePairToPullback_snd, pairMorphism_snd]
    change Spec.map (CommRingCat.ofHom
        (AffineComplexPoint.tensorPair
          (AffineSchemePoint.toAffineComplexPoint f U.property p.1,
            AffineSchemePoint.toAffineComplexPoint f V.property p.2)).toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeRight.toRingHom) ≫
        V.property.fromSpec = p.2.1 ≫ V.val.ι
    rw [AffineComplexPoint.spec_tensorPair_comp_includeRight_assoc]
    change Spec.map (affinePointSectionHom V.property p.2.1) ≫
      V.property.fromSpec = _
    rw [spec_affinePointSectionHom]
    simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc]

/-- On two affine opens the genuine pair map factors through the spectrum of
their tensor product. This is a theorem about the actual morphisms. -/
theorem pairUnderlying_affine (U V : X.affineOpens)
    (p : AffineSchemePoint f U.val × AffineSchemePoint f V.val) :
    letI := affineSectionAlgebra f U.val
    letI := affineSectionAlgebra f V.val
    pairUnderlying f (AffineSchemePoint.toGlobalPoint f U.val p.1,
        AffineSchemePoint.toGlobalPoint f V.val p.2) =
      affinePairToPullback f U V
        (AffineComplexPoint.underlyingPoint (affinePairCoordinates f U V p)) := by
  letI := affineSectionAlgebra f U.val
  letI := affineSectionAlgebra f V.val
  exact (congrArg (fun g : Spec (CommRingCat.of ℂ) ⟶ pullback f f => g default)
    (affinePairMorphism_eq f U V p)).symm

/-- The actual pair map is jointly continuous on each product of affine point spaces. -/
theorem continuous_pairUnderlying_affine (U V : X.affineOpens) :
    Continuous (fun p : AffineSchemePoint f U.val × AffineSchemePoint f V.val =>
      pairUnderlying f (AffineSchemePoint.toGlobalPoint f U.val p.1,
        AffineSchemePoint.toGlobalPoint f V.val p.2)) := by
  letI := affineSectionAlgebra f U.val
  letI := affineSectionAlgebra f V.val
  have h := (affinePairToPullback f U V).continuous.comp
    (AffineComplexPoint.continuous_underlyingPoint.comp
      (continuous_affinePairCoordinates f U V))
  convert h using 1
  funext p
  exact pairUnderlying_affine f U V p

/-- The disjoint union of all actual affine scheme-point spaces. -/
abbrev AffinePointCover := Σ U : X.affineOpens, AffineSchemePoint f U.val

/-- The affine cover map consists of the accepted genuine inclusions. -/
def affineCoverMap (p : AffinePointCover f) : GlobalSchemePoint f :=
  AffineSchemePoint.toGlobalPoint f p.1.val p.2

theorem affineCoverMap_surjective : Function.Surjective (affineCoverMap f) := by
  intro p
  obtain ⟨U, q, hq⟩ := exists_affinePoint f p
  exact ⟨⟨U, q⟩, hq⟩

theorem continuous_affineCoverMap : Continuous (affineCoverMap f) :=
  continuous_sigma fun U => AffineSchemePoint.continuous_toGlobalPoint f U.property

theorem isOpenMap_affineCoverMap : IsOpenMap (affineCoverMap f) :=
  isOpenMap_sigma.mpr fun U => AffineSchemePoint.isOpenMap_toGlobalPoint f U.property

/-- The cover is an open quotient map, not merely a final-topology presentation. -/
theorem isOpenQuotientMap_affineCoverMap : IsOpenQuotientMap (affineCoverMap f) :=
  ⟨affineCoverMap_surjective f, continuous_affineCoverMap f, isOpenMap_affineCoverMap f⟩

/-- Openness is the hypothesis that makes passage to the product valid. -/
theorem isOpenQuotientMap_affineCoverMap_prod :
    IsOpenQuotientMap (Prod.map (affineCoverMap f) (affineCoverMap f)) :=
  (isOpenQuotientMap_affineCoverMap f).prodMap (isOpenQuotientMap_affineCoverMap f)

private theorem continuous_sigma_product
    {ι κ : Type*} {A : ι → Type*} {B : κ → Type*} {T : Type*}
    [∀ i, TopologicalSpace (A i)] [∀ j, TopologicalSpace (B j)] [TopologicalSpace T]
    (g : (Σ i, A i) × (Σ j, B j) → T)
    (hg : ∀ i j, Continuous (fun p : A i × B j => g (⟨i, p.1⟩, ⟨j, p.2⟩))) :
    Continuous g := by
  let e : (Σ i, A i) × (Σ j, B j) ≃ₜ Σ i, A i × (Σ j, B j) :=
    Homeomorph.sigmaProdDistrib
  have h : Continuous (fun p : Σ i, A i × (Σ j, B j) =>
      g (⟨p.1, p.2.1⟩, p.2.2)) := by
    apply continuous_sigma
    intro i
    let e' : A i × (Σ j, B j) ≃ₜ Σ j, B j × A i :=
      (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
    have h' : Continuous (fun p : Σ j, B j × A i =>
        g (⟨i, p.2.2⟩, ⟨p.1, p.2.1⟩)) := by
      apply continuous_sigma
      intro j
      simpa only [Function.comp_def, Prod.swap] using (hg i j).comp continuous_swap
    exact h'.comp e'.continuous
  exact h.comp e.continuous

/-- Joint affine continuity gives continuity upstairs on the product of the
disjoint-union cover. Both sigma-product identifications are homeomorphisms. -/
theorem continuous_pairUnderlying_affineCover :
    Continuous (pairUnderlying f ∘ Prod.map (affineCoverMap f) (affineCoverMap f)) := by
  apply continuous_sigma_product
  intro U V
  change Continuous (fun p : AffineSchemePoint f U.val × AffineSchemePoint f V.val =>
    pairUnderlying f (AffineSchemePoint.toGlobalPoint f U.val p.1,
      AffineSchemePoint.toGlobalPoint f V.val p.2))
  exact continuous_pairUnderlying_affine f U V

/-- The genuine pair map is continuous for the accepted global analytic topology
and the Zariski topology on the genuine scheme fibre product. -/
theorem continuous_pairUnderlying : Continuous (pairUnderlying f) :=
  (isOpenQuotientMap_affineCoverMap_prod f).continuous_comp_iff.mp
    (continuous_pairUnderlying_affineCover f)

/-- Repeating a genuine point factors through the actual scheme diagonal. -/
theorem pairMorphism_self (p : GlobalSchemePoint f) :
    pairMorphism f (p, p) = p.point.val ≫ pullback.diagonal f := by
  apply pullback.hom_ext <;> simp

/-- Membership in the actual scheme diagonal is exactly equality of the two
genuine complex points; projecting a diagonal witness uses underlying-point injectivity. -/
theorem pairUnderlying_mem_range_diagonal_iff
    (p : GlobalSchemePoint f × GlobalSchemePoint f) :
    pairUnderlying f p ∈ Set.range (pullback.diagonal f) ↔ p.1 = p.2 := by
  constructor
  · rintro ⟨x, hx⟩
    apply underlyingPoint_injective f
    have hfst : underlyingPoint f p.1 = x := by
      rw [← pairUnderlying_fst f p, ← hx]
      change (pullback.diagonal f ≫ pullback.fst f f) x = x
      simp
    have hsnd : underlyingPoint f p.2 = x := by
      rw [← pairUnderlying_snd f p, ← hx]
      change (pullback.diagonal f ≫ pullback.snd f f) x = x
      simp
    exact hfst.trans hsnd.symm
  · intro h
    rcases p with ⟨p, q⟩
    dsimp at h
    subst q
    refine ⟨underlyingPoint f p, ?_⟩
    change (p.point.val ≫ pullback.diagonal f) default = pairMorphism f (p, p) default
    rw [pairMorphism_self]

/-- The inverse image of the genuine scheme diagonal is the analytic equality diagonal. -/
theorem preimage_range_diagonal :
    pairUnderlying f ⁻¹' Set.range (pullback.diagonal f) =
      Set.diagonal (GlobalSchemePoint f) := by
  ext p
  exact pairUnderlying_mem_range_diagonal_iff f p

/-- Algebraic separatedness makes the actual scheme diagonal closed in its
Zariski fibre-product carrier. -/
theorem isClosed_range_diagonal [IsSeparated f] :
    IsClosed (Set.range (pullback.diagonal f)) := by
  letI : IsClosedImmersion (pullback.diagonal f) := IsSeparated.isClosedImmersion_diagonal
  exact (pullback.diagonal f).isClosedEmbedding.isClosed_range

/-- Separatedness makes the diagonal closed for the actual evaluation-final topology. -/
theorem isClosed_analytic_diagonal [IsSeparated f] :
    IsClosed (Set.diagonal (GlobalSchemePoint f)) := by
  rw [← preimage_range_diagonal f]
  exact (isClosed_range_diagonal f).preimage (continuous_pairUnderlying f)

/-- Every separated scheme over `Spec ℂ` has a Hausdorff space of genuine complex
points for the accepted evaluation-final topology. No smoothness, finite type,
analytic compactness, or Hausdorff input is required. -/
theorem t2Space_of_isSeparated [IsSeparated f] : T2Space (GlobalSchemePoint f) :=
  t2_iff_isClosed_diagonal.mpr (isClosed_analytic_diagonal f)

end GlobalSchemePoint

end ArithCoh.Archimedean
