import RequestProject.Archimedean.ThetaFamily.OrderedGraphAffineIdealTransport
import RequestProject.Archimedean.ThetaFamily.GraphSliceIdealPullback
import RequestProject.Archimedean.ThetaFamily.OriginalClosedIdealPullbackMap

/-!
# Local invertibility of the original ordered graph ideal pullback map

The only public endpoint proves IsIso of the literal restriction of
OriginalClosedIdealPullbackMap. A categorical cancellation argument consumes
the constructed graph-chart, graph-slice and point-chart inclusion laws and
the original map's inclusion square. The actual source and slice transports
are used at the same constructor origins as their inclusion proofs.

The endpoint is proof-valued with its proposition inferred from that exact
map application. No local ideal comparison or inclusion normalization is an
input. The expanded local-iso equality wrappers remain deferred drafts and
are not required by the whole-fibre cover argument.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean.OrderedFamily
open ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart

/-- Map an already proved inclusion square through a functor and its
chosen unit identification, before substituting actual scheme modules. -/
private theorem mappedInclusionTriangle
    {D E : Type*} [Category D] [Category E]
    (F : D ⥤ E) {M N L : D} {L' : E}
    (a : M ⟶ N) (i : M ⟶ L) (k : N ⟶ L)
    (h : a ≫ k = i) (v : F.obj L ⟶ L') :
    F.map a ≫ (F.map k ≫ v) = F.map i ≫ v := by
  rw [← Category.assoc, ← Functor.map_comp, h]

/-- Consumer-specific cancellation: the output remembers only the original
map, not an explicitly restated equality with a composite chart iso. -/
private theorem isIsoOfChartInclusionTriangles
    {D : Type*} [Category D] {M N P Q L : D}
    (a : M ⟶ N) (e : M ≅ P) (r : P ≅ Q) (z : N ≅ Q)
    (iM : M ⟶ L) (iP : P ⟶ L) (iN : N ⟶ L) (k : Q ⟶ L) [Mono k]
    (he : e.hom ≫ iP = iM) (hr : r.hom ≫ k = iP)
    (hz : z.hom ≫ k = iN) (ha : a ≫ iN = iM) : IsIso a := by
  have h : a ≫ z.hom = e.hom ≫ r.hom := by
    apply (cancel_mono k).1
    calc
      (a ≫ z.hom) ≫ k = a ≫ iN := by rw [Category.assoc, hz]
      _ = iM := ha
      _ = e.hom ≫ iP := he.symm
      _ = (e.hom ≫ r.hom) ≫ k := by rw [Category.assoc, hr]
  have hn : a = (e ≪≫ r ≪≫ z.symm).hom := by
    apply (cancel_mono z.hom).1
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id, Category.comp_id] using h
  rw [hn]
  infer_instance

variable {K : Type} [Field K] [NumberField K]
    {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
    {n : ℕ} {i : Fin n}
    {b : Spec (CommRingCat.of ℂ) ⟶ (orderedParameters C σ n).left}
    (d : Data C σ n i b)
    (hb : b ≫ (orderedParameters C σ n).hom = 𝟙 _)

local notation "X" => complexFibre C σ
local notation "B" => CategoryTheory.Comma.left (orderedParameters C σ n)
local notation "f" => complexFibreMap C σ
local notation "β" => CategoryTheory.Comma.hom (orderedParameters C σ n)
local notation "A" => CommRingCat.carrier (CategoryTheory.Functor.obj
  (AlgebraicGeometry.PresheafedSpace.presheaf
    (AlgebraicGeometry.SheafedSpace.toPresheafedSpace
      (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace
        (AlgebraicGeometry.Scheme.toLocallyRingedSpace X))))
  (Opposite.op (Data.curveOpen d)))
local notation "R" => CommRingCat.carrier (CategoryTheory.Functor.obj
  (AlgebraicGeometry.PresheafedSpace.presheaf
    (AlgebraicGeometry.SheafedSpace.toPresheafedSpace
      (AlgebraicGeometry.LocallyRingedSpace.toSheafedSpace
        (AlgebraicGeometry.Scheme.toLocallyRingedSpace B))))
  (Opposite.op (Data.parameterOpen d)))
local notation "u" => IsAffineOpen.fromSpec (Data.curveAffine d)
local notation "t" => tensorToOrderedTotal d
local notation "j" => orderedFibreMap C σ n b hb
local notation "q" => Subtype.val (orderedFibrePoint C σ n b hb i)
local notation "s" => graphOver (complexFibreMap C σ)
  (orderedParameterPoint C σ n i) (orderedParameterPoint_over C σ n i)

attribute [local instance] idealCurveSectionAlgebra idealParameterSectionAlgebra

/-- Local invertibility of the literal restriction of the original global
ideal map. All comparison and inclusion laws are constructed internally. -/
def orderedIdealPullback_restrict_isIso :=
  isIsoOfChartInclusionTriangles
    ((Scheme.Modules.restrictFunctor u).map
      (originalClosedIdealPullbackMap q b j s (orderedFibrePoint_graph C σ n b hb i)))
    (fiveFactorChartSourceIso u j (sliceSpec d hb) t
      (sliceSpec_toOrderedTotal d hb).symm (graphChartIdealIso d))
    (GraphSlice.graphSliceIdealPullbackIso
      (coordinateSectionAlgHom d) (parameterSectionAlgHom d hb))
    (pointChartIdealIso d hb)
    ((Scheme.Modules.restrictFunctor u).map
      (originalPulledInclusion j (s).ker.toModulesι) ≫
        (Scheme.Modules.restrictUnitIso u).hom)
    (originalPulledInclusion (sliceSpec d hb) (graphSpec d).ker.toModulesι)
    ((Scheme.Modules.restrictFunctor u).map (q).ker.toModulesι ≫
      (Scheme.Modules.restrictUnitIso u).hom)
    (pointSpec d hb).ker.toModulesι
    (fiveFactorChartSourceIso_inclusion u j (sliceSpec d hb) t
      (sliceSpec_toOrderedTotal d hb).symm
      (s).ker.toModulesι (graphSpec d).ker.toModulesι
      (graphChartIdealIso d) (graphChartIdealIso_inclusion d))
    (GraphSlice.graphSliceIdealPullbackIso_inclusion
      (coordinateSectionAlgHom d) (parameterSectionAlgHom d hb))
    (pointChartIdealIso_inclusion d hb)
    (mappedInclusionTriangle (Scheme.Modules.restrictFunctor u)
      (originalClosedIdealPullbackMap q b j s (orderedFibrePoint_graph C σ n b hb i))
      (originalPulledInclusion j (s).ker.toModulesι) (q).ker.toModulesι
      (originalClosedIdealPullbackMap_inclusion q b j s
        (orderedFibrePoint_graph C σ n b hb i))
      (Scheme.Modules.restrictUnitIso u).hom)

end ArithCoh.Archimedean.ThetaFamily.OrderedGraphAffineChart
