import TemperedFundamentalGroups.Andre.WCentre
import LocalTemperedDistinctValuations

/-!
Positivity of the original special fibre, using the actual transcendental x-line of a
W-model and the proved uniqueness of a valuation centred at a generic component point.
No rank-one norm on a geometric endpoint and no endpoint path is used.
This file remains a draft until the serialized checker accepts it.
-/

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Set TopologicalSpace
open TemperedFundamentalGroups TemperedFundamentalGroups.ValuativeCentre

namespace Iut.SourceFaithful.LocalTemperedLevelPositivity

noncomputable section

variable {K : Type u} [Field K] {O : ValuationSubring K}
  [IsDiscreteValuationRing O]
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R] {x : R} {X : TempObj O R A} (P : Pres x X)

/-- Any valuation of the actual function field extending the W-model's base DVR has a
centre on the ORIGINAL special fibre; properness and localness give this directly. -/
theorem exists_special_centre (W : ValuationSubring P.D.L₁)
    (hW : W.comap (algebraMap P.D.K' P.D.L₁) = P.D.O') :
    ∃ z : P.Lv.Z, IsCentre (P.Lv.gen P.D.L₁) W z.1 := by
  letI := P.D.algKL
  haveI := P.D.isScalarTower_K
  let a : O →+* W :=
    (_root_.SemistableReduction.toVal hW).comp
      (_root_.SemistableReduction.toVal P.D.hO')
  haveI : IsLocalHom a := inferInstance
  have hgen : P.Lv.gen P.D.L₁ ≫ P.Lv.c.toSpec =
      genMap W ≫ Spec.map (CommRingCat.ofHom a) := by
    rw [Level.gen, Category.assoc, P.Lv.j_toSpec, genMap,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext o
    change algebraMap K P.D.L₁ (o : K) =
      algebraMap P.D.K' P.D.L₁ (algebraMap K P.D.K' (o : K))
    exact IsScalarTower.algebraMap_apply K P.D.K' P.D.L₁ (o : K)
  obtain ⟨l, hl, hlbase⟩ :=
    exists_lift P.Lv.c.toSpec (P.Lv.gen P.D.L₁) W (CommRingCat.ofHom a) hgen
  have hz : P.Lv.c.toSpec (l (closedPoint W)) = closedPoint O := by
    rw [← Scheme.Hom.comp_apply, hlbase]
    exact IsLocalRing.comap_closedPoint a
  exact ⟨⟨l (closedPoint W), (mem_specialFibre _ _).2 hz⟩, l, hl, rfl⟩

/-- If the original special fibre were a point, the existing component-generic
centre-determines theorem would force all these valuation extensions to coincide. -/
theorem valuation_extensions_unique_of_special_subsingleton [Subsingleton P.Lv.Z]
    (W₀ W₁ : ValuationSubring P.D.L₁)
    (h₀ : W₀.comap (algebraMap P.D.K' P.D.L₁) = P.D.O')
    (h₁ : W₁.comap (algebraMap P.D.K' P.D.L₁) = P.D.O') : W₀ = W₁ := by
  let j := (curveConfig P.Lv.Z P.hdim).comp P.z₀
  let z : P.Lv.Z := (curveConfig P.Lv.Z P.hdim).η j
  have hz : closure {z} ∈ irreducibleComponents P.Lv.Z := by
    change closure {j.2.1.genericPoint} ∈ irreducibleComponents P.Lv.Z
    rw [j.2.1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents j.1 j.2)]
    exact j.2
  obtain ⟨z₀, hz₀⟩ := exists_special_centre P W₀ h₀
  obtain ⟨z₁, hz₁⟩ := exists_special_centre P W₁ h₁
  have he₀ : z₀ = z := Subsingleton.elim _ _
  have he₁ : z₁ = z := Subsingleton.elim _ _
  have hc₀ : IsCentre (P.Lv.gen P.D.L₁) W₀ z.1 := he₀ ▸ hz₀
  have hc₁ : IsCentre (P.Lv.gen P.D.L₁) W₁ z.1 := he₁ ▸ hz₁
  exact P.D.centreDetermines P.D.L₁ z hz W₀ W₁ hc₀ hc₁

/-- The actual W-model special fibre has at least two points. The contradiction is detected
by distinct Gauss valuation rings on its genuine transcendental x-line, extended to its
genuine function field; no positivity or retained-component premise is assumed. -/
theorem specialFibre_nontrivial : Nontrivial P.Lv.Z := by
  classical
  by_contra h
  haveI : Subsingleton P.Lv.Z := not_nontrivial_iff_subsingleton.1 h
  obtain ⟨hx, ι, _, _, a, b, hW⟩ := P.D.wmodel.isWModel
  letI := TemperedFundamentalGroups.SemistableReduction.xLineAlgebra P.D.L₁ hx
  haveI : IsScalarTower P.D.K' (RatFunc P.D.K') P.D.L₁ :=
    IsScalarTower.of_algebraMap_eq fun k => by
      change algebraMap P.D.K' P.D.L₁ k =
        RatFunc.liftAlgHom _ _ (algebraMap P.D.K' (RatFunc P.D.K') k)
      rw [AlgHom.commutes]
  let φ : RatFunc P.D.K' →ₐ[P.D.K'] P.D.L₁ :=
    IsScalarTower.toAlgHom P.D.K' (RatFunc P.D.K') P.D.L₁
  have hϖ₀ : (P.D.ϖ' : P.D.K') ≠ 0 :=
    fun h => P.D.hϖ'.ne_zero (Subtype.ext h)
  have hϖ₁ : P.D.O'.valuation (P.D.ϖ' : P.D.K') < 1 :=
    (ValuationSubring.valuation_lt_one_iff P.D.O' P.D.ϖ').1 P.D.hϖ'.not_isUnit
  obtain ⟨W₀, W₁, h₀, h₁, hne⟩ :=
    LocalTemperedDistinctValuations.exists_distinct_extensions P.D.O' φ
      (P.D.ϖ' : P.D.K') hϖ₀ hϖ₁
  exact hne (valuation_extensions_unique_of_special_subsingleton P W₀ W₁ h₀ h₁)

end

end Iut.SourceFaithful.LocalTemperedLevelPositivity

#print axioms Iut.SourceFaithful.LocalTemperedLevelPositivity.exists_special_centre
#print axioms Iut.SourceFaithful.LocalTemperedLevelPositivity.valuation_extensions_unique_of_special_subsingleton
#print axioms Iut.SourceFaithful.LocalTemperedLevelPositivity.specialFibre_nontrivial
