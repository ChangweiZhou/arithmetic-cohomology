import TemperedFundamentalGroups.Andre.Transport

/-!
Actual maps between W-model presentations are surjective on models and on special fibres.
The proof uses the original finite-etale level map, not an assumed endpoint path.
This file is a draft until the serialized checker records a successful check.
-/

universe u

open CategoryTheory AlgebraicGeometry Set TopologicalSpace

namespace Iut.SourceFaithful.LocalTemperedLevelSurjectivity

noncomputable section

open TemperedFundamentalGroups TemperedFundamentalGroups.TempObj

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R] {x : R}
  {X Y : TempObj O R A} (P : Pres x X) (Q : Pres x Y)

/-- The level map of an actual morphism of W-presentations is injective. -/
theorem levelMap_injective (m : P.U ⟶ Q.U) : Function.Injective m.φ.f := by
  haveI : IsDomain P.U.Lv.L.B := P.D.isDomain
  haveI : IsDomain Q.U.Lv.L.B := Q.D.isDomain
  haveI : Algebra.Etale R P.U.Lv.L.B := P.Lv.L.etale
  haveI : Algebra.Etale R Q.U.Lv.L.B := Q.Lv.L.etale
  haveI : Module.Finite R Q.U.Lv.L.B := Q.Lv.L.finite
  exact injective_of_flat_finite m.φ.f

/-- Dominance is inherited from the original generic finite-etale map and the target's
scheme-theoretically dominant generic chart. -/
theorem modelMap_dominant (m : P.U ⟶ Q.U) : IsDominant m.ψ := by
  haveI : IsSchemeTheoreticallyDominant Q.U.Lv.j := Q.dom
  haveI : QuasiCompact (Q.U.Lv.j ≫ Q.U.Lv.c.toSpec) := by
    rw [Q.U.Lv.j_toSpec]
    infer_instance
  haveI : QuasiCompact Q.U.Lv.j := QuasiCompact.of_comp Q.U.Lv.j Q.U.Lv.c.toSpec
  haveI : IsDominant Q.U.Lv.j := inferInstance
  have hring : (m.φ.f : Q.U.Lv.L.B →+* P.U.Lv.L.B) = m.φ.f.toRingHom := by
    exact RingHom.ext (fun _ => rfl)
  have hker : RingHom.ker m.φ.f.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot m.φ.f.toRingHom).1
      (fun _ _ h => levelMap_injective P Q m h)
  haveI : IsDominant (Spec.map (CommRingCat.ofHom m.φ.f.toRingHom)) := by
    rw [isDominant_iff]
    change DenseRange (PrimeSpectrum.comap m.φ.f.toRingHom)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical, hker]
    exact bot_le
  haveI : IsDominant (P.U.Lv.j ≫ m.ψ) := by
    rw [m.j_ψ, hring]
    infer_instance
  exact IsDominant.of_comp P.U.Lv.j m.ψ

/-- Properness of the original models upgrades dominance to surjectivity. -/
theorem modelMap_surjective (m : P.U ⟶ Q.U) : Function.Surjective m.ψ := by
  haveI : IsDominant m.ψ := modelMap_dominant P Q m
  haveI : UniversallyClosed (m.ψ ≫ Q.U.Lv.c.toSpec) := by
    rw [m.ψ_toSpec]
    infer_instance
  haveI : UniversallyClosed m.ψ :=
    UniversallyClosed.of_comp_of_isSeparated m.ψ Q.U.Lv.c.toSpec
  exact m.ψ.surjective

/-- The same actual model map is surjective on its original special fibres. -/
theorem specialFibreMap_surjective [IsLocalRing O] (m : P.U ⟶ Q.U) :
    Function.Surjective (Pres.sfm P Q m) := by
  change Function.Surjective (specialFibreMap m.ψ m.ψ_toSpec)
  intro z
  obtain ⟨u, hu⟩ := modelMap_surjective P Q m z.1
  have hu' : u ∈ specialFibre P.U.Lv.c.toSpec := by
    have hbase : P.U.Lv.c.toSpec u = Q.U.Lv.c.toSpec (m.ψ u) := by
      rw [← Scheme.Hom.comp_apply, m.ψ_toSpec]
    exact (mem_specialFibre _ _).2
      (hbase.trans (hu ▸ (mem_specialFibre _ _).1 z.2))
  exact ⟨⟨u, hu'⟩, Subtype.ext hu⟩

/-- Positivity of the target special fibre excludes point components. This is an elementary
connected-curve consequence; it is not a proof of positivity for every W-model. -/
theorem noPointComponents_of_nontrivial [Nontrivial Q.Lv.Z] : Q.NoPt := by
  intro j z hj
  have hwhole := curveConfig_eq_univ_of_singleton Q.hdim hj
  obtain ⟨a, b, hab⟩ := exists_pair_ne Q.Lv.Z
  have hall : ∀ w : Q.Lv.Z, w = z := by
    intro w
    have hw : w ∈ (Set.univ : Set Q.Lv.Z) := trivial
    rw [hwhole] at hw
    exact hw
  exact hab ((hall a).trans (hall b).symm)

/-- A generic point of any positive-dimensional target component lifts to a noncontracted
source component. All dominance and surjectivity inputs are proved above. The remaining
`Nontrivial Q.Lv.Z` premise is stated explicitly for the separate W-model positivity step. -/
theorem exists_noncontracted_component [IsLocalRing O] [Nontrivial Q.Lv.Z]
    (m : P.U ⟶ Q.U) :
    ∃ i : irreducibleComponents P.Lv.Z,
      ¬ CurveConfig.Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) i := by
  let j := (curveConfig Q.Lv.Z Q.hdim).comp Q.z₀
  let q := (curveConfig Q.Lv.Z Q.hdim).η j
  obtain ⟨w, hw⟩ := specialFibreMap_surjective P Q m q
  let i := (curveConfig P.Lv.Z P.hdim).comp w
  refine ⟨i, ?_⟩
  rintro ⟨z, hz⟩
  have hq : q ∈ Pres.sfm P Q m '' (curveConfig P.Lv.Z P.hdim).C i :=
    ⟨w, (curveConfig P.Lv.Z P.hdim).mem_comp w, hw⟩
  rw [hz] at hq
  have hzq : z = q := hq.symm
  subst z
  have hclosed : IsClosed ({q} : Set Q.Lv.Z) := by
    rw [← hz]
    exact isClosedMap_specialFibreMap m _ ((curveConfig P.Lv.Z P.hdim).isClosed_C i)
  have hgen : closure {q} = (curveConfig Q.Lv.Z Q.hdim).C j := by
    change closure {j.2.1.genericPoint} = j.1
    exact j.2.1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents j.1 j.2)
  have hpoint : (curveConfig Q.Lv.Z Q.hdim).C j = {q} :=
    hgen.symm.trans hclosed.closure_eq
  exact noPointComponents_of_nontrivial Q j q hpoint

end

end Iut.SourceFaithful.LocalTemperedLevelSurjectivity

#print axioms Iut.SourceFaithful.LocalTemperedLevelSurjectivity.levelMap_injective
#print axioms Iut.SourceFaithful.LocalTemperedLevelSurjectivity.modelMap_dominant
#print axioms Iut.SourceFaithful.LocalTemperedLevelSurjectivity.modelMap_surjective
#print axioms Iut.SourceFaithful.LocalTemperedLevelSurjectivity.specialFibreMap_surjective
#print axioms Iut.SourceFaithful.LocalTemperedLevelSurjectivity.noPointComponents_of_nontrivial
#print axioms Iut.SourceFaithful.LocalTemperedLevelSurjectivity.exists_noncontracted_component
