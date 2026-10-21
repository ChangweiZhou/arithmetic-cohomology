import LocalTemperedLevelSurjectivity
import LocalTemperedLevelPositivity

/-!
Actual retained-component existence (G1) for morphisms between the original W-model
presentations. Positivity is derived from the original W-data; no G1, endpoint path, or
surjectivity premise is carried as a field. Pending the serialized compiler check.
-/

universe u

open CategoryTheory AlgebraicGeometry Set TopologicalSpace
open TemperedFundamentalGroups TemperedFundamentalGroups.CurveConfig

namespace Iut.SourceFaithful.LocalTemperedLevelG1

noncomputable section

variable {K : Type u} [Field K] {O : ValuationSubring K}
  [IsDiscreteValuationRing O]
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A]
  [MulSemiringAction A R] {x : R}
  {X Y : TempObj O R A} (P : Pres x X) (Q : Pres x Y)

/-- No component of an original W-presentation is a point. -/
theorem noPointComponents : P.NoPt := by
  haveI : Nontrivial P.Lv.Z := LocalTemperedLevelPositivity.specialFibre_nontrivial P
  exact LocalTemperedLevelSurjectivity.noPointComponents_of_nontrivial P

/-- Every actual refinement of W-presentations retains a special-fibre component. -/
theorem exists_noncontracted_component (m : P.U ⟶ Q.U) :
    ∃ i : irreducibleComponents P.Lv.Z,
      ¬ Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) i := by
  haveI : Nontrivial Q.Lv.Z := LocalTemperedLevelPositivity.specialFibre_nontrivial Q
  exact LocalTemperedLevelSurjectivity.exists_noncontracted_component P Q m

/-- A component vertex above any original special-fibre component. This is the direct
universal-cover lifting argument, with no arithmetic or endpoint comparison input. -/
theorem exists_component_tree (i : irreducibleComponents P.Lv.Z) :
    ∃ t : (curveConfig P.Lv.Z P.hdim).Tree (universalCovering.root P.hdim P.z₀),
      t.1.head? = some (.inl i) := by
  haveI : Nonempty P.E := ⟨universalCovering.base P.hdim P.z₀⟩
  obtain ⟨e, he⟩ := (universalCovering.isUniversalCovering.{u, u, u} P.hdim
    P.z₀).isCoveringMap.surjective_of_connectedSpace
      ((curveConfig P.Lv.Z P.hdim).η i)
  have he' : e.1.1 = (curveConfig P.Lv.Z P.hdim).η i := he
  have hS := curveConfig_η_notMem_S P.hdim i
  rcases e.1.2.2.head_cases with ⟨j, hj⟩ | ⟨s, _, hs⟩
  · have hm := Cover.mem_piece_inl hj
    rw [he'] at hm
    have hji : j = i := ((curveConfig P.Lv.Z P.hdim).eq_of_notMem_S
      ((curveConfig P.Lv.Z P.hdim).η_mem i) hm.1 hS).symm
    exact ⟨e.1.2, hji ▸ hj⟩
  · have h₁ := Cover.eq_of_inr hs
    have h₂ := mem_S_of_head hs
    rw [← h₁, he'] at h₂
    exact absurd h₂ hS

/-- G1 on the SAME actual model map in the tree form used by corrected-length finiteness
and nearest-retained-component arguments. -/
theorem exists_retained_tree (m : P.U ⟶ Q.U) :
    ∃ t : (curveConfig P.Lv.Z P.hdim).Tree (universalCovering.root P.hdim P.z₀),
      IsComp t ∧
        ¬ Contr (K := curveConfig P.Lv.Z P.hdim) (Pres.sfm P Q m) (lab t) := by
  obtain ⟨i, hi⟩ := exists_noncontracted_component P Q m
  obtain ⟨t, ht⟩ := exists_component_tree P i
  exact ⟨t, ⟨i, ht⟩, (lab_of ht).symm ▸ hi⟩

end

end Iut.SourceFaithful.LocalTemperedLevelG1

#print axioms Iut.SourceFaithful.LocalTemperedLevelG1.noPointComponents
#print axioms Iut.SourceFaithful.LocalTemperedLevelG1.exists_noncontracted_component
#print axioms Iut.SourceFaithful.LocalTemperedLevelG1.exists_component_tree
#print axioms Iut.SourceFaithful.LocalTemperedLevelG1.exists_retained_tree
