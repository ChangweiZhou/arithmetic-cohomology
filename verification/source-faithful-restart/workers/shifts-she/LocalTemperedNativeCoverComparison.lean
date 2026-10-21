import Iut.Anabelian.Genuine.Orbifold
import TemperedFundamentalGroups.Tempered.BaseChangeEtale

/-!
# The actual same-closure cover map and the Galois comparison

The source is the existing `GaloisData` scheme (its actual quotient group is
subsingleton). Its actual fixing subgroup is included in the target's fixing
subgroup. The map of rings is the literal `CoordRing.algOfLE` inclusion, not a
new presentation. On every finite-etale cover both induced actions are proved
to be postcomposition by the SAME ambient automorphism. No desired naturality
square, tempered path, or covering-point stabilizer is an input.

This file is an unverified draft until its own scoped check is accepted. The
separate geometric task is to instantiate this map at the original doubled
cover, prove the original ring extension etale, and bind its rational branch.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups

namespace Iut.SourceFaithful.LocalTemperedNativeCoverComparison

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
variable (D D' : GaloisData k t) [Subsingleton D'.A]

/-- Triviality of the ORIGINAL source atlas quotient makes its H equal to HL.
No subgroup equality is assumed. -/
theorem source_H_le_HL : D'.H ≤ D'.HL := by
  intro sigma hsigma
  let s : D'.H := ⟨sigma, hsigma⟩
  have h : (s : D'.A) = 1 := Subsingleton.elim _ _
  have hm : s ∈ D'.HL.subgroupOf D'.H := (QuotientGroup.eq_one_iff s).mp h
  exact hm

variable (hHL : D'.HL ≤ D.HL)
include hHL

/-- Inclusion of the actual fixed fields, with its original orientation. -/
theorem fixedField_le : D.L ≤ D'.L :=
  IntermediateField.fixedField_antitone hHL

/-- The scalar map is the original integral-closure ring inclusion. -/
abbrev inclusionAlgebra : Algebra D.R D'.R :=
  CoordRing.algOfLE (fixedField_le D D' hHL)

def inclusionOrbMap :
    letI := inclusionAlgebra D D' hHL
    OrbMap D.R D.A D'.R D'.A := by
  letI := inclusionAlgebra D D' hHL
  refine { α := 1, map_smul := ?_, injective := ?_ }
  · intro a r
    have ha : a = 1 := Subsingleton.elim _ _
    subst a
    simp
  · exact ringMap_injective t (fixedField_le D D' hHL)

abbrev inclusionTower :
    letI := inclusionAlgebra D D' hHL
    IsScalarTower k D.R D'.R := by
  letI := inclusionAlgebra D D' hHL
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

abbrev inclusionAmbientTower :
    letI := inclusionAlgebra D D' hHL
    IsScalarTower D.R D'.R Ω := by
  letI := inclusionAlgebra D D' hHL
  exact IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The actual etale functorial map, on the SAME cover category and point. -/
def etaleInclusion : etalePi1 D'.R D'.A Ω →* etalePi1 D.R D.A Ω := by
  letI := inclusionAlgebra D D' hHL
  letI := inclusionTower D D' hHL
  letI := inclusionAmbientTower D D' hHL
  exact etalePi1Map (inclusionOrbMap D D' hHL) Ω

/-- Source group elements lie in the target group by PROVED atlas triviality. -/
theorem ambientGroup_le : D'.H ≤ D.H :=
  ((source_H_le_HL D').trans hHL).trans D.le

/-- The same inertia elements survive the original ring inclusion. -/
theorem inertiaSet_subset : D'.S ⊆ D.S :=
  fun _ hsigma => ⟨hHL hsigma.1, hsigma.2⟩

/-- On every actual finite-etale cover, base change commutes with the actual
ambient automorphism action. -/
theorem etaleInclusion_toEtalePi1 (sigma : D'.H) :
    etaleInclusion D D' hHL (D'.toEtalePi1 sigma) =
      D.toEtalePi1 (Subgroup.inclusion (ambientGroup_le D D' hHL) sigma) := by
  letI := inclusionAlgebra D D' hHL
  letI := inclusionTower D D' hHL
  letI := inclusionAmbientTower D D' hHL
  let mu := inclusionOrbMap D D' hHL
  have hsigma : (sigma : Ω ≃ₐ[K₀ k t] Ω) ∈ D'.HL :=
    source_H_le_HL D' sigma.property
  apply FibreAut.ext
  intro X f
  apply AlgHom.ext
  intro b
  change (X.level.bcRes mu (D'.fibreSmul sigma (EquivEtaleBC.bcEt mu X)
      (X.level.bcExt mu f))) b =
    D.fibreSmul (Subgroup.inclusion (ambientGroup_le D D' hHL) sigma) X f b
  have hsource := D'.fibreSmul_of_mem (σ := sigma) hsigma (EquivEtaleBC.bcEt mu X)
    (X.level.bcExt mu f) (X.level.bcι mu b)
  have htarget := D.fibreSmul_of_mem
    (σ := Subgroup.inclusion (ambientGroup_le D D' hHL) sigma)
    (show (sigma : Ω ≃ₐ[K₀ k t] Ω) ∈ D.HL from hHL hsigma) X f b
  have hrestriction := congrArg (fun z : X.level.B →ₐ[D.R] Ω => z b)
    (FiniteLevel.bcRes_bcExt mu X.level f)
  exact hsource.trans ((congrArg (sigma : Ω → Ω) hrestriction).trans htarget.symm)

variable [CharZero k] [IsGalois (K₀ k t) Ω]

/-- The Galois comparison is natural for this ACTUAL ring map. The equality
is derived from the preceding coverwise computation, not assumed. -/
theorem etaleInclusion_comparison (gamma : etalePi1 D'.R D'.A Ω) :
    D.equivPi1 (etaleInclusion D D' hHL gamma) =
      GaloisPi1.pi1Map D'.isClosed_H D.isClosed_H
        (ambientGroup_le D D' hHL) (inertiaSet_subset D D' hHL)
        (D'.equivPi1 gamma) := by
  obtain ⟨q, rfl⟩ := D'.equivPi1.symm.surjective gamma
  obtain ⟨sigma, rfl⟩ := QuotientGroup.mk_surjective q
  rw [D'.equivPi1.apply_symm_apply, GaloisPi1.pi1Map_mk]
  apply D.equivPi1.symm.injective
  rw [D.equivPi1.symm_apply_apply]
  change etaleInclusion D D' hHL (D'.toEtalePi1 sigma) =
    D.toEtalePi1 (Subgroup.inclusion (ambientGroup_le D D' hHL) sigma)
  exact etaleInclusion_toEtalePi1 D D' hHL sigma

end Iut.SourceFaithful.LocalTemperedNativeCoverComparison

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverComparison.source_H_le_HL
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverComparison.etaleInclusion_toEtalePi1
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverComparison.etaleInclusion_comparison
