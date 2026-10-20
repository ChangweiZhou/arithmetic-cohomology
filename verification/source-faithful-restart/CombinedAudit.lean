import ActualGaloisUnits
import SourcePolymorphisms
import SourceCategoryIsomorphisms
import ActualLocalUnitSystem
import ActualLocalIsometries
import ActualArchimedeanUnits
import UnramifiedQuadraticCover
import QuadraticCoverCharts
import QuadraticCoverFibres
import ActualWeierstrassCover
import WeierstrassTwoTorsionNormalization
import ActualTwoTorsionCover
import ActualTateQuotientMaps
import ActualTateQuotientKernels
import ActualTateCurveMaps
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualGaloisUnits"

open Iut.SourceFaithful.ActualGaloisUnits

#print axioms norm_galois
#print axioms mem_torsion_iff_rootOfUnity
#print axioms unitsAction
#print axioms coe_units_smul
#print axioms torsion_stable
#print axioms quotientActionMap
#print axioms quotientAction
#print axioms quotientMap_equivariant
#print axioms quotient_one_smul
#print axioms quotient_mul_smul
#print axioms extensionUnits
#print axioms extensionLattice
#print axioms invariantUnits
#print axioms invariantLattice
#print axioms quotientInvariants
#print axioms invariantLattice_le_quotientInvariants
#print axioms invariantUnits_eq_extensionUnits_fixedField
#print axioms invariantLattice_eq_extensionLattice_fixedField
#print axioms smul_mem_extensionUnits_iff
#print axioms image_extensionLattice
#print axioms fixes_extensionLattice

#eval IO.println "END_IUT_AUDIT_ActualGaloisUnits"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_SourcePolymorphisms"

/-! Axiom audit of every theorem in `SourcePolymorphisms.lean`. -/

open Iut.SourceFaithful.SourcePolymorphisms

#print axioms mem_comp
#print axioms mem_singleton
#print axioms mem_identity
#print axioms comp_assoc
#print axioms singleton_comp_singleton
#print axioms identity_comp
#print axioms comp_identity
#print axioms comp_mono
#print axioms mem_fullPolyIso_iff
#print axioms isPolyIso_iff_subset_full
#print axioms fullPolyIso_isPolyIso
#print axioms isPolyIso_comp
#print axioms fullPolyIso_comp_fullPolyIso
#print axioms fullPolyIso_comp_fullPolyIso_of_nonempty
#print axioms inverse_fullPolyIso
#print axioms fullPolyIso_comp_inverse
#print axioms inverse_comp_fullPolyIso
#print axioms automorphism_mem_full_loop
#print axioms full_loop_eq_identity_iff
#print axioms full_loop_ne_identity_of_nonidentity

#eval IO.println "END_IUT_AUDIT_SourcePolymorphisms"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_SourceCategoryIsomorphisms"

open Iut.SourceFaithful.SourceCategoryIsomorphisms

#print axioms Equivalent
#print axioms equivalent_refl
#print axioms equivalent_symm
#print axioms equivalent_trans
#print axioms equivalenceSetoid
#print axioms CategoryIso
#print axioms classOf
#print axioms classOf_eq_iff
#print axioms equivalent_comp
#print axioms comp
#print axioms comp_classOf
#print axioms identity
#print axioms equivalent_inverse
#print axioms inverse
#print axioms inverse_classOf
#print axioms comp_assoc
#print axioms identity_comp
#print axioms comp_identity
#print axioms comp_inverse
#print axioms inverse_comp
#print axioms inverse_inverse
#print axioms inverse_identity
#print axioms inverse_comp_eq
#print axioms classOf_eq_of_functor_eq
#print axioms classOf_eq_of_natIso
#print axioms CategoryObject
#print axioms categoryObjectGroupoid
#print axioms fullCategoryPolyIso
#print axioms fullCategoryPolyIso_eq_univ
#print axioms classOf_mem_fullCategoryPolyIso

#eval IO.println "END_IUT_AUDIT_SourceCategoryIsomorphisms"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualLocalUnitSystem"

#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.FiniteExtension
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.StageUnits
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.StageQuotient
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.stageQuotientMap
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.unitEmbedding
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.unitEmbedding_injective
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.unitEmbedding_continuous
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotientEmbedding
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotientEmbedding_mk
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.torsion_comap_embedding
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotientEmbedding_injective
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotientEmbedding_range
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.unitTransition
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.unitTransition_continuous
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.transition
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.transition_continuous
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotientEmbedding_transition
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.transition_refl
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.transition_comp
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.transition_injective
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.exists_common_stage
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.units_covered
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotient_covered
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.ext_of_stages
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.galois_continuous
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.units_galois_continuous
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.galoisStage
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.unitGalois
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.unitGalois_continuous
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotientGalois
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotientGalois_continuous
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.quotientEmbedding_galois
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.UnitShell
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.shellToStage
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.shellToStage_continuous
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.shellToStage_surjective
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.stageUnits_compact
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.stageQuotient_compact
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.openFixedStage
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.openFixedStage_range
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.stage_fixingSubgroup_open
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.stage_fixedField
#print axioms Iut.SourceFaithful.ActualLocalUnitSystem.stage_range_eq_invariantLattice

#eval IO.println "END_IUT_AUDIT_ActualLocalUnitSystem"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualLocalIsometries"

#print axioms Iut.SourceFaithful.ActualLocalIsometries.IndContinuous
#print axioms Iut.SourceFaithful.ActualLocalIsometries.indContinuous_id
#print axioms Iut.SourceFaithful.ActualLocalIsometries.indContinuous_comp
#print axioms Iut.SourceFaithful.ActualLocalIsometries.indContinuous_galois
#print axioms Iut.SourceFaithful.ActualLocalIsometries.GaloisEquivariant
#print axioms Iut.SourceFaithful.ActualLocalIsometries.PreservesUnitLattices
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ismSubgroup
#print axioms Iut.SourceFaithful.ActualLocalIsometries.IsmGroup
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ism_indContinuous
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ism_inverse_indContinuous
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ism_galoisEquivariant
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ism_preservesUnitLattices
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ismAction
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ism_smul_galois
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ism_smul_mem_lattice_iff
#print axioms Iut.SourceFaithful.ActualLocalIsometries.ismAction_faithful
#print axioms Iut.SourceFaithful.ActualLocalIsometries.latticeRestriction
#print axioms Iut.SourceFaithful.ActualLocalIsometries.latticeRestrictions_faithful
#print axioms Iut.SourceFaithful.ActualLocalIsometries.same_lattice_images_iff
#print axioms Iut.SourceFaithful.ActualLocalIsometries.stageFactorizations_compatible

#eval IO.println "END_IUT_AUDIT_ActualLocalIsometries"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualArchimedeanUnits"

#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.torsionN
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.mem_torsionN
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.level
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.level_pos
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.level_dvd
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.levels_cofinal
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.torsionN_mono
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.torsionN_closed
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.Stage
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.stage_compact
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.stage_hausdorff
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.projection
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.projection_continuous
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.projection_surjective
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.projection_kernel
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.transition
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.transition_projection
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.transition_continuous
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.transition_surjective
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.transition_refl
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.transition_comp
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.inversion
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.inversion_apply
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.inversion_involutive
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.stageInversion
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.projection_inversion
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.transition_inversion
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.inverseProjection
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.inverseProjection_continuous
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.inverseProjection_surjective
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.inverseProjection_kernel
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.transition_inverseProjection
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.projectionOrbit
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.mem_projectionOrbit
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.inverseProjection_inversion
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.torsionNToComplexRoots
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.torsionNToComplexRoots_injective
#print axioms Iut.SourceFaithful.ActualArchimedeanUnits.torsionN_finite

#eval IO.println "END_IUT_AUDIT_ActualArchimedeanUnits"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_UnramifiedQuadraticCover"

#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.relations
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.Cover
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.s
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.t
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.s_sq
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.t_sq
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.s_mul_t
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.hom_ext
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.lift
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.lift_s
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.lift_t
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.integral_s
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.integral_t
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.adjoin_generators
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.finite
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.swap
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.swap_s
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.swap_t
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.involution
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.involution_s
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.involution_t
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.involution_involution

#eval IO.println "END_IUT_AUDIT_UnramifiedQuadraticCover"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_QuadraticCoverCharts"

#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.hom_ext_of_unit_s
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.hom_ext_of_unit_t
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chart
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chart_root_sq
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chart_root_unit
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chartRootUnit
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chartRootUnit_val
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.toChart
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.toChart_s
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.AwayF
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.AwayG
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.away_s_unit
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.away_t_unit
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.awayToChart
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.awayToChart_map
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chartToAway
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chartToAway_root
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.equivAwayF
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.awayF_etale
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.toChartG
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.toChartG_t
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.awayGToChart
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.awayGToChart_map
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chartGToAway
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.chartGToAway_root
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.equivAwayG
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.awayG_etale
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.etale

#eval IO.println "END_IUT_AUDIT_QuadraticCoverCharts"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_QuadraticCoverFibres"

#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.fibre_s_sq
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.fibre_t_sq
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.base_nonzero
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.fibre_nonzero
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.fibre_eq_or_involution
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.fibre_involution_ne
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.fibreOfRoot
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.fibre_nonempty
#print axioms Iut.SourceFaithful.UnramifiedQuadraticCover.fibre_exactly_two

#eval IO.println "END_IUT_AUDIT_QuadraticCoverFibres"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualWeierstrassCover"

#print axioms Iut.SourceFaithful.ActualWeierstrassCover.Base
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.x
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.y
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.cofactor
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.coordinate_equation
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.curve_relation
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.charts_cover
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.Cover
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.finite
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.etale
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.s
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.t
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.s_sq
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.s_mul_t
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.quartic_equation
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.involution
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.involution_s
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.involution_t
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.origin_nonsingular
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.origin
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.origin_x
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.origin_y
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.origin_cofactor
#print axioms Iut.SourceFaithful.ActualWeierstrassCover.origin_in_second_chart

#eval IO.println "END_IUT_AUDIT_ActualWeierstrassCover"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_WeierstrassTwoTorsionNormalization"

#print axioms Iut.SourceFaithful.WeierstrassTwoTorsionNormalization.change
#print axioms Iut.SourceFaithful.WeierstrassTwoTorsionNormalization.normalized
#print axioms Iut.SourceFaithful.WeierstrassTwoTorsionNormalization.a1
#print axioms Iut.SourceFaithful.WeierstrassTwoTorsionNormalization.a3
#print axioms Iut.SourceFaithful.WeierstrassTwoTorsionNormalization.a6
#print axioms Iut.SourceFaithful.WeierstrassTwoTorsionNormalization.a4_ne_zero
#print axioms Iut.SourceFaithful.WeierstrassTwoTorsionNormalization.point_neg
#print axioms Iut.SourceFaithful.WeierstrassTwoTorsionNormalization.normalized_cover_etale

#eval IO.println "END_IUT_AUDIT_WeierstrassTwoTorsionNormalization"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualTwoTorsionCover"

#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.Base
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.shiftedX
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.shiftedY
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.A
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.B
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.cofactor
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.normalized_a4
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.B_ne_zero
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.curve_relation
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.charts_cover
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.Cover
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.finite
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.etale
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.involution
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.geometric_fibre_exactly_two
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.selectedPoint
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.selectedPoint_shiftedX
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.selectedPoint_shiftedY
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.selectedPoint_cofactor
#print axioms Iut.SourceFaithful.ActualTwoTorsionCover.selectedPoint_in_second_chart

#eval IO.println "END_IUT_AUDIT_ActualTwoTorsionCover"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualTateQuotientMaps"

#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.root_power
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.source_powers_map
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.target_powers_le
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.covering
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dual
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.covering_mk
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dual_mk
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dual_covering
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.covering_dual
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.covering_continuous
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dual_continuous
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dual_surjective
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.root_notMem_target
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dualKernelPoint
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dualKernelPoint_ne_one
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dualKernelPoint_sq
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.dual_eq_one_iff
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.covering_surjective

#eval IO.println "END_IUT_AUDIT_ActualTateQuotientMaps"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualTateQuotientKernels"

#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.root_zpow_sq
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.negative_unit_sq
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.negativeClass
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.negative_unit_ne_one
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.negativeClass_ne_one
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.negativeClass_sq
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.covering_eq_one_iff
#print axioms Iut.SourceFaithful.ActualTateQuotientMaps.covering_fibre

#eval IO.println "END_IUT_AUDIT_ActualTateQuotientKernels"
end
section
#eval IO.println "BEGIN_IUT_AUDIT_ActualTateCurveMaps"

#print axioms Iut.SourceFaithful.ActualTateCurveMaps.Points
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.point
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.uniformization
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.uniformization_mk
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.uniformization_symm_point
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.covering
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.dual
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.covering_point
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.dual_point
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.dual_covering
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.covering_dual
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.dual_surjective
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.covering_surjective
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.selectedPoint
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.selectedPoint_ne_zero
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.selectedPoint_double
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.selectedPoint_neg
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.dual_eq_one_iff
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.selectedPoint_equation
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.selectedPoint_coordinates
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.Cover
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.finite
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.cover_etale
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.cover_geometric_fibre_exactly_two
#print axioms Iut.SourceFaithful.ActualTateCurveMaps.cover_selectedPoint_in_second_chart

#eval IO.println "END_IUT_AUDIT_ActualTateCurveMaps"
end
