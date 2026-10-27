import GateANativeThetaOriginalChartContraction

/-! SOURCE ONLY. Adjacent fine charts have identical contractions on their
ORIGINAL inversion overlap. Only interior j,j+1<N are compared. Graph sheets,
endpoints, line frames, gluing and the actual finite/native cover remain separate. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalContractionOverlap
open FormalSpectrum RestrictedLaurentSeries
open GateANativeThetaOriginalChartContraction GateANodePolynomialBackward
open GateALevelNodeMap GateACuspThetaLimit
universe u
variable (R : Type u) [CommRing R] [IsNoetherianRing R] (I : Ideal R) (q : R)

local instance overlapComplete : IsAdicComplete (RestrictedLaurentSeries.idealOfDefinition R I)
    (RestrictedLaurentSeries R I) :=
  (RestrictedLaurentSeries.isAdicRing R I I.fg_of_isNoetherianRing).toIsAdicComplete

private theorem node_hom_ext_overlap (Q : R)
    {F G : annulusAlgebra R I Q →+* RestrictedLaurentSeries R I}
    (hF : ∀ a : R, F (algebraMap R _ a)=algebraMap R _ a)
    (hG : ∀ a : R, G (algebraMap R _ a)=algebraMap R _ a)
    (hx : F (overlapX R I Q)=G (overlapX R I Q))
    (hy : F (overlapY R I Q)=G (overlapY R I Q)) : F=G := by
  apply Ideal.Quotient.ringHom_ext
  have hF' : ∀ a : R, (F.comp (Ideal.Quotient.mk _))
      (algebraMap R (annulusRing R I) a)=algebraMap R _ a := fun a => by
    rw [RingHom.comp_apply,← hF a];rfl
  have hG' : ∀ a : R, (G.comp (Ideal.Quotient.mk _))
      (algebraMap R (annulusRing R I) a)=algebraMap R _ a := fun a => by
    rw [RingHom.comp_apply,← hG a];rfl
  have cont : ∀ H : annulusRing R I →+* RestrictedLaurentSeries R I,
      (∀ a : R,H (algebraMap R _ a)=algebraMap R _ a) →
      ∀ m : ℕ, ∀ a : annulusRing R I,
      a ∈ (RestrictedPowerSeries.idealOfDefinition R I 2)^m →
      H a ∈ (RestrictedLaurentSeries.idealOfDefinition R I)^m := by
    intro H hH m a ha
    rw [RestrictedPowerSeries.idealOfDefinition_eq_map] at ha
    have hc : H.comp (algebraMap R (annulusRing R I)) =
        algebraMap R (RestrictedLaurentSeries R I) := RingHom.ext hH
    have hi : (I.map (algebraMap R (annulusRing R I))).map H ≤
        RestrictedLaurentSeries.idealOfDefinition R I := by
      rw [Ideal.map_map,hc,RestrictedLaurentSeries.idealOfDefinition_eq_map]
    exact map_pow_mem _ _ H hi ha
  refine RestrictedPowerSeries.hom_ext (RestrictedLaurentSeries.idealOfDefinition R I)
    I.fg_of_isNoetherianRing (cont _ hF') (cont _ hG') (fun a => by rw [hF' a,hG' a]) ?_
  intro i
  fin_cases i
  · exact hx
  · exact hy

variable (N j : ℕ) (hj : j+1<N)

/-- X agrees using backward restriction on j and forward restriction on j+1. -/
theorem contraction_adjacent_X :
    backwardMap R I q I.fg_of_isNoetherianRing
      (contractionMap R I q N j (by omega) (overlapX R I (q^N))) =
    overlapQuotHom R I q I.fg_of_isNoetherianRing
      (contractionMap R I q N (j+1) hj (overlapX R I (q^N))) := by
  rw [contractionMap_X,contractionMap_X,map_mul,map_pow,backwardMap_algebraMap,
    backwardMap_x,map_mul,map_pow,overlapQuotHom_algebraMap,overlapQuotHom_overlapX,pow_succ]
  ring

/-- Y agrees with the SAME original inversion and all parameter powers. -/
theorem contraction_adjacent_Y :
    backwardMap R I q I.fg_of_isNoetherianRing
      (contractionMap R I q N j (by omega) (overlapY R I (q^N))) =
    overlapQuotHom R I q I.fg_of_isNoetherianRing
      (contractionMap R I q N (j+1) hj (overlapY R I (q^N))) := by
  rw [contractionMap_Y,contractionMap_Y,map_mul,map_pow,backwardMap_algebraMap,backwardMap_y,
    map_mul,map_pow,overlapQuotHom_algebraMap]
  rw [overlapY,overlapQuotHom_mk,overlapPolyHom_annulusY]
  have he : N-j-1=(N-(j+1)-1)+1 := by omega
  rw [he,pow_succ]
  ring

/-- Equality on ALL completed coarse-node functions, not only X/Y. -/
theorem contraction_adjacent :
    (backwardMap R I q I.fg_of_isNoetherianRing).comp
      (contractionMap R I q N j (by omega)) =
    (overlapQuotHom R I q I.fg_of_isNoetherianRing).comp
      (contractionMap R I q N (j+1) hj) := by
  apply node_hom_ext_overlap R I (q^N)
  · intro a
    rw [RingHom.comp_apply,contractionMap_base,backwardMap_algebraMap]
  · intro a
    rw [RingHom.comp_apply,contractionMap_base,overlapQuotHom_algebraMap]
  · exact contraction_adjacent_X R I q N j hj
  · exact contraction_adjacent_Y R I q N j hj

/-- At the block endpoint, the actual fine backward restriction is the coarse
backward restriction. This is local boundary compatibility, not period descent. -/
theorem contraction_boundary_backward (hN : 0<N) :
    (backwardMap R I q I.fg_of_isNoetherianRing).comp
      (contractionMap R I q N (N-1) (by omega)) =
    backwardMap R I (q^N) I.fg_of_isNoetherianRing := by
  apply node_hom_ext_overlap R I (q^N)
  · intro a
    rw [RingHom.comp_apply,contractionMap_base,backwardMap_algebraMap,backwardMap_algebraMap]
  · simp only [RingHom.comp_apply]
    rw [contractionMap_X,map_mul,map_pow,backwardMap_algebraMap,backwardMap_x,backwardMap_x,map_pow]
    have he : N-1+1=N := by omega
    rw [← mul_assoc,← pow_succ,he]
  · simp only [RingHom.comp_apply]
    rw [contractionMap_Y,map_mul,map_pow,backwardMap_algebraMap,backwardMap_y,backwardMap_y]
    have he : N-(N-1)-1=0 := by omega
    rw [he,pow_zero,one_mul]

/-- At the next block start, actual fine forward restriction is coarse forward
restriction. The two boundary maps use the original coarse inversion. -/
theorem contraction_start_forward (hN : 0<N) :
    (overlapQuotHom R I q I.fg_of_isNoetherianRing).comp
      (contractionMap R I q N 0 hN) =
    overlapQuotHom R I (q^N) I.fg_of_isNoetherianRing := by
  apply node_hom_ext_overlap R I (q^N)
  · intro a
    rw [RingHom.comp_apply,contractionMap_base,overlapQuotHom_algebraMap,overlapQuotHom_algebraMap]
  · simp only [RingHom.comp_apply]
    rw [contractionMap_X,map_mul,map_pow,overlapQuotHom_algebraMap,
      overlapQuotHom_overlapX,overlapQuotHom_overlapX,pow_zero,one_mul]
  · simp only [RingHom.comp_apply]
    rw [contractionMap_Y,map_mul,map_pow,overlapQuotHom_algebraMap]
    rw [overlapY,overlapQuotHom_mk,overlapPolyHom_annulusY]
    rw [overlapY,overlapQuotHom_mk,overlapPolyHom_annulusY,map_pow]
    have he : N-0-1+1=N := by omega
    rw [← mul_assoc,← pow_succ,he]

end Iut.SourceFaithful.GateANativeThetaOriginalContractionOverlap
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalContractionOverlap.contraction_adjacent_X
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalContractionOverlap.contraction_adjacent_Y
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalContractionOverlap.contraction_adjacent

#print axioms Iut.SourceFaithful.GateANativeThetaOriginalContractionOverlap.contraction_boundary_backward
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalContractionOverlap.contraction_start_forward
