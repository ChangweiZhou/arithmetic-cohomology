module
public import RequestProject.Parshin.PrymMixed.Bound
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymMixed
open PrymBoundary IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

theorem idealOrder_span (x : R) : idealOrder (Ideal.span {x})=addVal R x := by
  apply le_antisymm
  · apply addVal_le_iff_dvd.mpr
    exact (Submodule.IsPrincipal.mem_iff_generator_dvd _).mp (Ideal.subset_span (by simp))
  · apply addVal_le_iff_dvd.mpr
    exact Ideal.mem_span_singleton.mp (Submodule.IsPrincipal.generator_mem (Ideal.span {x}))

theorem idealOrder_mul (I J : Ideal R) : idealOrder (I*J)=idealOrder I+idealOrder J := by
  have hI : Ideal.span {Submodule.IsPrincipal.generator I}=I := Submodule.IsPrincipal.span_singleton_generator I
  have hJ : Ideal.span {Submodule.IsPrincipal.generator J}=J := Submodule.IsPrincipal.span_singleton_generator J
  have he : Ideal.span {Submodule.IsPrincipal.generator I*Submodule.IsPrincipal.generator J}=I*J := by
    rw [←Ideal.span_singleton_mul_span_singleton,hI,hJ]
  rw [←he,idealOrder_span,addVal_mul]
  rfl

theorem quotient_ideal_length (I : Ideal R) (hI : I ≠ ⊥) : Module.length R (R ⧸ I)=idealOrder I := by
  have hg : Submodule.IsPrincipal.generator I ≠ 0 := by
    intro hz
    apply hI
    rw [←Submodule.IsPrincipal.span_singleton_generator I,hz]
    simp
  have hlen := quotient_length _ hg
  have he : Ideal.span {Submodule.IsPrincipal.generator I}=I := Submodule.IsPrincipal.span_singleton_generator I
  rwa [he] at hlen

theorem evaluation_ideal_nonzero (a : Fin 8 → R) (ha : Function.Injective a) (r : Fin 8) :
    evaluationIdeal a (a r) ≠ ⊥ := by
  have hex : ∀ r : Fin 8, ∃ i j : Fin 8, i ≠ r ∧ j ≠ r ∧ i ≠ j := by decide
  obtain ⟨i,j,hir,hjr,hij⟩ := hex r
  have hm := eval_generator_mem a (a r) i j hij
  intro he
  rw [he,Ideal.mem_bot] at hm
  exact mul_ne_zero (sub_ne_zero.mpr (ha.ne hir.symm)) (sub_ne_zero.mpr (ha.ne hjr.symm)) hm

theorem raw_cokernel_length (a : Fin 8 → R) (ha : Function.Injective a)
    (r s : Fin 8) (hrs : r ≠ s) (hab : IsUnit (a s-a r)) :
    Module.length R ((Fin 6 → R) ⧸ LinearMap.range (fullPacket a).mulVecLin)=
      idealOrder (evaluationIdeal a (a r))+idealOrder (evaluationIdeal a (a s)) := by
  rw [(rawCokernelEquiv a r s hrs hab).length_eq,Module.length_prod,
    quotient_ideal_length _ (evaluation_ideal_nonzero a ha r),
    quotient_ideal_length _ (evaluation_ideal_nonzero a ha s)]

theorem raw_length_eq_minor_order (a : Fin 8 → R) (ha : Function.Injective a)
    (r s : Fin 8) (hrs : r ≠ s) (hab : IsUnit (a s-a r)) :
    Module.length R ((Fin 6 → R) ⧸ LinearMap.range (fullPacket a).mulVecLin)=
      idealOrder (Envelope.minorIdeal (fullFinMatrix a)) := by
  rw [raw_cokernel_length a ha r s hrs hab,full_minor_ideal_product a r s hrs hab,idealOrder_mul]
theorem raw_length_bound_42 (a : Fin 8 → R) (ha : Function.Injective a)
    (r s : Fin 8) (hrs : r ≠ s) (hab : IsUnit (a s-a r)) :
    42*Module.length R ((Fin 6 → R) ⧸ LinearMap.range (fullPacket a).mulVecLin) ≤
      addVal R (branchDiscriminant a) := by
  rw [raw_length_eq_minor_order a ha r s hrs hab]
  exact raw_bound_42 a r s hrs hab

/-- The nodal smoothing coefficient is a unit times the squared separation.
The model-to-boundary interpretation is a standard geometric input. -/
theorem node_parameter_order (c t : R) (hc : IsUnit c) :
    addVal R (c*t^2)=2*addVal R t := by
  rw [addVal_mul,addVal_eq_zero_iff.mpr hc,zero_add,addVal_pow,nsmul_eq_mul]
  norm_cast
end ArithCoh.Parshin.PrymMixed
