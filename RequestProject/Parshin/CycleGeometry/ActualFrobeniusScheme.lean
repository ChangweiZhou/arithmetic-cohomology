import RequestProject.Parshin.CycleGeometry.InfinityQuotient
import RequestProject.Parshin.CycleGeometry.FrobeniusFixedIdeal
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.CycleGeometry.FrobeniusScheme
open Polynomial
open Infinity

instance : Nontrivial Chart := (infinityEval 1 (by norm_num)).domain_nontrivial
def coefficientMap : ZMod 43 →+* Chart := (AdjoinRoot.of sourcePolynomial).comp C
instance : CharP Chart 43 := charP_of_injective_ringHom coefficientMap.injective 43

/-- Absolute Frobenius on the actual affine source chart. -/
def sourceFrobenius : AlgebraicGeometry.Spec (CommRingCat.of Chart) ⟶
    AlgebraicGeometry.Spec (CommRingCat.of Chart) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (frobenius Chart 43))

/-- Equalizer ideal, with all ring elements as generators. -/
def fixedIdeal : Ideal Chart := Ideal.span (Set.range (fun r : Chart => r^43-r))
def coordinateIdeal : Ideal Chart := Ideal.span ({z^43-z,y^43-y} : Set Chart)
def fixedScheme := AlgebraicGeometry.Spec (CommRingCat.of (Chart ⧸ fixedIdeal))

theorem coordinate_le_fixed : coordinateIdeal ≤ fixedIdeal := by
  apply Ideal.span_le.mpr
  intro a ha
  rcases Set.mem_insert_iff.mp ha with h | h
  · subst a
    exact Ideal.subset_span ⟨z,rfl⟩
  · have h' : a=y^43-y := by simpa using h
    subst a
    exact Ideal.subset_span ⟨y,rfl⟩

theorem all_elements_fixed_mod_coordinates (r : Chart) :
    Ideal.Quotient.mk coordinateIdeal (r^43)=Ideal.Quotient.mk coordinateIdeal r := by
  let q := Ideal.Quotient.mk coordinateIdeal
  have hz : q (z^43)=q z := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hy : q (y^43)=q y := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hh : q.comp (frobenius Chart 43)=q := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro c
        change q ((coefficientMap c)^43)=q (coefficientMap c)
        rw [← map_pow,Fixed.finite_constants c]
      · exact hz
    · exact hy
  exact congrArg (fun f : Chart →+* (Chart ⧸ coordinateIdeal) => f r) hh

/-- Frobenius fixed points are cut out by the two coordinate equations,
proved for the actual source ring rather than assumed as a geometric input. -/
theorem fixedIdeal_eq_coordinateIdeal : fixedIdeal=coordinateIdeal := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro a ⟨r,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub,all_elements_fixed_mod_coordinates,sub_self]
  · exact coordinate_le_fixed

def localFactor (c d : ZMod 43) : Chart :=
  ((z-coefficientMap c)^42-1)*((y-coefficientMap d)^42-1)
abbrev FixedLocal (c d : ZMod 43) := Localization.Away (localFactor c d)

theorem local_coordinate_fixed_ideal (c d : ZMod 43) :
    Ideal.span ({algebraMap Chart (FixedLocal c d) (z^43-z),
      algebraMap Chart (FixedLocal c d) (y^43-y)} : Set (FixedLocal c d))=
    Ideal.span ({algebraMap Chart (FixedLocal c d) (z-coefficientMap c),
      algebraMap Chart (FixedLocal c d) (y-coefficientMap d)} : Set (FixedLocal c d)) := by
  apply Fixed.localized_fixed_ideal
  · rw [← map_pow,Fixed.finite_constants c]
  · rw [← map_pow,Fixed.finite_constants d]

def pointEval (c d : ZMod 43)
    (h : (21*c-d^2)^2=1-8*c-16*c^3-4*c^4) : Chart →+* ZMod 43 :=
  AdjoinRoot.lift (evalRingHom c) d (by
    simpa [sourcePolynomial,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X] using sub_eq_zero.mpr h)
def pointIdeal (c d : ZMod 43) : Ideal Chart :=
  Ideal.span ({z-coefficientMap c,y-coefficientMap d} : Set Chart)

theorem pointEval_coeff (c d t : ZMod 43)
    (h : (21*c-d^2)^2=1-8*c-16*c^3-4*c^4) : pointEval c d h (coefficientMap t)=t := by
  simp [pointEval,coefficientMap]

theorem pointIdeal_eq_kernel (c d : ZMod 43)
    (h : (21*c-d^2)^2=1-8*c-16*c^3-4*c^4) : pointIdeal c d=RingHom.ker (pointEval c d h) := by
  have hle : pointIdeal c d ≤ RingHom.ker (pointEval c d h) := by
    apply Ideal.span_le.mpr
    intro r hr
    rcases Set.mem_insert_iff.mp hr with hr | hr
    · subst r
      simp [RingHom.mem_ker,pointEval,z,coefficientMap]
    · have hr' : r=y-coefficientMap d := by simpa using hr
      subst r
      simp [RingHom.mem_ker,pointEval,y,coefficientMap]
  let q := Ideal.Quotient.mk (pointIdeal c d)
  have hz : q z=q (coefficientMap c) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [pointIdeal]))
  have hy : q y=q (coefficientMap d) := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [pointIdeal]))
  have hh : (q.comp coefficientMap).comp (pointEval c d h)=q := by
    apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro t
        simp [RingHom.comp_apply,pointEval,coefficientMap]
      · simpa [RingHom.comp_apply,pointEval,z] using hz.symm
    · simpa [RingHom.comp_apply,pointEval,y] using hy.symm
  apply le_antisymm hle
  intro r hr
  have he := congrArg (fun f : Chart →+* (Chart ⧸ pointIdeal c d) => f r) hh
  have h0 : pointEval c d h r=0 := hr
  have hq : q r=0 := by simpa only [RingHom.comp_apply,h0,map_zero] using he.symm
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

/-- At every actual rational source point the coordinate ideal is maximal,
with evaluation onto F43. -/
theorem pointIdeal_maximal (c d : ZMod 43)
    (h : (21*c-d^2)^2=1-8*c-16*c^3-4*c^4) : (pointIdeal c d).IsMaximal := by
  rw [pointIdeal_eq_kernel c d h]
  apply RingHom.ker_isMaximal_of_surjective
  intro t
  exact ⟨coefficientMap t,pointEval_coeff c d t h⟩
end ArithCoh.Parshin.CycleGeometry.FrobeniusScheme
