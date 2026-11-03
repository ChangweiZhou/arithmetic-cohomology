import RequestProject.Parshin.PicardToricIntegration.SeriesDecomposition
import Mathlib.RingTheory.AdjoinRoot

/-! Actual finite cube-substitution between formal node quotients, and the
finite cubic-cover map after an explicit cube-unit is supplied. No normality,
excellent completion or global blowup identification is asserted. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardToricIntegration
open MvPowerSeries
variable {R : Type*} [CommRing R]

def seriesNodeEquation (s : R) : BivariateSeries R := X 0*X 1-C s
abbrev SeriesNode (s : R) := BivariateSeries R ⧸ Ideal.span {seriesNodeEquation s}
def seriesU (s : R) : SeriesNode s := Ideal.Quotient.mk _ (X 0)
def seriesV (s : R) : SeriesNode s := Ideal.Quotient.mk _ (X 1)
lemma series_node_relation (s : R) : seriesU s*seriesV s=algebraMap R (SeriesNode s) s := by
  apply sub_eq_zero.mp
  change Ideal.Quotient.mk _ (seriesNodeEquation s)=0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_singleton _)

def completedBaseMap (s : R) : SeriesNode (s^3) →+* SeriesNode s :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (expand 3 (by decide)).toRingHom) (by
    intro p hp
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton'.mp hp
    rw [map_mul]
    suffices ((Ideal.Quotient.mk (Ideal.span {seriesNodeEquation s})).comp
        (expand 3 (by decide)).toRingHom) (seriesNodeEquation (s^3))=0 by rw [this,mul_zero]
    simp only [RingHom.comp_apply,seriesNodeEquation,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,map_sub,map_mul,expand_X,expand_C,map_pow]
    change seriesU s^3*seriesV s^3-(algebraMap R (SeriesNode s) s)^3=0
    rw [←mul_pow,series_node_relation,sub_self])

lemma completedBaseMap_mk (s : R) (p : BivariateSeries R) :
    completedBaseMap s (Ideal.Quotient.mk _ p)=Ideal.Quotient.mk _ (expand 3 (by decide) p) := by
  simp [completedBaseMap]
lemma completedBaseMap_U (s : R) : completedBaseMap s (seriesU (s^3))=seriesU s^3 := by
  rw [seriesU,completedBaseMap_mk,expand_X,map_pow];rfl
lemma completedBaseMap_V (s : R) : completedBaseMap s (seriesV (s^3))=seriesV s^3 := by
  rw [seriesV,completedBaseMap_mk,expand_X,map_pow];rfl

/-- Finiteness is derived from the proved nine-summand decomposition of all series. -/
theorem completedBaseMap_finite (s : R) : (completedBaseMap s).Finite := by
  have hcomp : (completedBaseMap s).comp (Ideal.Quotient.mk (Ideal.span {seriesNodeEquation (s^3)}))=
      (Ideal.Quotient.mk (Ideal.span {seriesNodeEquation s})).comp (expand 3 (by decide)).toRingHom := by
    ext p
    exact completedBaseMap_mk s p
  apply RingHom.Finite.of_comp_finite (f:=Ideal.Quotient.mk (Ideal.span {seriesNodeEquation (s^3)}))
  rw [hcomp]
  exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp cube_expand_finite

def completedCoverPolynomial (s : R) (c : SeriesNode (s^3)) : Polynomial (SeriesNode (s^3)) :=
  Polynomial.X^3-Polynomial.C (seriesU (s^3)^2*c)
abbrev CompletedCover (s : R) (c : SeriesNode (s^3)) := AdjoinRoot (completedCoverPolynomial s c)

/-- A genuine morphism of the formal cubic cover into the formal toric node.
The cube unit equation is explicit; its Hensel producer is still separate. -/
def completedCoverMap (s : R) (c : SeriesNode (s^3)) (g : (SeriesNode s)ˣ)
    (hg : (g:SeriesNode s)^3=completedBaseMap s c) : CompletedCover s c →+* SeriesNode s :=
  AdjoinRoot.lift (completedBaseMap s) ((g:SeriesNode s)*seriesU s^2) (by
    simp only [completedCoverPolynomial,Polynomial.eval₂_sub,Polynomial.eval₂_pow,
      Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.eval₂_mul,map_mul,map_pow,completedBaseMap_U]
    rw [mul_pow,hg]
    ring)

lemma completedCoverMap_base (s : R) (c : SeriesNode (s^3)) (g : (SeriesNode s)ˣ)
    (hg : (g:SeriesNode s)^3=completedBaseMap s c) (b : SeriesNode (s^3)) :
    completedCoverMap s c g hg (algebraMap (SeriesNode (s^3)) (CompletedCover s c) b)=completedBaseMap s b := by
  exact AdjoinRoot.lift_of _

/-- The entire formal toric ring is finite over the cubic cover, not just its coordinates. -/
theorem completedCoverMap_finite (s : R) (c : SeriesNode (s^3)) (g : (SeriesNode s)ˣ)
    (hg : (g:SeriesNode s)^3=completedBaseMap s c) : (completedCoverMap s c g hg).Finite := by
  apply RingHom.Finite.of_comp_finite (f:=algebraMap (SeriesNode (s^3)) (CompletedCover s c))
  have he : (completedCoverMap s c g hg).comp (algebraMap (SeriesNode (s^3)) (CompletedCover s c))=
      completedBaseMap s := by
    apply RingHom.ext
    intro b
    exact completedCoverMap_base s c g hg b
  rw [he]
  exact completedBaseMap_finite s
end ArithCoh.Parshin.PicardToricIntegration
