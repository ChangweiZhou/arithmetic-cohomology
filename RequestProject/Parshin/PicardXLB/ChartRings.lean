import RequestProject.Parshin.PicardXLB.NodeAlgebra
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval

/-! Actual finitely presented chart rings and the cover-to-chart homomorphism.
No normality, finiteness of normalization or completed-ring isomorphism is
inferred merely from this presentation. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardXLB
open MvPolynomial
variable (R : Type*) [CommRing R]

/-- Coordinates 0,1,2,3 represent U,V,q,s. -/
def chartRelations : Fin 2 → MvPolynomial (Fin 4) R :=
  ![X 0*X 1-X 3, X 1^3-X 2*(1-X 2^2)]

def chartIdeal : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span (Set.range (chartRelations R))

abbrev ChartRing := MvPolynomial (Fin 4) R ⧸ chartIdeal R

def chartCoordinate (i : Fin 4) : ChartRing R :=
  Ideal.Quotient.mk (chartIdeal R) (X i)

lemma chart_relation_zero (i : Fin 2) :
    Ideal.Quotient.mk (chartIdeal R) (chartRelations R i)=0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.subset_span (Set.mem_range_self i)

lemma chart_smoothing : chartCoordinate R 0*chartCoordinate R 1=chartCoordinate R 3 := by
  have h := chart_relation_zero R 0
  simpa [chartRelations,map_sub,map_mul,chartCoordinate] using sub_eq_zero.mp h

lemma chart_branch : chartCoordinate R 1^3=
    chartCoordinate R 2*nodeUnit (chartCoordinate R 2) := by
  have h := chart_relation_zero R 1
  simpa [chartRelations,nodeUnit,map_sub,map_mul,map_pow,chartCoordinate] using
    sub_eq_zero.mp h

/-- Coordinates 0,1,2,3 represent z,y',q,s in the source cover. -/
def coverRelations : Fin 2 → MvPolynomial (Fin 4) R :=
  ![X 0*X 2-X 3^3, X 1^3-X 0^2+X 3^6]

def coverIdeal : Ideal (MvPolynomial (Fin 4) R) :=
  Ideal.span (Set.range (coverRelations R))

abbrev CoverRing := MvPolynomial (Fin 4) R ⧸ coverIdeal R

def coverSubstitution : MvPolynomial (Fin 4) R →+* ChartRing R :=
  eval₂Hom ((Ideal.Quotient.mk (chartIdeal R)).comp C)
    ![nodeUnit (chartCoordinate R 2)*chartCoordinate R 0^3,
      nodeUnit (chartCoordinate R 2)*chartCoordinate R 0^2,
      chartCoordinate R 2,chartCoordinate R 3]

lemma cover_substitution_relation (i : Fin 2) :
    coverSubstitution R (coverRelations R i)=0 := by
  have he := node_chart_equations (chartCoordinate R 0) (chartCoordinate R 1)
    (chartCoordinate R 2) (chartCoordinate R 3) (chart_smoothing R) (chart_branch R)
  fin_cases i
  · simpa [coverSubstitution,coverRelations] using sub_eq_zero.mpr he.1
  · have hc : (nodeUnit (chartCoordinate R 2)*chartCoordinate R 0^2)^3-
        (nodeUnit (chartCoordinate R 2)*chartCoordinate R 0^3)^2+
        chartCoordinate R 3^6=0 := by linear_combination he.2
    simpa [coverSubstitution,coverRelations] using hc

lemma cover_ideal_in_kernel : coverIdeal R ≤ RingHom.ker (coverSubstitution R) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact RingHom.mem_ker.mpr (cover_substitution_relation R i)

/-- The substitutions descend through both actual cover equations. -/
def coverToChart : CoverRing R →+* ChartRing R :=
  Ideal.Quotient.lift (coverIdeal R) (coverSubstitution R)
    (fun _ h => RingHom.mem_ker.mp (cover_ideal_in_kernel R h))

lemma coverToChart_coordinate (i : Fin 4) :
    coverToChart R (Ideal.Quotient.mk (coverIdeal R) (X i)) =
      ![nodeUnit (chartCoordinate R 2)*chartCoordinate R 0^3,
        nodeUnit (chartCoordinate R 2)*chartCoordinate R 0^2,
        chartCoordinate R 2,chartCoordinate R 3] i := by
  simp [coverToChart,coverSubstitution]

/-- Universal property: every actual tuple satisfying the chart equations
produces a ring homomorphism out of the chart quotient. -/
def chartLift {S : Type*} [CommRing S] (f : R →+* S) (u v q s : S)
    (hs : u*v=s) (hq : v^3=q*nodeUnit q) : ChartRing R →+* S :=
  Ideal.Quotient.lift (chartIdeal R) (eval₂Hom f ![u,v,q,s]) (by
    have hi : chartIdeal R ≤ RingHom.ker (eval₂Hom f ![u,v,q,s]) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      apply RingHom.mem_ker.mpr
      fin_cases i
      · simpa [chartRelations] using sub_eq_zero.mpr hs
      · simpa [chartRelations,nodeUnit] using sub_eq_zero.mpr hq
    exact fun _ h => RingHom.mem_ker.mp (hi h))

lemma chartLift_coordinate {S : Type*} [CommRing S] (f : R →+* S)
    (u v q s : S) (hs : u*v=s) (hq : v^3=q*nodeUnit q) (i : Fin 4) :
    chartLift R f u v q s hs hq (chartCoordinate R i)=![u,v,q,s] i := by
  simp [chartLift,chartCoordinate]

end ArithCoh.Parshin.PicardXLB
