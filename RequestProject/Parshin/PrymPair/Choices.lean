module
public import RequestProject.Parshin.PrymPair.Polynomials
public import RequestProject.Parshin.PrymPair.Labels
public import Mathlib.LinearAlgebra.Matrix.Rank
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymPair
variable {R : Type*} [CommRing R]

def twoTwoMatrix (a b c d : R) : Matrix (Fin 6) (Fin 6) R :=
  !![a*b,0,0,c*d,0,0; -(a+b),a*b,0,-(c+d),c*d,0;
     1,-(a+b),a*b,1,-(c+d),c*d; 0,1,-(a+b),0,1,-(c+d);
     0,0,1,0,0,1; 0,0,0,0,0,0]

def fourFourMatrix (F G F' G' : Fin 5 → R) : Matrix (Fin 6) (Fin 6) R :=
  !![F 0,G 0,0,F' 0,G' 0,0; F 1,G 1,0,F' 1,G' 1,0;
     F 2,G 2,0,F' 2,G' 2,0; F 3,G 3,0,F' 3,G' 3,0;
     F 4,G 4,0,F' 4,G' 4,0; 0,0,1,0,0,1]

theorem two_two_obstruction (a b c d : R) : (twoTwoMatrix a b c d).det=0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero 5
  intro j; fin_cases j <;> rfl

theorem four_four_obstruction (F G F' G' : Fin 5 → R) : (fourFourMatrix F G F' G').det=0 := by
  apply Matrix.det_zero_of_column_eq (i := 2) (j := 5) (by decide)
  intro i; fin_cases i <;> rfl

def qQuadratic (a b p0 p1 : R) : Fin 5 → R :=
  ![a*b*p0,-(a+b)*p0+a*b*p1,p0-(a+b)*p1+a*b,p1-a-b,1]

theorem unsplit_obstruction (a b p0 p1 : R) (G : Fin 5 → R) :
    (jointMatrix a b (qQuadratic a b p0 p1) G).det=0 := by
  rw [joint_determinant,universal_remainder_determinant]
  simp [qQuadratic,remainder0,remainder1]
  ring

inductive PairBlocks (R : Type*) where
  | twoTwo (a b c d : R)
  | fourFour (F G F' G' : Fin 5 → R)
  | split (a : Fin 8 → R)
  | unsplit (a b p0 p1 : R) (G : Fin 5 → R)

def PairBlocks.matrix : PairBlocks R → Matrix (Fin 6) (Fin 6) R
  | .twoTwo a b c d => twoTwoMatrix a b c d
  | .fourFour F G F' G' => fourFourMatrix F G F' G'
  | .split a => branchMatrix a
  | .unsplit a b p0 p1 G => jointMatrix a b (qQuadratic a b p0 p1) G

def PairBlocks.good : PairBlocks R → Prop
  | .split _ => True
  | _ => False

def PairBlocks.regular : PairBlocks R → Prop
  | .split a => Function.Injective a
  | _ => True

/-- Full rank criterion for the actual polynomial block normal forms.
Geometric even-subset/cohomology realizations identify any labelled pair
with its appropriate normal form, up to invertible changes of bases. -/
theorem full_rank_criterion {K : Type*} [Field K] (p : PairBlocks K) (h : p.regular) :
    p.matrix.det ≠ 0 ↔ p.good := by
  cases p with
  | twoTwo a b c d => simp [PairBlocks.matrix,PairBlocks.good,two_two_obstruction]
  | fourFour F G F' G' => simp [PairBlocks.matrix,PairBlocks.good,four_four_obstruction]
  | unsplit a b p0 p1 G => simp [PairBlocks.matrix,PairBlocks.good,unsplit_obstruction]
  | split a => simp [PairBlocks.matrix,PairBlocks.good,field_nonvanishing a h]

theorem full_rank_six {K : Type*} [Field K] (a : Fin 8 → K) (h : Function.Injective a) :
    (branchMatrix a).rank=6 := by
  simpa using Matrix.rank_of_isUnit (branchMatrix a)
    ((Matrix.isUnit_iff_isUnit_det _).mpr (field_nonvanishing a h).isUnit)

/-- All 560 successful label pairs are mixed, so encoding them as a product
of the two distinct types counts each unordered pair exactly once. -/
theorem unordered_good_count {U : Type*} [Fintype U]
    (e : U ≃ {z // z ∈ goodLabels}) : Fintype.card U=560 := by
  rw [Fintype.card_congr e]
  simpa using good_pair_count
end ArithCoh.Parshin.PrymPair
