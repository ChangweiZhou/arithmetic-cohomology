import RequestProject.Jorgenson.ForwardOriginalSpinCoverHeatDirectSumCore

#check ArithCoh.Jorgenson.ForwardFlatTorus.xSpinCover_even
#check ArithCoh.Jorgenson.ForwardFlatTorus.xSpinCover_odd
#check ArithCoh.Jorgenson.ForwardFlatTorus.ySpinCover_even
#check ArithCoh.Jorgenson.ForwardFlatTorus.ySpinCover_odd
#check ArithCoh.Jorgenson.ForwardFlatTorus.diagonalSpinCover_even
#check ArithCoh.Jorgenson.ForwardFlatTorus.diagonalSpinCover_odd
#check ArithCoh.Jorgenson.ForwardFlatTorus.xSpinCoverParityEquiv
#check ArithCoh.Jorgenson.ForwardFlatTorus.ySpinCoverParityEquiv
#check ArithCoh.Jorgenson.ForwardFlatTorus.diagonalSpinCoverParityEquiv
#check ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverCharacter_nontrivial
#check ArithCoh.Jorgenson.ForwardFlatTorus.spinDoubleCoverEven_mode
#check ArithCoh.Jorgenson.ForwardFlatTorus.spinDoubleCoverOdd_mode
#check ArithCoh.Jorgenson.ForwardFlatTorus.pairedOriginalSpinHeat_summable
#check ArithCoh.Jorgenson.ForwardFlatTorus.spinDoubleCoverHeat_eq_scalar_add_spin

#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.xSpinCover_even
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.xSpinCover_odd
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.ySpinCover_even
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.ySpinCover_odd
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.diagonalSpinCover_even
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.diagonalSpinCover_odd
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.xSpinCoverParityEquiv
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.ySpinCoverParityEquiv
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.diagonalSpinCoverParityEquiv
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.spinCoverCharacter_nontrivial
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.spinDoubleCoverEven_mode
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.spinDoubleCoverOdd_mode
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.pairedOriginalSpinHeat_summable
#print axioms ArithCoh.Jorgenson.ForwardFlatTorus.spinDoubleCoverHeat_eq_scalar_add_spin

open ArithCoh.Jorgenson.ForwardFlatTorus

example (c : SpinDoubleCoverKind) (a b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) :
    spinDoubleCoverHeat c a b t =
      spinHalfFourierHeat a b false false t +
        spinHalfFourierHeat a b
          (spinCoverEpsilon c) (spinCoverDelta c) t :=
  spinDoubleCoverHeat_eq_scalar_add_spin c a b t hb ht
