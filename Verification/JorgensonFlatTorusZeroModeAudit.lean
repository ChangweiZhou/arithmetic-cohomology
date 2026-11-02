import RequestProject.Jorgenson.ForwardFlatTorusZeroMode

open ArithCoh.Jorgenson.ForwardFlatTorus

#check flatTorusFrequencyEigenvalue_zero_iff
#print axioms flatTorusFrequencyEigenvalue_zero_iff
#check flatTorusClosedLaplacian_zero_graph_iff
#print axioms flatTorusClosedLaplacian_zero_graph_iff
#check flatTorusFrequency_zero_card
#print axioms flatTorusFrequency_zero_card

example : Nat.card {k : FlatTorusFrequency // flatTorusEigenvalue 0 1 (k 0) (k 1) = 0} = 1 :=
  flatTorusFrequency_zero_card 0 1 (by norm_num)
