import RequestProject.Jorgenson.ForwardFlatTorusSmoothClosure

open ArithCoh.Jorgenson.ForwardFlatTorus

#print axioms flatTorusC2Graph_closure

example : closure (flatTorusC2Graph 0 1) =
    ((flatTorusClosedLaplacian 0 1).graph : Set (FlatTorusL2 × FlatTorusL2)) :=
  flatTorusC2Graph_closure 0 1
