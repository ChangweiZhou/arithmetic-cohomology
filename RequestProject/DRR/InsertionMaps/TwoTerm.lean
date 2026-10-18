module

public import RequestProject.DRR.InsertionMaps.ExactRow
public import RequestProject.DRR.InsertionMaps.Tensor
public import RequestProject.DRR.InsertionMaps.TwoTermCore


/-!
# Integral determinant-line insertion for actual exact two-term complexes

The differential in split coordinates retains the off-diagonal extension map.
In particular this construction does not split cohomology or discard torsion
in the degree-one cokernel. The determinant map uses the two computed row
determinants, the inverse degree-one determinant and the explicit graded sign.
-/

