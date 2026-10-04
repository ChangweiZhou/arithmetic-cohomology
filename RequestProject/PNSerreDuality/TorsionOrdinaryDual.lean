module

public import RequestProject.PNSerreDuality.TorsionDualCohomology

/-! Fixed-degree placement of the same actual torsion class: ordinary dual H1
and the implemented N=1 shifted dual H2. No general shift framework is used. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ArithCoh.PNSerre

/-- At these degrees the terms and signs of D0 and D1 agree literally. -/
def p1TwoDualDegreeIso :
    (dualCx (twistHomActualCechCone p1TwoTwistMap) 0).sc' 0 1 2 ≅
      (dualCx (twistHomActualCechCone p1TwoTwistMap) 1).sc' 1 2 3 :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rfl)
    (by rfl)

/-- The ordinary full module dual has its nonzero Z/2 in degree one. -/
def p1TwoActualOrdinaryDualH1Iso :
    (dualCx (twistHomActualCechCone p1TwoTwistMap) 0).homology 1 ≅ ModuleCat.of ℤ (ZMod 2) :=
  (dualCx (twistHomActualCechCone p1TwoTwistMap) 0).homologyIsoSc' 0 1 2
      (by simp) (by simp) ≪≫
    ShortComplex.homologyMapIso p1TwoDualDegreeIso ≪≫
    ((dualCx (twistHomActualCechCone p1TwoTwistMap) 1).homologyIsoSc' 1 2 3
      (by simp) (by simp)).symm ≪≫ p1TwoActualShiftedDualH2Iso

/-- Both degree placements concern the full dual of the same actual Cech cone. -/
theorem p1TwoActualDual_torsion_degrees :
    Nonempty ((dualCx (twistHomActualCechCone p1TwoTwistMap) 0).homology 1 ≅
      ModuleCat.of ℤ (ZMod 2)) ∧
    Nonempty ((dualCx (twistHomActualCechCone p1TwoTwistMap) 1).homology 2 ≅
      ModuleCat.of ℤ (ZMod 2)) :=
  ⟨⟨p1TwoActualOrdinaryDualH1Iso⟩, ⟨p1TwoActualShiftedDualH2Iso⟩⟩

end ArithCoh.PNSerre
