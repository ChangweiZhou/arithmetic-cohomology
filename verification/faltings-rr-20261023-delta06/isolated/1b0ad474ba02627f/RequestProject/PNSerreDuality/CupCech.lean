module
public import RequestProject.PNSerreDuality.LaurentMultiplication
/-! The genuine multiplication map commutes with the actual Cech-to-derived comparison. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
open ArithCoh.SheafCech ArithCoh.CechRes ArithCoh.CechSys
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)
/-- Actual multiplication on positive cohomology is represented by multiplying Cech sections. -/
theorem globalSectionMulCohomology_cech {a b k : ℤ} (hk : a + b = k)
    (s : Γ(PNTwist R N a, ⊤)) (m : ℕ) (c : (pnS R N b).Cochain)
    (hc : (pnS R N b).Conc (m + 2) c) (hdc : (pnS R N b).d c = 0) :
    globalSectionMulCohomology R N hk s (m + 1) (pnCechClass b m c hc hdc) =
      pnCechClass k m
        (mapCochain ((SheafOfModules.toSheaf _).map (globalSectionMul R N hk s))
          (pnSys R N) c)
        (Conc.mapCochain hc)
        (by rw [d_mapCochain, hdc, mapCochain_zero]) := by
  exact (cechClass_map (O := pnSys R N) (hcov := pnSys_cov)
    ((SheafOfModules.toSheaf _).map (globalSectionMul R N hk s)) m c hc hdc).symm
end ArithCoh.PNSerre
