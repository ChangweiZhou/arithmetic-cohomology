module
public import RequestProject.PNSerreDuality.Trace
/-! Exact comparison of the normalized trace with the actual top Cech class. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
open ArithCoh.Laurent
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
theorem pnTrace_cech (m : ℕ)
    (c : (pnS R (m + 1) (-(((m + 1 : ℕ) : ℤ) + 1))).Cochain)
    (hc : (pnS R (m + 1) (-(((m + 1 : ℕ) : ℤ) + 1))).Conc (m + 2) c)
    (hdc : (pnS R (m + 1) (-(((m + 1 : ℕ) : ℤ) + 1))).d c = 0) :
    pnTrace R (Nat.succ_pos m)
      (pnCechClass (R := R) (N := m+1) (-(((m + 1 : ℕ) : ℤ) + 1)) m c hc hdc) =
      (topLEquiv R (m + 1) (-(((m + 1 : ℕ) : ℤ) + 1))
        ⟨Laurent.negPart (ΛC (-(((m + 1 : ℕ) : ℤ) + 1)) c univ), negPart_mem_topL (ΛC_adm (-(((m + 1 : ℕ) : ℤ) + 1)) c univ)⟩)
        (canonicalTopIndex (m + 1)) := by
  exact congrArg (fun f => f (canonicalTopIndex (m+1)))
    (pn_sheafHN_equiv_cech (R := R) m (-(((m + 1 : ℕ) : ℤ) + 1)) c hc hdc)
end ArithCoh.PNSerre
