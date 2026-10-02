module
public import RequestProject.PNSerreDuality.TraceCech
/-! The normalized top trace is literally the all-minus-one Laurent coefficient. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
open ArithCoh.Laurent
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
theorem topLEquiv_coefficient {N : ℕ} {n : ℤ} (p : topL R N n) (b : TopIdx N n) :
    topLEquiv R N n p b = p.val (fun i => -((b.val i : ℤ) + 1)) := by
  simp [topLEquiv, Finsupp.domLCongr, Finsupp.domCongr, topIdxEquiv]
theorem normalizedTopCoefficient {N : ℕ}
    (p : topL R N (-((N : ℤ) + 1))) :
    topLEquiv R N _ p (canonicalTopIndex N) = p.val (fun _ => (-1 : ℤ)) := by
  rw [topLEquiv_coefficient]
  rfl
theorem negPart_residue (N : ℕ) (p : L (Fin (N+1)) R) :
    Laurent.negPart p (fun _ => (-1 : ℤ)) = p (fun _ => (-1 : ℤ)) := by
  rw [Laurent.negPart_apply]
  simp [Laurent.neg]
theorem pnTrace_laurentC (m : ℕ)
    (c : (pnS R (m+1) (-(((m+1 : ℕ) : ℤ)+1))).Cochain)
    (hc : (pnS R (m+1) (-(((m+1 : ℕ) : ℤ)+1))).Conc (m+2) c)
    (hdc : (pnS R (m+1) (-(((m+1 : ℕ) : ℤ)+1))).d c = 0) :
    pnTrace R (Nat.succ_pos m) (pnCechClass (R := R) (N := m+1) (-(((m+1 : ℕ) : ℤ)+1)) m c hc hdc) =
      ΛC (-(((m+1 : ℕ) : ℤ)+1)) c univ (fun _ => (-1 : ℤ)) := by
  rw [pnTrace_cech, normalizedTopCoefficient, negPart_residue]
end ArithCoh.PNSerre
