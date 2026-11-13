module
public import RequestProject.PNSerreDuality.LaurentMultiplication
/-! Global sections have the same Laurent expansion on the full standard intersection. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
open ArithCoh.SheafCech ArithCoh.Laurent
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
theorem globalLaurent_full (m : ℕ) (n : ℤ)
    (s : Γ(PNTwist R (m + 1) n, ⊤)) :
    Λ n (Finset.univ_nonempty : (Finset.univ : Finset (Fin (m+2))).Nonempty)
      (twistRes n le_top s) = θ0fun m n s := by
  unfold θ0fun
  rw [ΛC_pos _ _ (Finset.singleton_nonempty (0 : Fin (m+2)))]
  change Λ n _ (twistRes n le_top s) =
    Λ n _ ((pnS R (m+1) n).d (at0 (twistAbN R (m+1) n) (pnSys R (m+1)) s) {0})
  rw [d_at0_singleton]
  have h := Λ_res n (Finset.singleton_nonempty (0 : Fin (m+2))) Finset.univ_nonempty
    (Finset.subset_univ _) ((pnSys R (m+1)).anti (Finset.subset_univ {0}))
    (twistRes n le_top s)
  simpa only [twistRes_twistRes] using h
theorem globalSectionMulCochain_laurent (m : ℕ) {a b k : ℤ} (hk : a + b = k)
    (s : Γ(PNTwist R (m+1) a, ⊤)) (c : (pnS R (m+1) b).Cochain) :
    (ΛC k (mapCochain ((SheafOfModules.toSheaf _).map
      (globalSectionMul R (m+1) hk s)) (pnSys R (m+1)) c) univ : LR R (m+1)) =
      laurentProduct R (m+1) (θ0fun m a s) (ΛC b c univ) := by
  rw [ΛC_pos _ _ Finset.univ_nonempty, ΛC_pos _ _ Finset.univ_nonempty]
  change Λ k Finset.univ_nonempty
    (PNTwist_mul R (m+1) hk _ (twistRes a le_top s) (c univ)) = _
  rw [laurent_mul, globalLaurent_full]
end ArithCoh.PNSerre
