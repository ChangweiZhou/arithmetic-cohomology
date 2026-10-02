module
public import RequestProject.PNSerreDuality.Multiplication
public import RequestProject.PNSerreDuality.LaurentAlgebra
/-! The existing genuine twist product has the expected Laurent coordinates. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset MvPolynomial
open ArithCoh.Geom ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh
  ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.Laurent
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)
theorem sectionEquiv_mul {a b k : ℤ} (hk : a + b = k)
    (i : Fin (N + 1)) {f : MvPolynomial (Fin (N + 1)) R} {d : ℕ}
    (hf : f ∈ grading R N d) (hd : 0 < d)
    {g : MvPolynomial (Fin (N + 1)) R}
    (hg : g ∈ grading R N (d - 1)) (hfg : f = Xn i * g)
    (s : Γ(PNTwist R N a, Proj.basicOpen (grading R N) f))
    (t : Γ(PNTwist R N b, Proj.basicOpen (grading R N) f)) :
    (sectionEquiv k i hf hd hg hfg (PNTwist_mul R N hk _ s t) : Localization.Away f) =
      (sectionEquiv a i hf hd hg hfg s : Localization.Away f) *
      (sectionEquiv b i hf hd hg hfg t : Localization.Away f) := by
  subst k
  rw [sectionEquiv_val, sectionEquiv_val, sectionEquiv_val]
  change secToLoc hf hd
      (twistChartSections R N (a+b) i (basicOpen_le_std i hfg) (PNTwist_mul R N rfl _ s t)) * _ = _
  rw [twistChartSections_mul, map_mul]
  simp only [frameN, zpow_add, Units.val_mul]
  ring
/-- The product on actual sections is Laurent polynomial multiplication. -/
theorem laurent_mul {a b k : ℤ} (hk : a + b = k)
    {I : Finset (Fin (N + 1))} (hI : I.Nonempty)
    (s : Γ(PNTwist R N a, stdInter R N I))
    (t : Γ(PNTwist R N b, stdInter R N I)) :
    (Λ k hI (PNTwist_mul R N hk _ s t) : LR R N) = laurentProduct R N (Λ a hI s) (Λ b hI t) := by
  unfold laurentProduct
  rw [Λ_apply, Λ_apply, Λ_apply]
  have hres := PNTwist_mul_res R N hk (stdInter_eq_basicOpen I).ge s t
  change twistRes k (stdInter_eq_basicOpen I).ge (PNTwist_mul R N hk _ s t) =
    PNTwist_mul R N hk _ (twistRes a (stdInter_eq_basicOpen I).ge s)
      (twistRes b (stdInter_eq_basicOpen I).ge t) at hres
  rw [hres, sectionEquiv_mul, map_mul]
  rfl
end ArithCoh.PNSerre
