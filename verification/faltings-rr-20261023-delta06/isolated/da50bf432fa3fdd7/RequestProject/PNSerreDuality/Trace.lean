module
public import RequestProject.PNSerreDuality.Canonical
public import RequestProject.PNCohomology.PNMain
/-! Standard-coordinate normalized top trace, not an arbitrarily chosen rank-one equivalence. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
def canonicalTopIndex (N : ℕ) : TopIdx N (-((N : ℤ) + 1)) :=
  ⟨fun _ => 0, by simp⟩
theorem canonicalTopIndex_unique (N : ℕ) (b : TopIdx N (-((N : ℤ) + 1))) :
    b = canonicalTopIndex N := by
  apply Subtype.ext
  funext i
  have h : ∑ j, (b.val j : ℤ) = 0 := by simpa using b.property
  have hi : (b.val i : ℤ) ≤ ∑ j, (b.val j : ℤ) :=
    Finset.single_le_sum (fun j _ => Int.natCast_nonneg _) (Finset.mem_univ i)
  change b.val i = 0
  omega
instance (N : ℕ) : Unique (TopIdx N (-((N : ℤ) + 1))) where
  default := canonicalTopIndex N
  uniq := canonicalTopIndex_unique N
/-- Extract the coefficient of X0^-1 ... XN^-1 in the existing Cech/Laurent identification. -/
def pnTrace {N : ℕ} (hN : 0 < N) :
    HR (pnBase R N) (omegaPN R N) N →ₗ[R] R :=
  (Finsupp.lapply (canonicalTopIndex N)).comp
    (pn_sheafHN_equiv (R := R) hN (-((N : ℤ) + 1))).toLinearMap
@[simp] theorem pnTrace_apply {N : ℕ} (hN : 0 < N)
    (x : HR (pnBase R N) (omegaPN R N) N) :
    pnTrace R hN x =
      pn_sheafHN_equiv (R := R) hN (-((N : ℤ) + 1)) x (canonicalTopIndex N) := rfl
/-- The normalized Laurent generator has trace exactly one. -/
@[simp] theorem pnTrace_generator {N : ℕ} (hN : 0 < N) :
    pnTrace R hN ((pn_sheafHN_equiv (R := R) hN (-((N : ℤ) + 1))).symm
      (Finsupp.single (canonicalTopIndex N) 1)) = 1 := by
  simp [pnTrace]
end ArithCoh.PNSerre
