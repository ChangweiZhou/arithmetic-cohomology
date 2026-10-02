module
public import RequestProject.PNSerreDuality.Trace
public import Mathlib.LinearAlgebra.Dual.Basis
/-! Explicit identity-matrix duality of the cohomology coordinate modules.
The comparison with actual multiplication is a separate obligation. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite Finset
open ArithCoh.Projective ArithCoh.PN ArithCoh.PNCoh ArithCoh.SheafCoh ArithCoh.Curves
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R]
/-- Complementing the Laurent exponents identifies top and ordinary monomial indices. -/
def complementaryIndex (N k : ℕ) :
    TopIdx N (-(k : ℤ) - N - 1) ≃ H0Idx N k where
  toFun b := ⟨b.val, by
    have h := b.property
    have he : (∑ i, (b.val i : ℤ)) = k := by linarith
    exact_mod_cast he⟩
  invFun b := ⟨b.val, by
    have he : (∑ i, (b.val i : ℤ)) = k := by exact_mod_cast b.property
    rw [he]; ring⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- The coefficient pairing has identity matrix, not just equal ranks. -/
def coefficientDuality (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ι →₀ R) ≃ₗ[R] Module.Dual R (ι →₀ R) := by
  classical
  exact (Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).toDualEquiv
@[simp] theorem coefficientDuality_single (ι : Type) [Fintype ι] [DecidableEq ι] (i j : ι) :
    coefficientDuality R ι (Finsupp.single i 1) (Finsupp.single j 1) =
      if i = j then 1 else 0 := by
  classical
  change (Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).toDual
    (Finsupp.single i 1) (Finsupp.single j 1) = _
  simpa only [Finsupp.coe_basisSingleOne] using
    (Finsupp.basisSingleOne : Module.Basis ι R (ι →₀ R)).toDual_apply i j
/-- The explicit coordinate duality on actual cohomology. Its multiplication comparison
is not encoded as a hypothesis and must be proved separately before naming Serre duality. -/
def pnCoordinateDuality {N : ℕ} (hN : 0 < N) (k : ℕ) :
    HR (pnBase R N) (PNTwist R N (-(k : ℤ) - N - 1)) N ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwist R N (k : ℤ)) 0) := by
  classical
  let e : HR (pnBase R N) (PNTwist R N (k : ℤ)) 0 ≃ₗ[R] (H0Idx N k →₀ R) := by
    simpa using pn_sheafH0_equiv_finsupp (R := R) hN (k : ℤ) (by positivity)
  exact (pn_sheafHN_equiv (R := R) hN _).trans
    ((Finsupp.domLCongr (complementaryIndex N k)).trans
      ((coefficientDuality R (H0Idx N k)).trans e.dualMap))
end ArithCoh.PNSerre
