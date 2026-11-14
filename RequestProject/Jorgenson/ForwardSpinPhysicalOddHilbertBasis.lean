module

public import RequestProject.Jorgenson.ForwardSpinPhysicalOddFourierBasis
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Tactic.FinCases

/-!
Completeness is derived on the original physical quotient and its
actual geometric deck-odd subspace, using the existing original full
Fourier Hilbert basis and the genuine deck unitary.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The actual parity/shear odd indices are distinct. -/
theorem originalSpinPhysicalOddFourierIndex_injective
    (c : SpinDoubleCoverKind) :
    Function.Injective (originalSpinPhysicalOddFourierIndex c) := by
  intro p q h
  have hp : (Sum.inr p : Sum (ℤ × ℤ) (ℤ × ℤ)) = Sum.inr q := by
    apply (spinDoubleCoverParityEquiv c).injective
    apply Prod.ext
    · simpa [originalSpinPhysicalOddFourierIndex] using congrFun h 0
    · simpa [originalSpinPhysicalOddFourierIndex] using congrFun h 1
  exact Sum.inr_injective hp

/-- The actual odd vectors inherit orthonormality from the original
complete physical quotient Fourier basis. -/
theorem originalSpinPhysicalOddFourierBasis_orthonormal
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Orthonormal ℂ (originalSpinPhysicalOddFourierBasis c a b hb) := by
  classical
  have h := (originalCoverPhysicalFourierBasis c a b hb).orthonormal.comp
    (originalSpinPhysicalOddFourierIndex c)
    (originalSpinPhysicalOddFourierIndex_injective c)
  rw [orthonormal_iff_ite] at h ⊢
  intro p q
  exact h p q

/-- Orthogonality to all genuine odd modes forces the original odd
vector to vanish. Even coefficients vanish by the geometric unitary;
the parity equivalence covers every full physical Fourier index. -/
theorem originalSpinPhysicalOddFourierBasis_orthogonal_eq_bot
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (Submodule.span ℂ
      (Set.range (originalSpinPhysicalOddFourierBasis c a b hb)))ᗮ = ⊥ := by
  classical
  apply le_antisymm ?_ bot_le
  intro x hx
  have hcoeff (k : FlatTorusFrequency) :
      inner ℂ (originalCoverPhysicalFourierBasis c a b hb k) x.val = 0 := by
    obtain ⟨q, hq⟩ := (spinDoubleCoverParityEquiv c).surjective (k 0, k 1)
    cases q with
    | inl p =>
        have hs : spinCoverDeckSign c (k 0, k 1) = 1 := by
          rw [← hq]
          exact spinCoverDeckSign_even c p
        have hd := (originalCoverPhysicalDeckL2Equiv c a b hb).inner_map_map
          (originalCoverPhysicalFourierBasis c a b hb k) x.val
        rw [originalCoverPhysicalDeckL2_fourier, hs, one_smul,
          x.property, inner_neg_right] at hd
        exact CharZero.neg_eq_self_iff.mp hd
    | inr p =>
        have hk : originalSpinPhysicalOddFourierIndex c p = k := by
          funext i
          fin_cases i
          · simpa [originalSpinPhysicalOddFourierIndex] using congrArg Prod.fst hq
          · simpa [originalSpinPhysicalOddFourierIndex] using congrArg Prod.snd hq
        rw [← hk]
        exact (Submodule.mem_orthogonal _ x).mp hx
          (originalSpinPhysicalOddFourierBasis c a b hb p)
          (Submodule.subset_span ⟨p, rfl⟩)
  have hx0 : x.val = 0 := by
    apply (originalCoverPhysicalFourierBasis c a b hb).repr.injective
    apply lp.ext
    funext k
    simpa only [HilbertBasis.repr_apply_apply, inner_zero_right] using hcoeff k
  exact (Submodule.mem_bot ℂ).mpr (Subtype.ext hx0)

/-- A bundled complete Hilbert basis on the actual original physical
odd subspace; completeness is proved, not an added input field. -/
def originalSpinPhysicalOddHilbertBasis
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    HilbertBasis (ℤ × ℤ) ℂ (originalCoverPhysicalOddL2 c a b hb) := by
  letI : IsClosed (originalCoverPhysicalOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) :=
    originalCoverPhysicalOddL2_isClosed c a b hb
  exact HilbertBasis.mkOfOrthogonalEqBot
    (originalSpinPhysicalOddFourierBasis_orthonormal c a b hb)
    (originalSpinPhysicalOddFourierBasis_orthogonal_eq_bot c a b hb)

/-- The complete basis has exactly the already defined original odd
modes as its vectors, with no new spectral representatives chosen. -/
theorem originalSpinPhysicalOddHilbertBasis_apply
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) (p : ℤ × ℤ) :
    originalSpinPhysicalOddHilbertBasis c a b hb p =
      originalSpinPhysicalOddFourierBasis c a b hb p := by
  letI : IsClosed (originalCoverPhysicalOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) :=
    originalCoverPhysicalOddL2_isClosed c a b hb
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (originalSpinPhysicalOddFourierBasis_orthonormal c a b hb)
    (originalSpinPhysicalOddFourierBasis_orthogonal_eq_bot c a b hb)) p

end ArithCoh.Jorgenson.ForwardFlatTorus
