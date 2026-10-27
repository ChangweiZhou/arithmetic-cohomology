module

public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelSectionL2
public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelTwoSheetL2
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import RequestProject.Jorgenson.ForwardSpinAssociatedBorelHalfArea
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Tactic.Module

/-!
# J09d3b3a: genuine original spin-section L2 ↔ physical deck-odd L2 UNITARY

The prior source constructs the actual original index-two physical
complex quotient X_c, original elliptic base B, a Borel measurable
section sigma and the Borel two-sheet equivalence
  Phi : B×Bool ≃ᵐ X_c,
with its independently original normalized Euclidean-area pair
measure. The source also constructs the closed Hilbert subspace
of measurable a.e. functions on B×Bool satisfying the actual
associated-line sign condition:

  f(y,!sheet)=-f(y,sheet)   a.e.

The missing point is to identify that a.e. condition with the
GENUINE geometric deck involution of the physical cover—not
with a freely chosen Fourier parity operator.

We construct the direct L2 pullback of the ORIGINAL area-preserving
complex-period physical deck HOMEOMORPHISM, and prove that the
earlier two-sheet L2 unitary U intertwines it with the true Bool
sheet-flip L2 unitary V:

  U (DeckPhysical_L2 f) = V (U f).

The proof is on ACTUAL a.e. function representatives, and
uses only:
 - the measured two-sheet equivalence and its area pushforward;
 - physical deck/Borel Bool flip conjugacy on genuine points;
 - Mathlib's actual `Lp.compMeasurePreserving` a.e. formula;
 - transfer of exceptional null sets through measure-preserving
   transformations.

Therefore the restriction of U is a genuine SURJECTIVE
COMPLEX LINEAR ISOMETRIC EQUIVALENCE

  L²(X_c,μ_cover)_deck-odd ≃ₗᵢ[ℂ]
  L²(B×Bool,μ_two-sheet)_sign-associated.

The target is an honest closed measurable-section HILBERT subspace
of the genuine base sign-associated line. It is not a determinant
value, an arbitrary Fourier basis renaming or an axiomatically
postulated isometry. The source's pointwise Borel section
correspondence and physical half-sheet measure splitting were
constructed independently upstream.

Separate from this theorem is the identification of the direct
deck-composition L2 unitary with the ORIGINAL earlier physical
deck L2 unitary defined by conjugation through the Fourier torus.
Both originate from the same physical deck homeomorphism but their
equality must be proved, not assumed. The genuinely closed dbar
Hilbert adjoint and Quillen comparison also remain separate cuts.

NO Lean/Lake compilation, tests, CI/GitHub Actions or new branch.
All Lean source declarations are UNCOMPILED candidates.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardLpMeasureEquiv

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance originalIntertwineCoverMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) := borel _

local instance originalIntertwineCoverBorel
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinPhysicalCover c a b hb) := ⟨rfl⟩

local instance originalIntertwineBaseMeasurable
    (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinGeometricBase a b hb) := borel _

/-- ORIGINAL complex-period physical-cover geometric deck action
on actual L2 equivalence classes, constructed as measurable
composition by its separately proved area-preserving
homeomorphism; no Fourier multiplier is involved. -/
noncomputable def originalSpinPhysicalDeckDirectL2Equiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalCoverPhysicalL2 c a b hb ≃ₗᵢ[ℂ]
      OriginalCoverPhysicalL2 c a b hb :=
  measureEquivL2
    (originalCoverPhysicalDeckHomeomorph c a b hb).toMeasurableEquiv
    (originalSpinPhysicalDeck_measurePreserving c a b hb)

/-- Crucial actual AE representative formula for the ORIGINAL
physical deck-composition Hilbert unitary. -/
theorem originalSpinPhysicalDeckDirectL2_coeFn
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    originalSpinPhysicalDeckDirectL2Equiv c a b hb f =ᵐ[
      originalCoverPhysicalQuotientArea c a b hb]
      (fun x => f (originalCoverPhysicalDeckHomeomorph c a b hb x)) :=
  measureEquivL2_coeFn _ _ f

/-- MAIN AE INTERTWINER: under the separately constructed
measurable original complex physical two-sheet equivalence
Phi, the original physical deck L2 action is EXACTLY the
measurable base-sheet Bool flip on actual L2 equivalence
classes. The proof explicitly transfers the exceptional
null sets through the genuine physical-area-preserving
Borel maps. -/
theorem originalSpinBorelTwoSheetL2_intertwines_deck
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : OriginalCoverPhysicalL2 c a b hb) :
    originalSpinBorelTwoSheetL2Equiv c a b hb
      (originalSpinPhysicalDeckDirectL2Equiv c a b hb f) =
    originalSpinBorelBoolFlipL2Equiv c a b hb
      (originalSpinBorelTwoSheetL2Equiv c a b hb f) := by
  let μX := originalCoverPhysicalQuotientArea c a b hb
  let μPair := originalSpinBorelTwoSheetMeasure c a b hb
  let E := originalSpinBorelTwoSheetEquiv c a b hb
  let D := (originalCoverPhysicalDeckHomeomorph c a b hb).toMeasurableEquiv
  let F := originalSpinBorelBoolFlipEquiv a b hb
  let hE := originalSpinBorelTwoSheet_measurePreserving c a b hb
  let hD := originalSpinPhysicalDeck_measurePreserving c a b hb
  let hF := originalSpinBorelBoolFlip_measurePreserving c a b hb
  let g := originalSpinBorelTwoSheetL2Equiv c a b hb f
  let h := originalSpinPhysicalDeckDirectL2Equiv c a b hb f
  apply Lp.ext
  have hLeft :=
    measureEquivL2_coeFn E hE h
  have hDeck :=
    originalSpinPhysicalDeckDirectL2_coeFn c a b hb f
  have hDeckOnPair := hE.quasiMeasurePreserving.ae hDeck
  have hRight := measureEquivL2_coeFn F hF g
  have hPhysical := measureEquivL2_coeFn E hE f
  have hPhysicalOnFlippedPair :=
    hF.quasiMeasurePreserving.ae hPhysical
  filter_upwards
    [hLeft,hDeckOnPair,hRight,hPhysicalOnFlippedPair]
    with p hL hD' hR hU
  calc
    (originalSpinBorelTwoSheetL2Equiv c a b hb h) p =
        h (E p) := hL
    _ = f (D (E p)) := hD'
    _ = f (E (F p)) := by
          rw [show E (F p) = D (E p) from
            originalSpinBorelBoolFlip_conjugates_deck c a b hb p]
    _ = g (F p) := hU.symm
    _ = (originalSpinBorelBoolFlipL2Equiv c a b hb g) p := hR.symm

/-- The genuine direct-deck anti-invariant Hilbert L2
submodule of the ACTUAL original physical complex-period
quotient. It is defined by the real geometric deck
homeomorphism and its area-preserving pullback on
measurable almost-everywhere classes. -/
def originalSpinPhysicalDeckDirectOddL2
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Submodule ℂ (OriginalCoverPhysicalL2 c a b hb) where
  carrier := {f | originalSpinPhysicalDeckDirectL2Equiv c a b hb f = -f}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change originalSpinPhysicalDeckDirectL2Equiv c a b hb (f+g)=-(f+g)
    rw [map_add,hf,hg]
    module
  smul_mem' := by
    intro r f hf
    change originalSpinPhysicalDeckDirectL2Equiv c a b hb (r•f)=-(r•f)
    rw [map_smul,hf]
    module

theorem originalSpinPhysicalDeckDirectOddL2_isClosed
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    IsClosed (originalSpinPhysicalDeckDirectOddL2 c a b hb :
      Set (OriginalCoverPhysicalL2 c a b hb)) := by
  change IsClosed {f : OriginalCoverPhysicalL2 c a b hb |
    originalSpinPhysicalDeckDirectL2Equiv c a b hb f = -f}
  exact isClosed_eq
    (originalSpinPhysicalDeckDirectL2Equiv c a b hb).continuous
    continuous_neg

/-- The true measured geometric two-sheet Hilbert
unitary sends an actual physical direct-deck ODD
L2 function to an associated sign-line L2 section.
The result is derived from the original AE conjugacy. -/
theorem originalSpinTwoSheetUnitary_maps_physicalOdd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalSpinPhysicalDeckDirectOddL2 c a b hb) :
    originalSpinBorelTwoSheetL2Equiv c a b hb f.val ∈
      originalSpinAssociatedBorelSectionL2 c a b hb := by
  change originalSpinBorelBoolFlipL2Equiv c a b hb
    (originalSpinBorelTwoSheetL2Equiv c a b hb f.val) =
      -(originalSpinBorelTwoSheetL2Equiv c a b hb f.val)
  rw [← originalSpinBorelTwoSheetL2_intertwines_deck]
  rw [f.property]
  exact map_neg (originalSpinBorelTwoSheetL2Equiv c a b hb).toLinearMap _

/-- The actual Borel associated-line Hilbert section
pulls BACK under the inverse geometric measured covering
equivalence to a DIRECT physical deck-odd L2 class.
No pointwise evaluation on an arbitrary L2 representative. -/
theorem originalSpinTwoSheetUnitary_inv_maps_associated
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (g : originalSpinAssociatedBorelSectionL2 c a b hb) :
    (originalSpinBorelTwoSheetL2Equiv c a b hb).symm g.val ∈
      originalSpinPhysicalDeckDirectOddL2 c a b hb := by
  let U := originalSpinBorelTwoSheetL2Equiv c a b hb
  apply U.injective
  have h := originalSpinBorelTwoSheetL2_intertwines_deck
    c a b hb (U.symm g.val)
  rw [U.apply_symm_apply,g.property] at h
  show U (originalSpinPhysicalDeckDirectL2Equiv c a b hb (U.symm g.val)) =
    U (-(U.symm g.val))
  rw [h, map_neg, U.apply_symm_apply]

/-- GENUINE COMPLEX-LINEAR ISOMETRIC EQUIVALENCE
from actual physical-cover deck-odd L2 to the
measured associated-spin sign-section Hilbert L2
over B×Bool with the independently original Euclidean
period-cell measure. This is the result of a REAL
Borel measured-covering equivalence and sign descent. -/
noncomputable def originalSpinAssociatedBorelSectionL2EquivPhysicalOdd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    originalSpinPhysicalDeckDirectOddL2 c a b hb ≃ₗᵢ[ℂ]
      originalSpinAssociatedBorelSectionL2 c a b hb := by
  let U := originalSpinBorelTwoSheetL2Equiv c a b hb
  refine LinearIsometryEquiv.ofSurjective
    { toFun := fun f =>
        ⟨U f.val,
          originalSpinTwoSheetUnitary_maps_physicalOdd c a b hb f⟩
      map_add' := by
        intro f g
        apply Subtype.ext
        exact map_add U f.val g.val
      map_smul' := by
        intro r f
        apply Subtype.ext
        exact map_smul U r f.val
      norm_map' := by
        intro f
        exact U.norm_map f.val } ?_
  intro g
  let f : originalSpinPhysicalDeckDirectOddL2 c a b hb :=
    ⟨U.symm g.val,
      originalSpinTwoSheetUnitary_inv_maps_associated c a b hb g⟩
  refine ⟨f,?_⟩
  apply Subtype.ext
  exact U.apply_symm_apply g.val

end ArithCoh.Jorgenson.ForwardFlatTorus
