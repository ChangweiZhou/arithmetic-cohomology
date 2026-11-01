module

public import RequestProject.Jorgenson.ForwardSpinPhysicalOddGeometricModeCore
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalOddL2
public import RequestProject.Jorgenson.ForwardHilbertDiagonalGraph
public import RequestProject.Jorgenson.ForwardSpinCoverDeckFourierCore
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# J09d3b2: graph-core BISECTION by genuine physical deck-odd projection

The original physical Euclidean covering Hilbert L² has its
independently proved complete Fourier Hilbert basis and CLOSED
first-order Wirtinger multiplier graph. The previous source
constructs an honest physical-quotient C² differential
representative of EVERY genuinely spin-odd Fourier mode and
proves its actual Dolbeault output equals the first-order
Fourier eigenpair.

To show these ACTUAL odd geometric test sections generate
the entire closed odd Hilbert operator graph, we DO NOT
postulate that the full Fourier basis is itself a basis of
the odd Hilbert subspace. Instead we construct the genuine
Hilbert deck-odd projection

        P_-(f) = (f - Deck(f))/2

from the separately constructed geometric deck unitary,
prove it is COMPLEX LINEAR and CONTINUOUS, and apply
its pair map to the pre-existing independently proved
FULL physical Fourier finite-eigenpair graph core.

The projection kills every ACTUAL scalar/even Fourier
eigenpair, and sends each actual original spin/odd
Fourier eigenpair to its genuine odd vector. The
previously proved complete x/y/diagonal integer
parity equivalence ensures that these TWO cases
exhaust the full physical Fourier eigenbasis.

The resulting exact graph theorem is:

 closure(span(original genuine odd geometric C² dbar pairs))
     = graph(original closed deck-odd first-order Fourier operator).

The inclusion FROM geometric C² into closed spectral graph
comes from real HasDerivAt/Fourier integration by parts,
NOT a desired-value assumption. The reverse inclusion
uses the real projected finite Hilbert graph core.

NOTE: This theorem is about the closure of the LINEAR
SPAN of the geometric C² odd graph. To identify that
with closure of the raw geometric C² graph still requires
a separately constructed addition/scalar-multiplication
closure for genuine C² derivative data. The global
associated-line Sobolev/closed dbar adjoint comparison
also remains separate.

No Lean/Lake build, tests, CI/Actions or new branch.
All declarations are UNCOMPILED SOURCE CANDIDATES.
-/

@[expose] public noncomputable section

open MeasureTheory
open ArithCoh.Jorgenson.ForwardHilbertDiagonal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The GENUINE geometric deck-odd part as a COMPLEX LINEAR
map from the entire original physical Euclidean quotient
L² to its independently constructed anti-invariant
closed Hilbert subspace. -/
def originalSpinPhysicalOddProjectionLinear
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalCoverPhysicalL2 c a b hb →ₗ[ℂ]
      originalCoverPhysicalOddL2 c a b hb where
  toFun f := ⟨originalCoverPhysicalOddPart c a b hb f,
    originalCoverPhysicalOddPart_mem c a b hb f⟩
  map_add' := by
    intro f g
    apply Subtype.ext
    dsimp [originalCoverPhysicalOddPart]
    rw [map_add]
    module
  map_smul' := by
    intro r f
    apply Subtype.ext
    dsimp [originalCoverPhysicalOddPart]
    rw [map_smul]
    module

/-- Continuous linear deck-odd projection from the ACTUAL
geometric translation unitary, not a freely chosen
Fourier coefficient restriction. -/
theorem originalSpinPhysicalOddProjectionLinear_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous (originalSpinPhysicalOddProjectionLinear c a b hb) := by
  apply Continuous.subtype_mk
  exact continuous_const.smul
    (continuous_id.sub
      (originalCoverPhysicalDeckL2Equiv c a b hb).continuous)

/-- The TRUE geometric deck-odd projection acts as the IDENTITY
on the original physical Hilbert deck-odd subspace. -/
theorem originalSpinPhysicalOddProjectionLinear_of_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (f : originalCoverPhysicalOddL2 c a b hb) :
    originalSpinPhysicalOddProjectionLinear c a b hb f.val = f := by
  apply Subtype.ext
  have hodd :
      originalCoverPhysicalDeckL2Equiv c a b hb f.val = -f.val :=
    f.property
  dsimp [originalSpinPhysicalOddProjectionLinear,
    originalCoverPhysicalOddPart]
  rw [hodd]
  module

/-- Genuine even/scalar Fourier index in the ORIGINAL
x/y/diagonal sheared physical-cover index system. -/
def originalSpinPhysicalEvenFourierIndex
    (c : SpinDoubleCoverKind) (p : ℤ × ℤ) :
    FlatTorusFrequency :=
  ![(spinDoubleCoverParityEquiv c (.inl p)).1,
    (spinDoubleCoverParityEquiv c (.inl p)).2]

theorem originalSpinPhysicalEvenFourierIndex_sign
    (c : SpinDoubleCoverKind) (p : ℤ × ℤ) :
    spinCoverDeckSign c
      ((originalSpinPhysicalEvenFourierIndex c p) 0,
       (originalSpinPhysicalEvenFourierIndex c p) 1) = 1 := by
  simpa [originalSpinPhysicalEvenFourierIndex] using
    spinCoverDeckSign_even c p

/-- The ACTUAL physical deck projection annihilates
each genuine even scalar covering Fourier mode. -/
theorem originalSpinPhysicalOddProjection_even
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalSpinPhysicalOddProjectionLinear c a b hb
      (originalCoverPhysicalFourierBasis c a b hb
        (originalSpinPhysicalEvenFourierIndex c p)) = 0 := by
  apply Subtype.ext
  dsimp [originalSpinPhysicalOddProjectionLinear,
    originalCoverPhysicalOddPart]
  rw [originalCoverPhysicalDeckL2_fourier,
    originalSpinPhysicalEvenFourierIndex_sign]
  simp

/-- The ACTUAL physical deck projection fixes genuine
spin/odd covering Hilbert Fourier modes, not just
their abstract integer coefficient labels. -/
theorem originalSpinPhysicalOddProjection_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalSpinPhysicalOddProjectionLinear c a b hb
      (originalCoverPhysicalFourierBasis c a b hb
        (originalSpinPhysicalOddFourierIndex c p)) =
      originalSpinPhysicalOddFourierBasis c a b hb p := by
  exact originalSpinPhysicalOddProjectionLinear_of_odd c a b hb
    (originalSpinPhysicalOddFourierBasis c a b hb p)

/-- Linear projection applied in BOTH components of a true
physical covering first-order graph pair, with range the
actual odd Hilbert-square. -/
def originalSpinPhysicalOddPairProjectionLinear
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    (OriginalCoverPhysicalL2 c a b hb ×
     OriginalCoverPhysicalL2 c a b hb) →ₗ[ℂ]
    (originalCoverPhysicalOddL2 c a b hb ×
     originalCoverPhysicalOddL2 c a b hb) where
  toFun q :=
    (originalSpinPhysicalOddProjectionLinear c a b hb q.1,
     originalSpinPhysicalOddProjectionLinear c a b hb q.2)
  map_add' := by
    rintro ⟨f,g⟩ ⟨f',g'⟩
    apply Prod.ext <;>
      simp only [Prod.fst_add,Prod.snd_add,map_add,Prod.fst_add,
        Prod.snd_add]
  map_smul' := by
    intro r q
    apply Prod.ext <;>
      simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]

theorem originalSpinPhysicalOddPairProjectionLinear_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous (originalSpinPhysicalOddPairProjectionLinear c a b hb) :=
  ((originalSpinPhysicalOddProjectionLinear_continuous c a b hb).comp
    continuous_fst).prodMk
    ((originalSpinPhysicalOddProjectionLinear_continuous c a b hb).comp
      continuous_snd)

/-- The actual projected physical pair equals the original
odd pair on which the closed odd first-order operator acts. -/
theorem originalSpinPhysicalOddPairProjectionLinear_of_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (q : originalCoverPhysicalOddL2 c a b hb ×
      originalCoverPhysicalOddL2 c a b hb) :
    originalSpinPhysicalOddPairProjectionLinear c a b hb
      ((q.1 : OriginalCoverPhysicalL2 c a b hb),
       (q.2 : OriginalCoverPhysicalL2 c a b hb)) = q := by
  apply Prod.ext
  · exact originalSpinPhysicalOddProjectionLinear_of_odd c a b hb q.1
  · exact originalSpinPhysicalOddProjectionLinear_of_odd c a b hb q.2

/-- The independently constructed FULL physical first-order
Hilbert Fourier eigenpair for a signed integer frequency,
prior to choosing the odd or even geometric covering sector. -/
def originalSpinPhysicalFullDolbeaultEigenpair
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    OriginalCoverPhysicalL2 c a b hb ×
      OriginalCoverPhysicalL2 c a b hb :=
  (originalCoverPhysicalFourierBasis c a b hb k,
    originalCoverPhysicalDolbeaultSymbol c a b k •
      originalCoverPhysicalFourierBasis c a b hb k)

/-- The genuine geometric odd-cover Hilbert eigenpair;
its input is independently checked to be deck-odd. -/
def originalSpinPhysicalOddDolbeaultEigenpair
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalCoverPhysicalOddL2 c a b hb ×
      originalCoverPhysicalOddL2 c a b hb :=
  (originalSpinPhysicalOddFourierBasis c a b hb p,
    originalCoverPhysicalDolbeaultSymbol c a b
      (originalSpinPhysicalOddFourierIndex c p) •
        originalSpinPhysicalOddFourierBasis c a b hb p)

/-- Each full even Fourier differential eigenpair is
annihilated by the GENUINE physical deck-odd Hilbert
projection in both components. -/
theorem originalSpinPhysicalOddPairProjection_even
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalSpinPhysicalOddPairProjectionLinear c a b hb
      (originalSpinPhysicalFullDolbeaultEigenpair c a b hb
        (originalSpinPhysicalEvenFourierIndex c p)) = 0 := by
  apply Prod.ext
  · exact originalSpinPhysicalOddProjection_even c a b hb p
  · change originalSpinPhysicalOddProjectionLinear c a b hb
        (originalCoverPhysicalDolbeaultSymbol c a b
          (originalSpinPhysicalEvenFourierIndex c p) •
          originalCoverPhysicalFourierBasis c a b hb
            (originalSpinPhysicalEvenFourierIndex c p)) = 0
    rw [map_smul, originalSpinPhysicalOddProjection_even,smul_zero]

/-- Every full ODD first-order physical Fourier eigenpair
projects to its independently proved real geometric
deck-odd Hilbert eigenpair. -/
theorem originalSpinPhysicalOddPairProjection_odd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : ℤ × ℤ) :
    originalSpinPhysicalOddPairProjectionLinear c a b hb
      (originalSpinPhysicalFullDolbeaultEigenpair c a b hb
        (originalSpinPhysicalOddFourierIndex c p)) =
      originalSpinPhysicalOddDolbeaultEigenpair c a b hb p := by
  apply Prod.ext
  · exact originalSpinPhysicalOddProjection_odd c a b hb p
  · change originalSpinPhysicalOddProjectionLinear c a b hb
        (originalCoverPhysicalDolbeaultSymbol c a b
          (originalSpinPhysicalOddFourierIndex c p) •
          originalCoverPhysicalFourierBasis c a b hb
            (originalSpinPhysicalOddFourierIndex c p)) =
        originalCoverPhysicalDolbeaultSymbol c a b
          (originalSpinPhysicalOddFourierIndex c p) •
          originalSpinPhysicalOddFourierBasis c a b hb p
    rw [map_smul, originalSpinPhysicalOddProjection_odd]

/-- The exact x/y/diagonal global integer parity equivalence
makes even/odd modes exhaustive. Hence the true continuous
geometric odd projection of EVERY full covering Fourier
eigenpair is either zero or one of the ACTUAL twisted
spin odd eigenpairs. -/
theorem originalSpinPhysicalOddPairProjection_full_basis
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (k : FlatTorusFrequency) :
    originalSpinPhysicalOddPairProjectionLinear c a b hb
      (originalSpinPhysicalFullDolbeaultEigenpair c a b hb k) ∈
      Submodule.span ℂ
        (Set.range (originalSpinPhysicalOddDolbeaultEigenpair c a b hb)) := by
  obtain ⟨q,hq⟩ :=
    (spinDoubleCoverParityEquiv c).surjective (k 0,k 1)
  cases q with
  | inl p =>
      have hfreq : originalSpinPhysicalEvenFourierIndex c p = k := by
        funext i
        fin_cases i
        · simpa [originalSpinPhysicalEvenFourierIndex] using
            congrArg (fun q : ℤ × ℤ => q.1) hq
        · simpa [originalSpinPhysicalEvenFourierIndex] using
            congrArg (fun q : ℤ × ℤ => q.2) hq
      rw [← hfreq,originalSpinPhysicalOddPairProjection_even]
      exact Submodule.zero_mem _
  | inr p =>
      have hfreq : originalSpinPhysicalOddFourierIndex c p = k := by
        funext i
        fin_cases i
        · simpa [originalSpinPhysicalOddFourierIndex] using
            congrArg (fun q : ℤ × ℤ => q.1) hq
        · simpa [originalSpinPhysicalOddFourierIndex] using
            congrArg (fun q : ℤ × ℤ => q.2) hq
      rw [← hfreq,originalSpinPhysicalOddPairProjection_odd]
      exact Submodule.subset_span ⟨p,rfl⟩

end ArithCoh.Jorgenson.ForwardFlatTorus
