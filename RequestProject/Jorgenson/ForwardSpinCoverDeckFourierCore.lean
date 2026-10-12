module

public import RequestProject.Jorgenson.ForwardSpinCoverThreeTwistedEta
public import RequestProject.Jorgenson.ForwardSpinCoverHeatDirectSum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

/-!
# Original index-two covering DECK involution and twisted Fourier core

Beyond eta-valued spectral sums, the geometric spin comparison must
identify the anti-invariant covering functions with the base twisted
spin line and its closed differential operator.

The previously proved x/y/diagonal parity/shear equivalences supply
the true finite-frequency deck grading. We construct it here as an
involution on the ORIGINAL covering Fourier coefficient carrier.
The +1 eigensector is exactly the scalar base lattice; the -1
eigensector is exactly the matching nontrivial spin Fourier lattice.

The ORIGINAL covering eigenvalue multiplier is block diagonal for
that grading. Source proofs give explicit scalar/twisted coefficient
lifts and their intertwining identities for all signed Fourier
indices. The remaining frontier is to extend the core maps to
genuine unitary L2 maps, construct/identify the closed twisted
Dolbeault/Laplacian graph, and compare the canonical Quillen frame.

This module explicitly does NOT claim a completed L2 or
Quillen line identification. No Lean/Lake/CI. Uncompiled source.
-/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The actual deck character of an index-two covering on its
ORIGINAL Fourier lattice, using the constructed integral
parity/shear inverse, not a freely specified ±1 character. -/
def spinCoverDeckSign (c : SpinDoubleCoverKind)
    (p : ℤ × ℤ) : ℂ :=
  match (spinDoubleCoverParityEquiv c).symm p with
  | .inl _ => 1
  | .inr _ => -1

theorem spinCoverDeckSign_even (c : SpinDoubleCoverKind)
    (p : ℤ × ℤ) :
    spinCoverDeckSign c (spinDoubleCoverParityEquiv c (.inl p)) = 1 := by
  simp [spinCoverDeckSign]

theorem spinCoverDeckSign_odd (c : SpinDoubleCoverKind)
    (p : ℤ × ℤ) :
    spinCoverDeckSign c (spinDoubleCoverParityEquiv c (.inr p)) = -1 := by
  simp [spinCoverDeckSign]

/-- Fourier-deck involution acts on the actual entire signed
covering Fourier coefficient carrier, before any L2 completion. -/
def spinCoverDeckAction (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p => spinCoverDeckSign c p * f p

theorem spinCoverDeckAction_involutive
    (c : SpinDoubleCoverKind) (f : ℤ × ℤ → ℂ) :
    spinCoverDeckAction c (spinCoverDeckAction c f) = f := by
  funext p
  obtain ⟨q,rfl⟩ := (spinDoubleCoverParityEquiv c).surjective p
  cases q with
  | inl q =>
      simp [spinCoverDeckAction,spinCoverDeckSign_even]
  | inr q =>
      simp [spinCoverDeckAction,spinCoverDeckSign_odd]

/-- Actual even-sector lift, with all Fourier coefficients placed
on the true even covering frequency lattice. -/
def originalCoverScalarCoeffLift (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p =>
    match (spinDoubleCoverParityEquiv c).symm p with
    | .inl q => f q
    | .inr _ => 0

/-- Actual anti-invariant spin-sector lift, with its original
x/y/diagonal integer shearing retained through the equivalence. -/
def originalCoverSpinCoeffLift (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p =>
    match (spinDoubleCoverParityEquiv c).symm p with
    | .inl _ => 0
    | .inr q => f q

theorem originalCoverScalarCoeffLift_even (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    originalCoverScalarCoeffLift c f
      (spinDoubleCoverParityEquiv c (.inl p)) = f p := by
  simp [originalCoverScalarCoeffLift]

theorem originalCoverScalarCoeffLift_odd (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    originalCoverScalarCoeffLift c f
      (spinDoubleCoverParityEquiv c (.inr p)) = 0 := by
  simp [originalCoverScalarCoeffLift]

theorem originalCoverSpinCoeffLift_even (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    originalCoverSpinCoeffLift c f
      (spinDoubleCoverParityEquiv c (.inl p)) = 0 := by
  simp [originalCoverSpinCoeffLift]

theorem originalCoverSpinCoeffLift_odd (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    originalCoverSpinCoeffLift c f
      (spinDoubleCoverParityEquiv c (.inr p)) = f p := by
  simp [originalCoverSpinCoeffLift]

/-- Every scalar coefficient lift is +1 under the TRUE deck
involution. No topological statement about L2 is made yet. -/
theorem originalCoverScalarCoeffLift_deck_even
    (c : SpinDoubleCoverKind) (f : ℤ × ℤ → ℂ) :
    spinCoverDeckAction c (originalCoverScalarCoeffLift c f) =
      originalCoverScalarCoeffLift c f := by
  funext p
  obtain ⟨q,rfl⟩ := (spinDoubleCoverParityEquiv c).surjective p
  cases q with
  | inl q =>
      simp [spinCoverDeckAction,spinCoverDeckSign_even,
        originalCoverScalarCoeffLift_even]
  | inr q =>
      simp [spinCoverDeckAction,spinCoverDeckSign_odd,
        originalCoverScalarCoeffLift_odd]

/-- Every original twisted coefficient lift is -1 under the
deck involution, including BOTH half-shifts for diagonal cover. -/
theorem originalCoverSpinCoeffLift_deck_odd
    (c : SpinDoubleCoverKind) (f : ℤ × ℤ → ℂ) :
    spinCoverDeckAction c (originalCoverSpinCoeffLift c f) =
      -originalCoverSpinCoeffLift c f := by
  funext p
  obtain ⟨q,rfl⟩ := (spinDoubleCoverParityEquiv c).surjective p
  cases q with
  | inl q =>
      simp [spinCoverDeckAction,spinCoverDeckSign_even,
        originalCoverSpinCoeffLift_even]
  | inr q =>
      simp [spinCoverDeckAction,spinCoverDeckSign_odd,
        originalCoverSpinCoeffLift_odd]

/-- Pull back literal even/odd coefficients along the ACTUAL
global integer parity equivalence. -/
def originalCoverScalarCoeffRestriction (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p => f (spinDoubleCoverParityEquiv c (.inl p))

def originalCoverSpinCoeffRestriction (c : SpinDoubleCoverKind)
    (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p => f (spinDoubleCoverParityEquiv c (.inr p))

/-- Reconstruction of arbitrary original cover Fourier coefficients
as the direct sum of its actual scalar and spin sectors. -/
theorem originalCoverCoeff_even_add_odd
    (c : SpinDoubleCoverKind) (f : ℤ × ℤ → ℂ) :
    originalCoverScalarCoeffLift c
      (originalCoverScalarCoeffRestriction c f) +
    originalCoverSpinCoeffLift c
      (originalCoverSpinCoeffRestriction c f) = f := by
  funext p
  obtain ⟨q,rfl⟩ := (spinDoubleCoverParityEquiv c).surjective p
  cases q with
  | inl q =>
      simp [originalCoverScalarCoeffLift_even,
        originalCoverSpinCoeffLift_even,
        originalCoverScalarCoeffRestriction]
  | inr q =>
      simp [originalCoverScalarCoeffLift_odd,
        originalCoverSpinCoeffLift_odd,
        originalCoverSpinCoeffRestriction]

/-- Original COVER eigenvalue multiplier, taken from the
differentiated Fourier Laplacian rather than a target spin value. -/
def originalCoverEigenMultiplier (c : SpinDoubleCoverKind)
    (a b : ℝ) (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p => (spinDoubleCoverIndexEigenvalue c a b p : ℂ) * f p

def originalScalarEigenMultiplier (a b : ℝ)
    (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p => (spinHalfEigenvalue a b false false p.1 p.2 : ℂ) * f p

def originalSpinEigenMultiplier (c : SpinDoubleCoverKind)
    (a b : ℝ) (f : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  fun p => (spinHalfEigenvalue a b (spinCoverEpsilon c)
      (spinCoverDelta c) p.1 p.2 : ℂ) * f p

/-- The actual ORIGINAL cover differential spectrum intertwines
with the base scalar Fourier operator on the even core. -/
theorem originalCoverScalarLift_intertwines
    (c : SpinDoubleCoverKind) (a b : ℝ) (f : ℤ × ℤ → ℂ) :
    originalCoverEigenMultiplier c a b
      (originalCoverScalarCoeffLift c f) =
    originalCoverScalarCoeffLift c
      (originalScalarEigenMultiplier a b f) := by
  funext p
  obtain ⟨q,rfl⟩ := (spinDoubleCoverParityEquiv c).surjective p
  cases q with
  | inl q =>
      rw [originalCoverEigenMultiplier,
        originalCoverScalarCoeffLift_even,
        originalCoverScalarCoeffLift_even]
      simpa only [originalScalarEigenMultiplier,
        spinDoubleCoverIndexEigenvalue] using
        congrArg (fun z : ℝ => (z : ℂ) * f q)
          (spinDoubleCoverEven_mode c a b q)
  | inr q =>
      simp [originalCoverEigenMultiplier,
        originalCoverScalarCoeffLift_odd]

/-- The actual ORIGINAL cover differential spectrum intertwines
with the NONTRIVIAL twisted Fourier operator on the odd core.
This is a genuine algebraic graph input for the future closed L2
unitary comparison, not a claim of having constructed that closure. -/
theorem originalCoverSpinLift_intertwines
    (c : SpinDoubleCoverKind) (a b : ℝ) (f : ℤ × ℤ → ℂ) :
    originalCoverEigenMultiplier c a b
      (originalCoverSpinCoeffLift c f) =
    originalCoverSpinCoeffLift c
      (originalSpinEigenMultiplier c a b f) := by
  funext p
  obtain ⟨q,rfl⟩ := (spinDoubleCoverParityEquiv c).surjective p
  cases q with
  | inl q =>
      simp [originalCoverEigenMultiplier,
        originalCoverSpinCoeffLift_even]
  | inr q =>
      rw [originalCoverEigenMultiplier,
        originalCoverSpinCoeffLift_odd,
        originalCoverSpinCoeffLift_odd]
      simpa only [originalSpinEigenMultiplier,
        spinDoubleCoverIndexEigenvalue] using
        congrArg (fun z : ℝ => (z : ℂ) * f q)
          (spinDoubleCoverOdd_mode c a b q)

end ArithCoh.Jorgenson.ForwardFlatTorus
