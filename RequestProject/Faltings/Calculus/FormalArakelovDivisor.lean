module

public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Real.Basic

@[expose] public section

/-!
# Faltings (1984), §2: formal Arakelov divisors before intersection theory

The printed definition on pp. 389–390 is D=D_f+D_∞, with integral
coefficients on the finite Weil divisors and real coefficients on the
symbols F_v at infinite places.

The prior Calculus.ArithmeticSurface interface models "divisors" as an
ARBITRARY REAL VECTOR SPACE, which is NOT the actual integral/real
coefficient distinction of this definition.

Here the underlying abelian group is explicitly the product of:
  (a) finitely supported ℤ-valued functions on codimension-one points,
  (b) real functions on the chosen archimedean place index.
The finite support and coefficient ring are encoded in the types.
There is deliberately NO blanket ℝ-module instance: real scalar
multiplication on an integral Weil divisor is generally undefined.

The index Prime must eventually be instantiated with the actual
codimension-one points of an arithmetic surface scheme. This module
does not construct the scheme, the Cartier/Weil comparison, Green
metrics, principal divisors or intersection pairings.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

universe u v

/-- The *formal sum* underlying a finite Weil divisor, with honest
integral multiplicities and finite support. -/
abbrev FiniteWeilFormal (Prime : Type u) := Prime →₀ ℤ

/-- The formal Arakelov divisor group, without incorrectly imposing
real-vector-space structure on the integral finite divisor component. -/
abbrev FormalArakelovDivisor (Prime : Type u) (InfinitePlace : Type v) :=
  FiniteWeilFormal Prime × (InfinitePlace → ℝ)

/-- Inclusion of the ordinary integral finite Weil-divisor formal sums. -/
def includeFinite (Prime : Type u) (InfinitePlace : Type v)
    (d : FiniteWeilFormal Prime) :
    FormalArakelovDivisor Prime InfinitePlace :=
  (d, 0)

/-- Inclusion of arbitrary real archimedean fibre coefficients. -/
def includeInfinite (Prime : Type u) (InfinitePlace : Type v)
    (r : InfinitePlace → ℝ) :
    FormalArakelovDivisor Prime InfinitePlace :=
  (0, r)

/-- The literal split D=D_f+D_∞, not a supplied decomposition axiom. -/
theorem formalArakelov_decompose
    (Prime : Type u) (InfinitePlace : Type v)
    (D : FormalArakelovDivisor Prime InfinitePlace) :
    includeFinite Prime InfinitePlace D.1 +
      includeInfinite Prime InfinitePlace D.2 = D := by
  cases D with
  | mk d r => simp [includeFinite, includeInfinite]

/-- The two summands are independent: if the purely finite and
purely archimedean divisors coincide, both must vanish. -/
theorem formalArakelov_finite_eq_infinite_iff
    (Prime : Type u) (InfinitePlace : Type v)
    (d : FiniteWeilFormal Prime) (r : InfinitePlace → ℝ) :
    includeFinite Prime InfinitePlace d =
      includeInfinite Prime InfinitePlace r ↔ d = 0 ∧ r = 0 := by
  constructor
  · intro h
    have hd := congrArg Prod.fst h
    have hr := congrArg Prod.snd h
    exact ⟨by simpa only [includeFinite, includeInfinite] using hd,
      by simpa only [includeFinite, includeInfinite] using hr.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A single finite prime Weil component with multiplicity one. -/
def finitePrime (Prime : Type u) (InfinitePlace : Type v)
    (p : Prime) :
    FormalArakelovDivisor Prime InfinitePlace :=
  includeFinite Prime InfinitePlace (Finsupp.single p (1 : ℤ))

/-- A single archimedean fibre symbol with arbitrary REAL coefficient. -/
def infiniteFibre (Prime : Type u) (InfinitePlace : Type v)
    [DecidableEq InfinitePlace] (v : InfinitePlace) (c : ℝ) :
    FormalArakelovDivisor Prime InfinitePlace :=
  includeInfinite Prime InfinitePlace (fun w => if w = v then c else 0)

/-- The archimedean coefficient is the requested real number. -/
theorem infiniteFibre_at_self
    (Prime : Type u) (InfinitePlace : Type v)
    [DecidableEq InfinitePlace] (v : InfinitePlace) (c : ℝ) :
    (infiniteFibre Prime InfinitePlace v c).2 v = c := by
  simp [infiniteFibre, includeInfinite]

end ArithCoh.Faltings.Calculus
