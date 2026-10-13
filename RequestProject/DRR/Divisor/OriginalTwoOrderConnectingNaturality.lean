module

public import RequestProject.DRR.Divisor.OriginalTwoOrderStrictFiniteQuotient
public import RequestProject.DRR.InsertionMaps.Connecting
public import Mathlib.Algebra.Module.SnakeLemma

/-!
# R29: ACTUAL Snake connecting map naturality for strict two-term exact diagrams

The original nonacyclic obstruction to canceling an ambient-H0 map is
the genuine connecting homomorphism

  δ : H0(total Cartier quotient) -> H1(original double kernel).

Its compatibility with an E/F↔F/E quotient transition cannot be
established by a rank equality or by assuming that δ=0.

This module proves a GENERIC genuine R-linear naturality theorem for
the existing original `ExactTwoTerm.connecting` (which uses PINNED
Mathlib `SnakeLemma.δ'`) under maps of exact two-term rows.

Given TRUE chain maps a,b,c and STRICT row squares on their actual
degree-zero injections/quotients and degree-one injections,
the naturality statement is

       F.connecting ∘ c.H0map = a.H1map ∘ E.connecting.

The proof directly uses PINNED `SnakeLemma.δ'_eq`: for a
cycle x select the existing original E.row0 section and the
E.extensionMap witness of its connecting class. Its images
under b and a form exactly the needed original F lifting
and degree-one witness by the STRICT squares. No H1
acyclicity, generic-fibre reduction or source/quotient
projectivity is assumed.

We then apply the lemma to the ACTUAL finite
E/F and F/E original double-Cartier `ExactTwoTerm`
filtrations. The original source comparison is the
genuine lifted double-kernel model map, the ambient
comparison is the homotopy-STRICT finite map from
this iteration, and the quotient comparison is the
forced FULL DEGREE-ZERO map descended from its
strict original kernel square.

This yields a true source-level equality of connecting
maps on ALL original quotient H0 classes, including the
classes not hit by ambient H0 and all integral H1 torsion.
It closes the precise R28 'connecting-class preservation'
leaf for the newly induced STRICT quotient comparison.
It does NOT by itself identify that map with the
theta-corrected geometric quotient transition on
the whole quotient or compute its determinant/Koszul sign.

UNCOMPILED source candidates. No kernel/axiom audits.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type*}
  {D0 D1 T0 T1 U0 U1 : Type*}
  [AddCommGroup A0] [Module R A0]
  [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]
  [AddCommGroup D0] [Module R D0]
  [AddCommGroup D1] [Module R D1]
  [AddCommGroup T0] [Module R T0]
  [AddCommGroup T1] [Module R T1]
  [AddCommGroup U0] [Module R U0]
  [AddCommGroup U1] [Module R U1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1}
  {dC : C0 →ₗ[R] C1} {dD : D0 →ₗ[R] D1}
  {dT : T0 →ₗ[R] T1} {dU : U0 →ₗ[R] U1}

/-- The ORIGINAL integral Snake connecting maps are genuinely natural
for STRICT diagrams of actual short exact TWO-TERM complexes.

Three of the four possible degreewise row squares are enough:
the first-inclusion squares in both degrees and the quotient
square in degree zero. The fourth quotient square is not
used in the element chase (but c is still a true chain map).
The original H1 integral cokernel is NOT assumed to vanish. -/
theorem ExactTwoTerm.connecting_natural_of_strict_squares
    (E : ExactTwoTerm dA dB dC)
    (F : ExactTwoTerm dD dT dU)
    (a : TwoTermHom dA dD)
    (b : TwoTermHom dB dT)
    (c : TwoTermHom dC dU)
    (hi0 : b.f0 ∘ₗ E.row0.i = F.row0.i ∘ₗ a.f0)
    (hq0 : F.row0.q ∘ₗ b.f0 = c.f0 ∘ₗ E.row0.q)
    (hi1 : b.f1 ∘ₗ E.row1.i = F.row1.i ∘ₗ a.f1) :
    F.connecting ∘ₗ c.H0map = a.H1map ∘ₗ E.connecting := by
  apply LinearMap.ext
  intro x
  let s0 := E.row0.chooseSection
  let s1 := E.row1.chooseSection
  let y := s0.1 x
  let z := E.extensionMap s0 s1 x
  have hy : F.row0.q (b.f0 y) =
      (LinearMap.ker dU).subtype (c.H0map x) := by
    calc
      F.row0.q (b.f0 y) = c.f0 (E.row0.q y) :=
        LinearMap.congr_fun hq0 y
      _ = c.f0 x.1 := by rw [LinearMap.congr_fun s0.2 x]
      _ = (c.H0map x).1 := rfl
  have hz : F.row1.i (a.f1 z) = dT (b.f0 y) := by
    calc
      F.row1.i (a.f1 z) = b.f1 (E.row1.i z) :=
        (LinearMap.congr_fun hi1 z).symm
      _ = b.f1 (dB y) := by
        rw [E.extensionMap_on_cycle s0 s1 x]
      _ = dT (b.f0 y) := b.comm_apply y
  have hs := SnakeLemma.δ'_eq
    dD dT dU
    F.row0.i F.row0.q F.row0.exact
    F.row1.i F.row1.q F.row1.exact
    F.square_i F.square_q
    (LinearMap.ker dU).subtype
    (LinearMap.exact_subtype_ker_map dU)
    (LinearMap.range dD).mkQ
    (LinearMap.exact_map_mkQ_range dD)
    F.row0.surjective F.row1.injective
    (c.H0map x) (b.f0 y) hy (a.f1 z) hz
  calc
    F.connecting (c.H0map x) =
      (Submodule.Quotient.mk (a.f1 z) : TwoTermH1 dD) := hs
    _ = a.H1map (Submodule.Quotient.mk z : TwoTermH1 dA) :=
      (TwoTermHom.H1map_mk a z).symm
    _ = a.H1map (E.connecting x) := by
      rw [E.connecting_eq_extension s0 s1 x]

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- ACTUAL original E/F→F/E finite total quotient chain map induced
from the TRUE strict kernel square and descended full degree-zero
surjectivity. The quotient complexes are concentrated in degree
zero; no claim about H1 of the original kernel is made. -/
def originalTwoOrderStrictSplitQuotientChainMap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C F E N))) where
  f0 := originalTwoOrderStrictSplitQuotientMap C E F N hN
  f1 := 0
  comm := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- The original finite comparison is now strict on BOTH kernel
degrees and on the ENTIRE finite degree-zero quotient, rather
than only over the image of genuine ambient H0. -/
theorem originalTwoOrderStrictFiniteTotalConnecting_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    let EF := originalFiniteStageTotalExact C E F N hN
    let FE := originalFiniteStageTotalExact C F E N hN
    let a := originalTwoOrderKernelFiniteComparison C E F N hN
    let c := originalTwoOrderStrictSplitQuotientChainMap C E F N hN
    FE.connecting ∘ₗ c.H0map = a.H1map ∘ₗ EF.connecting := by
  let EF := originalFiniteStageTotalExact C E F N hN
  let FE := originalFiniteStageTotalExact C F E N hN
  let a := originalTwoOrderKernelFiniteComparison C E F N hN
  let b := originalTwoOrderStrictAmbientFiniteComparison C E F N hN
  let c := originalTwoOrderStrictSplitQuotientChainMap C E F N hN
  have hh := originalTwoOrderStrictAmbientFiniteComparison_kernelSquare
    C E F N hN
  have hi0 : b.f0 ∘ₗ EF.row0.i = FE.row0.i ∘ₗ a.f0 := by
    exact congrArg (fun f : TwoTermHom EF.dA FE.dB => f.f0) hh
  have hi1 : b.f1 ∘ₗ EF.row1.i = FE.row1.i ∘ₗ a.f1 := by
    exact congrArg (fun f : TwoTermHom EF.dA FE.dB => f.f1) hh
  have hq0 : FE.row0.q ∘ₗ b.f0 = c.f0 ∘ₗ EF.row0.q := by
    exact (originalTwoOrderStrictSplitQuotientMap_square C E F N hN).symm
  exact EF.connecting_natural_of_strict_squares FE a b c hi0 hq0 hi1

end ArithCoh.DRR.Divisor
