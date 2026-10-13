module

public import RequestProject.DRR.Divisor.OriginalDoubleKernelExchange
public import RequestProject.DRR.InsertionMaps.SubcomplexFiltration

/-!
# ORIGINAL two-Cartier S6 insertion diamond as actual stable image subcomplexes

The original nonacyclic insertion maps
  N(-F)(-E) -> N(-F) -> N
  N(-E)(-F) -> N(-E) -> N
are ACTUAL sheaf maps on the original arithmetic curve. Round 19
constructed the source-side S6 two-term chain-map exchange, so the
double kernels have the SAME image in each of the two ORIGINAL
degree-zero/degree-one Cech terms of N.

The generic `SubcomplexFiltration` theorem can only be applied
after building actual stable submodules A≤B≤M IN EACH DEGREE.
This module constructs them, using the literal image/range of the
original S6 `TwoTermHom.f0/f1` maps; it never replaces the
ambient complex by an arbitrarily split finite model.

For the fixed original commonCechTruncation C N:
  J0/J1 = range of original E+F double insertion,
  B0/B1 = range of original F insertion,
  D0/D1 = range of original E insertion.

The E/F source factorization proves J≤B, and the previously
proved E/F source-order exchange proves J≤D. Every image pair
is stable under the ACTUAL unchanged S6 differential since its
source is an actual chain map. This produces the common image
diamond required to apply the real graded 3-by-3 filtration
theorem `SubcomplexFiltration.canonicalInsertion_coherent`.

Still OPEN: identify the quotient complexes of these image
flags with the ORIGINAL `restrictQuot` S6 complexes and
their chosen finite-projective determinant frames, and prove
that the resulting generic signed insertion exchange equals
the two ORIGINAL nonacyclic `arithmeticTwoStageInsertion` maps.
The original degree-one module need not be finite projective;
do not impose projectivity on an arbitrary affine Cech cochain.

This is uncompiled source; NO Lean build/CI/axiom check.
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
  {P0 P1 Q0 Q1 V0 V1 : Type*}
  [AddCommGroup P0] [Module R P0]
  [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0]
  [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup V0] [Module R V0]
  [AddCommGroup V1] [Module R V1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  {dV : V0 →ₗ[R] V1}

/-- The literal degree-zero image of a genuine two-term chain map. -/
abbrev twoTermImage0 (f : TwoTermHom dP dQ) : Submodule R Q0 :=
  LinearMap.range f.f0

/-- The literal degree-one image of the SAME chain map. -/
abbrev twoTermImage1 (f : TwoTermHom dP dQ) : Submodule R Q1 :=
  LinearMap.range f.f1

/-- Images of a TRUE two-term chain map are a subcomplex of its
actual ambient differential, with no extra stability axiom. -/
theorem twoTermImage_stable (f : TwoTermHom dP dQ) :
    twoTermImage0 f ≤ (twoTermImage1 f).comap dQ := by
  rintro _ ⟨p, rfl⟩
  exact ⟨dP p, (f.comm_apply p).symm⟩

/-- Factoring an original chain map through another injection
forces containment of its literal degree-zero image. -/
theorem twoTermImage0_le_factor
    (a : TwoTermHom dP dV) (b : TwoTermHom dQ dV)
    (f : TwoTermHom dP dQ) (h : a = b.comp f) :
    twoTermImage0 a ≤ twoTermImage0 b := by
  rw [h]
  rintro _ ⟨x, rfl⟩
  exact ⟨f.f0 x, rfl⟩

/-- The analogous inclusion in the ORIGINAL degree-one cycle term. -/
theorem twoTermImage1_le_factor
    (a : TwoTermHom dP dV) (b : TwoTermHom dQ dV)
    (f : TwoTermHom dP dQ) (h : a = b.comp f) :
    twoTermImage1 a ≤ twoTermImage1 b := by
  rw [h]
  rintro _ ⟨x, rfl⟩
  exact ⟨f.f1 x, rfl⟩

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Genuine original S6 source inclusion for a SINGLE finite-flat
Cartier divisor, on the fixed Cech complex of N. -/
def originalSingleS6Injection
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (commonCechTruncation C (twistDown E.ι N))
      (commonCechTruncation C N) :=
  ExtensionModel.ambientInjection (curveInsertionExact C E N hN)

/-- Original image J0 of the ACTUAL double insertion in
degree zero of the unchanged S6 complex of N. -/
abbrev originalDoubleS6Image0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) (N : C.X.Modules) :=
  twoTermImage0 (originalOrderedCechInjection C E F N)

/-- Original image J1 of the ACTUAL double insertion in
degree one of the unchanged S6 complex of N. -/
abbrev originalDoubleS6Image1
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) (N : C.X.Modules) :=
  twoTermImage1 (originalOrderedCechInjection C E F N)

/-- Original single-divisor image B0 in the ambient S6 term 0. -/
abbrev originalSingleS6Image0
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  twoTermImage0 (originalSingleS6Injection C E N hN)

/-- Original single-divisor image B1 in the ambient S6 term 1. -/
abbrev originalSingleS6Image1
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  twoTermImage1 (originalSingleS6Injection C E N hN)

/-- Both literal images of the original TWO-divisor kernel
form an actual subcomplex of the unchanged S6 complex. -/
theorem originalDoubleS6Image_stable
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) (N : C.X.Modules) :
    originalDoubleS6Image0 C E F N ≤
      (originalDoubleS6Image1 C E F N).comap
        (commonCechTruncation C N) :=
  twoTermImage_stable (originalOrderedCechInjection C E F N)

/-- The same actual subcomplex property for the original
one-divisor insertion images B0/B1. -/
theorem originalSingleS6Image_stable
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalSingleS6Image0 C E N hN ≤
      (originalSingleS6Image1 C E N hN).comap
        (commonCechTruncation C N) :=
  twoTermImage_stable (originalSingleS6Injection C E N hN)

/-- The ORIGINAL double S6 inclusion factors through the
ORIGINAL F-single insertion, hence J0 ≤ B0.
No abstract quotient class or scalar introduced. -/
theorem originalDoubleS6Image0_le_F
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleS6Image0 C E F N ≤
      originalSingleS6Image0 C F N hN := by
  exact twoTermImage0_le_factor
    (originalOrderedCechInjection C E F N)
    (originalSingleS6Injection C F N hN)
    (originalSingleS6Injection C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN))
    (originalOrderedCechInjection_eq_twoStage C E F N hN)

/-- The same genuine F-flag J1 ≤ B1, INCLUDING degree-one
cycles and their eventual H1 torsion. -/
theorem originalDoubleS6Image1_le_F
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleS6Image1 C E F N ≤
      originalSingleS6Image1 C F N hN := by
  exact twoTermImage1_le_factor
    (originalOrderedCechInjection C E F N)
    (originalSingleS6Injection C F N hN)
    (originalSingleS6Injection C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN))
    (originalOrderedCechInjection_eq_twoStage C E F N hN)

/-- The source EXCHANGE already proved in Round 19 factors
the SAME double original S6 image through the E-single kernel. -/
theorem originalDoubleS6Image_factor_through_E
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalOrderedCechInjection C E F N =
      (originalSingleS6Injection C E N hN).comp
        ((originalSingleS6Injection C F (twistDown E.ι N)
            (locallyRankOne_twistDown E.ι N E.cartier hN)).comp
          (commonCechTruncationMap C
            (doubleTwistDownCommutes C E F N hN).hom)) := by
  rw [originalDoubleKernelS6Cech_exchange C E F N hN]
  rw [originalOrderedCechInjection_eq_twoStage C F E N hN]
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    intro x
    rfl
  · apply LinearMap.ext
    intro x
    rfl

/-- The resulting original J0 ≤ D0 flag for E, proved from
the GENUINE S6 source interchange, not a separately supplied
ideal-product inclusion. -/
theorem originalDoubleS6Image0_le_E
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleS6Image0 C E F N ≤
      originalSingleS6Image0 C E N hN := by
  exact twoTermImage0_le_factor
    (originalOrderedCechInjection C E F N)
    (originalSingleS6Injection C E N hN)
    ((originalSingleS6Injection C F (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN)).comp
        (commonCechTruncationMap C
          (doubleTwistDownCommutes C E F N hN).hom))
    (originalDoubleS6Image_factor_through_E C E F N hN)

/-- The resulting original J1 ≤ D1 flag for E,
on the SAME ambient S6 degree-one cycle module. -/
theorem originalDoubleS6Image1_le_E
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleS6Image1 C E F N ≤
      originalSingleS6Image1 C E N hN := by
  exact twoTermImage1_le_factor
    (originalOrderedCechInjection C E F N)
    (originalSingleS6Injection C E N hN)
    ((originalSingleS6Injection C F (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN)).comp
        (commonCechTruncationMap C
          (doubleTwistDownCommutes C E F N hN).hom))
    (originalDoubleS6Image_factor_through_E C E F N hN)

end ArithCoh.DRR.Divisor
