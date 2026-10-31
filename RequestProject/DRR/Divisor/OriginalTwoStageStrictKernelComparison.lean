module

public import RequestProject.DRR.Divisor.OriginalTwoStageFiniteComparison
public import RequestProject.DRR.Divisor.OriginalFiniteSplitTotalRow

/-!
# R27 — correct a finite two-term comparison by its ACTUAL relative kernel homotopy

A crucial mathematical distinction in the R26 source is the
CHOSEN-split quotient projection q_split of the staged finite tower
versus the independent geometric quotient q_geo from the direct
total-supported finite extension. These maps are NOT automatically
equal, even if some of their H0 restrictions agree.

R24 already constructs a concrete integral two-term chain homotopy
   u ∘ i_staged ≃ i_direct
where u is the TRUE S4 finite model comparison and both finite
models have the SAME degree-one projective term M_A.P1.
The original kernel inclusions i_staged, i_direct are literally
IDENTITY in degree one.

Consequently we can subtract this relative homotopy from u:
  u_strict⁰ := u⁰ - H.h ∘ d_staged,
  u_strict¹ := u¹ - d_direct ∘ H.h.
This is a TRUE chain map, homotopic over O_K to u, and its
composite with the original kernel inclusion is STRICTLY
the direct finite kernel inclusion, in BOTH degrees.

This is the correct noncircular first step toward a quotient-level
3×3 determinant comparison. It retains the real nonacyclic
differentials and integral extension classes and does NOT
declare raw Cech cochains finite projective.

The resulting quotient comparison may differ from the R26
chosen-split quotient map by a genuine O_K automorphism of
the total supported H0. The geometric normalization of that
automorphism and its determinant/Koszul sign are separate
obligations. No compilation or kernel audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {T0 T1 D0 D1 : Type*}
  [AddCommGroup T0] [Module R T0]
  [AddCommGroup T1] [Module R T1]
  [AddCommGroup D0] [Module R D0]
  [AddCommGroup D1] [Module R D1]
  {dT : T0 →ₗ[R] T1} {dD : D0 →ₗ[R] D1}

/-- Subtract the chain homotopy associated with a RELATIVE kernel
comparison, retaining the real source/target DIFFERENTIALS.
The result is still a genuine two-term O_K-linear chain map. -/
def TwoTermHom.strictifyByHomotopy
    (u : TwoTermHom dT dD) (h : T1 →ₗ[R] D0) :
    TwoTermHom dT dD where
  f0 := u.f0 - h ∘ₗ dT
  f1 := u.f1 - dD ∘ₗ h
  comm := by
    apply LinearMap.ext
    intro x
    change
      u.f1 (dT x) - dD (h (dT x)) =
        dD (u.f0 x - h (dT x))
    rw [map_sub, u.comm_apply]

/-- The corrected map is genuinely O_K-chain-homotopic to
the original projective-model comparison, not merely equal on H0. -/
def TwoTermHom.strictifyByHomotopy_homotopy
    (u : TwoTermHom dT dD) (h : T1 →ₗ[R] D0) :
    TwoTermHomotopy u (u.strictifyByHomotopy h) where
  h := h
  h0 := by
    apply LinearMap.ext
    intro x
    change u.f0 x - (u.f0 x - h (dT x)) = h (dT x)
    abel
  h1 := by
    apply LinearMap.ext
    intro x
    change u.f1 x - (u.f1 x - dD (h x)) = dD (h x)
    abel

variable {A0 : Type*} [AddCommGroup A0] [Module R A0]
  {dA : A0 →ₗ[R] T1}

/-- If the original kernel inclusion in degree one is IDENTITY,
a relative chain homotopy STRICTIFIES the comparison on the
complete original kernel subcomplex.

The proof uses the original degree-zero and degree-one
homotopy identities and DOES NOT assume vanishing of H1. -/
theorem TwoTermHom.strictifyByHomotopy_kernel
    (i : TwoTermHom dA dT) (j : TwoTermHom dA dD)
    (u : TwoTermHom dT dD)
    (hi : i.f1 = LinearMap.id)
    (H : TwoTermHomotopy (u.comp i) j) :
    (u.strictifyByHomotopy H.h).comp i = j := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    intro x
    have h0 := H.h0_apply x
    change u.f0 (i.f0 x) - j.f0 x = H.h (dA x) at h0
    change u.f0 (i.f0 x) - H.h (dT (i.f0 x)) = j.f0 x
    rw [← i.comm_apply]
    rw [hi]
    change u.f0 (i.f0 x) - H.h (dA x) = j.f0 x
    rw [← h0]
    abel
  · apply LinearMap.ext
    intro x
    have h1 := H.h1_apply x
    change u.f1 (i.f1 x) - j.f1 x = dD (H.h x) at h1
    change u.f1 (i.f1 x) - dD (H.h (i.f1 x)) = j.f1 x
    rw [hi] at h1 ⊢
    change u.f1 x - dD (H.h x) = j.f1 x
    rw [← h1]
    abel

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- R27's strict staged-to-direct comparison, made from the
ALREADY CONSTRUCTED original finite kernel homotopy.
Its degree-one domain is literally the SAME original
M_A.P1 as the source of the kernel inclusion. -/
def originalTwoStageToTotalStrictFiniteComparison
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (originalTwoStageAmbientFiniteModel C E F N hN).d
      (originalTotalDirectAmbientFiniteModel C E F N hN).d :=
  (originalTwoStageToTotalFiniteComparison C E F N hN).strictifyByHomotopy
    (originalTwoStageToTotalFiniteComparison_kernelHomotopy
      C E F N hN).some.h

/-- This is still the ACTUAL integral S6 model comparison up to
the original known homotopy, so it induces the SAME
full H0 and H1 including all integral torsion. -/
def originalTwoStageToTotalStrictFiniteComparison_homotopy
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHomotopy
      (originalTwoStageToTotalFiniteComparison C E F N hN)
      (originalTwoStageToTotalStrictFiniteComparison C E F N hN) :=
  (originalTwoStageToTotalFiniteComparison C E F N hN)
    |>.strictifyByHomotopy_homotopy
      (originalTwoStageToTotalFiniteComparison_kernelHomotopy
        C E F N hN).some.h

/-- The corrected comparison is a genuine original
integral quasi-isomorphism, because it is homotopic
to the existing S4 projective-model quasi-isomorphism. -/
theorem originalTwoStageToTotalStrictFiniteComparison_isQuasiIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IsQuasiIso (originalTwoStageToTotalStrictFiniteComparison C E F N hN) :=
  IsQuasiIso.of_homotopy
    (originalTwoStageToTotalStrictFiniteComparison_homotopy
      C E F N hN)
    (originalTwoStageToTotalFiniteComparison_isQuasiIso
      C E F N hN)

/-- CRUCIAL: the STRICTIFIED genuine finite-projective model
comparison commutes STRICTLY, not just homotopically, with
the ACTUAL original E+F double-Cartier finite kernel injection
in BOTH degrees. No original H1 is assumed zero. -/
theorem originalTwoStageToTotalStrictFiniteComparison_kernelSquare
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalTwoStageToTotalStrictFiniteComparison C E F N hN).comp
      (originalTwoStageFiniteCompositeInjection C E F N hN) =
    originalTotalDirectFiniteInjection C E F N hN := by
  let i := originalTwoStageFiniteCompositeInjection C E F N hN
  let j := originalTotalDirectFiniteInjection C E F N hN
  let u := originalTwoStageToTotalFiniteComparison C E F N hN
  let H := (originalTwoStageToTotalFiniteComparison_kernelHomotopy
    C E F N hN).some
  have hi : i.f1 = LinearMap.id := rfl
  exact TwoTermHom.strictifyByHomotopy_kernel i j u hi H

end ArithCoh.DRR.Divisor
