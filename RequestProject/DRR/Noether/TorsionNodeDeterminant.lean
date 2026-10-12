module

public import RequestProject.DRR.Noether.TorsionQuotientDeterminant
public import RequestProject.Mumford.NodeCotangentDefect
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# The determinant class of an actual cotangent cokernel at a node

This file uses the ORIGINAL differential map Omega_{A/R} -> omega_{A/R}
and its proved cokernel equivalence from Mumford.NodeCotangentDefect.
For A = R[x,y]/(xy-pi), the torsion cokernel over R is canonically
isomorphic to R/(pi). The quotient's determinant class is obtained
from its genuine projective presentation 0 -> (pi) -> R -> R/(pi).
No node length is substituted for an abstract determinant line.

The result is valid for a nonzerodivisor pi and in particular for a
DVR uniformizer. To handle an arbitrary global arithmetic surface,
one still needs sheaf/complex gluing and normalization of the generic
Mumford section. The Picard class alone does not encode the finite
arithmetic degree or the canonical rational trivialization.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open ArithCoh.Mumford NumberField

namespace ArithCoh.DRR.Noether

variable {K : Type} [Field K] [NumberField K]

-- Pin the canonical self-module structure of the actual quotient ring.
local instance nodeRingSelfMulAction (π : 𝓞 K) :
    MulAction (NodeRing (𝓞 K) π) (NodeRing (𝓞 K) π) :=
  Monoid.toMulAction (NodeRing (𝓞 K) π)
local instance nodeRingSelfModule (π : 𝓞 K) :
    Module (NodeRing (𝓞 K) π) (NodeRing (𝓞 K) π) := Semiring.toModule

/-- Actual base-linear comparison of the cokernel of the canonical
cotangent-to-dualizing map with the quotient by the node equation. -/
noncomputable def cotangentNodeCokernelEquiv (π : 𝓞 K)
    (hπ : ∀ r : 𝓞 K, π * r = 0 → r = 0) :
    (NodeOmega (𝓞 K) π ⧸ LinearMap.range (nodeCanonicalMap (𝓞 K) π)) ≃ₗ[𝓞 K]
      (𝓞 K ⧸ Ideal.span {π}) :=
  ((nodeDefectEquiv (R := 𝓞 K) (π := π) hπ).restrictScalars (𝓞 K)).trans
    (nodeResidueEquiv (𝓞 K) π).toLinearEquiv

/-- Finiteness is produced by the actual node-residue equivalence. -/
theorem cotangentNodeCokernelFinite (π : 𝓞 K)
    (hπ : ∀ r : 𝓞 K, π * r = 0 → r = 0) :
    Module.Finite (𝓞 K)
      (NodeOmega (𝓞 K) π ⧸ LinearMap.range (nodeCanonicalMap (𝓞 K) π)) := by
  let e := cotangentNodeCokernelEquiv (K := K) π hπ
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

/-- Derived from the original node cotangent cokernel, not from a
freely prescribed length: its determinant class has inverse-ideal
orientation, exactly as in a discriminant correction. -/
theorem modDet_cotangentNodeCokernel (π : 𝓞 K)
    (hπ : ∀ r : 𝓞 K, π * r = 0 → r = 0) :
    letI := cotangentNodeCokernelFinite (K := K) π hπ
    ArithCoh.DRR.modDet K
      (NodeOmega (𝓞 K) π ⧸ LinearMap.range (nodeCanonicalMap (𝓞 K) π)) =
        ArithCoh.DRR.stClass (𝓞 K) K (𝓞 K) *
          (ArithCoh.DRR.stClass (𝓞 K) K (Ideal.span {π}))⁻¹ := by
  let e := cotangentNodeCokernelEquiv (K := K) π hπ
  letI : Module.Finite (𝓞 K)
      (NodeOmega (𝓞 K) π ⧸ LinearMap.range (nodeCanonicalMap (𝓞 K) π)) :=
    Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective
  calc
    ArithCoh.DRR.modDet K
        (NodeOmega (𝓞 K) π ⧸ LinearMap.range (nodeCanonicalMap (𝓞 K) π)) =
          ArithCoh.DRR.modDet K (𝓞 K ⧸ Ideal.span {π}) :=
            ArithCoh.DRR.modDet_congr K e
    _ = _ := modDet_idealQuotient (K := K) (Ideal.span {π})

end ArithCoh.DRR.Noether
