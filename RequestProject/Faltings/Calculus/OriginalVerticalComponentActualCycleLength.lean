module

public import RequestProject.Faltings.Calculus.OriginalVerticalComponentActualCycleH0Degree
public import Mathlib.RingTheory.Length

/-!
# Original finite zero-cycle degree is its actual finite-field module length

The actual original finite affine closed zero-cycle
Z ⟶ C_v ⟶ Spec κ(v) has a finite-dimensional coordinate
algebra A=Γ(Z,O_Z). Its independent scheme-theoretic degree
was defined as finrank_{κ(v)} A, NOT via the Euler increment.

Mathlib's pinned Module.length_eq_finrank for a finite
module over a division ring converts that geometric
degree to the ACTUAL module length of the same A:

  degree_{κ(v)}(Z) = length_{κ(v)} Γ(Z,O_Z).

This is the precise length convention relevant to the
finite-place Euler factor. It still must be decomposed into
the original pointwise local intersection lengths weighted
by residue degrees for a global surface intersection
comparison; that is a separate genuine geometric theorem.

This file introduces no new definition of algebraic length,
scheme structure, divisor, field or metric.
Source only; not Lean/Lake/kernel verified.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Actual original finite-field geometric degree equals the
pinned Mathlib module length of the SAME original zero-cycle
coordinate algebra, over the SAME κ(v). -/
theorem originalVerticalComponent_affineCycle_degree_eq_length
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (Z : Scheme.{0})
    (a : Z ⟶ originalVerticalComponentScheme C x v hx)
    [IsClosedImmersion a] [IsAffine Z] :
    let k := (Spec (CommRingCat.of (𝓞 K))).residueField
      (originalFiniteBasePrime v)
    (originalVerticalComponent_affineCycle_degree C x v hx Z a : ℕ∞) =
      Module.length k Γ(Z, ⊤) := by
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField
    (originalFiniteBasePrime v)
  let g := a ≫ originalVerticalComponentToResidueField C x v hx
  letI : Algebra k Γ(Z, ⊤) := (baseHom g).toAlgebra
  letI : Finite Γ(Z, ⊤) :=
    originalVerticalComponent_affineClosedCycle_sectionsFinite C x v hx Z a
  letI : Module.Finite k Γ(Z, ⊤) := Module.Finite.of_finite
  exact (Module.length_eq_finrank k Γ(Z, ⊤)).symm

end ArithCoh.Faltings.Calculus
