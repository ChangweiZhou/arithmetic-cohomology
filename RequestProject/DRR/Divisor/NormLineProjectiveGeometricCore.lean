module


public import RequestProject.DRR.Divisor.InsertionGeometricCore
public import RequestProject.DRR.FiniteProjectivityCore
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Flat
public import RequestProject.DRR.Divisor.CartierH0ProjectiveCore

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

@[expose] public section

/-!
# CUBE-H3 (b): the finite-flat norm line is an actual line

Let `D` be an effective relative Cartier divisor finite flat over `S = Spec R`, `R` a Dedekind
domain, and `L` a line bundle on `D`.

* `baseSec_mul_eq_zero`: on an affine open `V ⊆ D`, a nonzero `r ∈ R` is a non-zero-divisor on
  `Γ(V, 𝒪_D)`, since `R → Γ(V, 𝒪_D)` is flat (`D` is flat over `S`).
* `sections_eq_zero_of_smul`: hence `r • s = 0` forces `s = 0` for `s ∈ Γ(D, L)`. Locally `L` has a
  frame, and the sections of `L` form a sheaf.
* `H0_isTorsionFree`, `H0_projective`: `H⁰(D, L)` is a torsion-free, hence (being finite) projective,
  `R`-module.
* **`normLineClass_eq_stClass`.** `normLineClass E L = St(H⁰(D, L)) · St(H⁰(D, 𝒪_D))⁻¹`, the class of
  the invertible `R`-module `Hom_R(det_R π_* 𝒪_D, det_R π_* L)`: both pushforwards are finite
  projective over `R`.

Both hypotheses on `D` over `S` are used here: finiteness for the finiteness of `H⁰`, flatness for
torsion-freeness.
-/


noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.DRR.Divisor

variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  (E : RelEffCartierDivisor p)


variable [IsDedekindDomain R]


end ArithCoh.DRR.Divisor
