module

public import RequestProject.DRR.Divisor.CartierH0ProjectiveCore

public import RequestProject.DRR.Divisor.NormLine
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RingHom.Flat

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

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.DRR.Divisor

variable {R : Type} [CommRing R] [IsDomain R] {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)}
  (E : RelEffCartierDivisor p)

/-! The four original geometric H0 theorems are re-exported from CartierH0ProjectiveCore. -/
variable [IsDedekindDomain R]

variable (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]

/-- **The finite-flat norm line is an actual line.** For a line bundle `L` on `D`,
`normLineClass E L` is the quotient of the Steinitz classes of the finite projective `R`-modules
`H⁰(D, L)` and `H⁰(D, 𝒪_D)`. It is the class of the invertible module
`Hom_R(det_R H⁰(D, 𝒪_D), det_R H⁰(D, L))`. -/
theorem normLineClass_eq_stClass (L : E.D.Modules) (hL : LocallyRankOne L)
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) L 0)]
    [Module.Finite R (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0)] :
    normLineClass K E L = stClass R K (HR (baseHom (E.ι ≫ p)) L 0) *
      (stClass R K (HR (baseHom (E.ι ≫ p)) (SheafOfModules.unit E.D.ringCatSheaf) 0))⁻¹ := by
  haveI := H0_projective E L hL
  haveI := H0_projective E _ (locallyRankOne_unit E.D)
  rw [normLineClass, modDet_of_projective, modDet_of_projective]

end ArithCoh.DRR.Divisor
