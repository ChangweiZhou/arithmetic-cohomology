module

public import RequestProject.Projective.P1Fiber
public import RequestProject.Projective.P1BaseHom

/-!
# Round 4E: `ℙ¹_{𝓞_K}` is a proper flat relative curve, and C7 holds for its line bundles `O(n)`

* `p1Curve K : ProperFlatRelativeCurve K`: the actual scheme `ℙ¹_{𝓞_K} = Proj 𝓞_K[X₀,X₁]` with
  Mathlib's structure morphism (`p1Struct`).  All three fields are proved: properness
  (`p1Struct_isProper`), flatness (`p1Struct_flat`) and one-dimensional fibres
  (`p1Struct_fiber_dim`).
* **C7 for `ℙ¹`, in its `𝓞_K`-form** (`p1Curve_finite_H0`, `p1Curve_finite_H1`): for the base
  action of the actual structure morphism, `H⁰(ℙ¹, O(n))` and `H¹(ℙ¹, O(n))` are finite
  `𝓞_K`-modules.  (Over any commutative ring `R`: `p1_finite_HR0`, `p1_finite_HR1`.)
* **Unconditional endpoint for `ℙ¹`** (`p1Curve_geomModel`, `p1Curve_codifferentDuality`): the
  Round-4D principal theorem `curve_OK_codifferentDuality` applied to `p1Curve K` and `O(n)` on the
  standard cover, with **no finiteness hypothesis**.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField ArithCoh.P1Geom ArithCoh.SheafCoh ArithCoh.Geom

namespace ArithCoh.Curves

section General

variable (R : Type u) [CommRing R]

/-- `H⁰(ℙ¹_R, O(n))` (base action of `p1Base`) is a finite `R`-module, for any commutative `R`. -/
theorem p1_finite_HR0 (n : ℤ) : Module.Finite R (HR (p1Base R) (P1Twist R n) 0) :=
  Module.Finite.equiv ((p1HR_linearEquiv R n 0).trans
    ((P1Twist_sheafH0_linearEquiv R n).trans (P1Cech.h0Equiv R R n))).symm

/-- `H¹(ℙ¹_R, O(n))` (base action of `p1Base`) is a finite `R`-module, for any commutative `R`. -/
theorem p1_finite_HR1 (n : ℤ) : Module.Finite R (HR (p1Base R) (P1Twist R n) 1) :=
  Module.Finite.equiv ((p1HR_linearEquiv R n 1).trans
    ((P1Twist_sheafH1_linearEquiv R n).trans (P1Cech.h1Equiv R R n))).symm

end General

variable (K : Type) [Field K] [NumberField K]

/-- **`ℙ¹_{𝓞_K}` as a proper flat relative curve over `Spec 𝓞_K`** (Mathlib's `Proj` and its
structure morphism; properness, flatness and one-dimensionality of all fibres are proved). -/
def p1Curve : ProperFlatRelativeCurve K where
  X := P1Proj (𝓞 K)
  f := p1Struct (𝓞 K)
  proper := inferInstance
  flat := inferInstance
  relDimOne := p1Struct_fiber_dim (R := 𝓞 K)

/-- The base ring map of `p1Curve K` is the Round-4D map `p1Base`. -/
theorem p1Curve_baseHom : baseHom (p1Curve K).f = p1Base (𝓞 K) :=
  baseHom_p1Struct (𝓞 K)

/-- **C7 for `ℙ¹_{𝓞_K}`, `H⁰`**: `H⁰(ℙ¹, O(n))` is a finite `𝓞_K`-module (base action of the actual
structure morphism). -/
theorem p1Curve_finite_H0 (n : ℤ) :
    Module.Finite (𝓞 K) (HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) 0) := by
  rw [p1Curve_baseHom]
  exact p1_finite_HR0 (𝓞 K) n

/-- **C7 for `ℙ¹_{𝓞_K}`, `H¹`**: `H¹(ℙ¹, O(n))` is a finite `𝓞_K`-module. -/
theorem p1Curve_finite_H1 (n : ℤ) :
    Module.Finite (𝓞 K) (HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) 1) := by
  rw [p1Curve_baseHom]
  exact p1_finite_HR1 (𝓞 K) n

/-- **The `𝓞_K`-geometric model of `O(n)` on `ℙ¹_{𝓞_K}`, with no finiteness hypothesis.** -/
theorem p1Curve_geomModel (n : ℤ) :
    ∃ M : OKGeomModel (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K)),
      Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) 0) ∧
      Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) 1) :=
  (p1Curve K).curve_OKModel (L := P1Twist (𝓞 K) n) (p1Atlas (𝓞 K) n)
    (p1Curve_finite_H0 K n) (p1Curve_finite_H1 K n)

/-- **Round-4D endpoint for `ℙ¹_{𝓞_K}` with C7 discharged**: an `𝓞_K`-linear finite projective
model `P → Č({U₀,U₁}, O(n))` computing `H⁰`, `H¹`, the codifferent duality
`ContChar(H^i_ar) ≃+ H^{2-i}(RHom_{𝓞_K}(P, d_K⁻¹)[1])` (`i = 0, 1, 2`), and its compatibility with
every other `𝓞_K`-model — with no finiteness hypothesis. -/
theorem p1Curve_codifferentDuality (n : ℤ) :
    ∃ M : OKGeomModel (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K)),
      Nonempty (TwoTermH0 M.d ≃ₗ[𝓞 K] HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) 0) ∧
      Nonempty (TwoTermH1 M.d ≃ₗ[𝓞 K] HR (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) 1) ∧
      FiniteProjectiveModel.CodiffDualityStatement M ∧
      ∀ M' : OKGeomModel (baseHom (p1Curve K).f) (P1Twist (𝓞 K) n) (p1Cover (𝓞 K)),
        FiniteProjectiveModel.CodiffIndependenceStatement M M' :=
  (p1Curve K).curve_OK_codifferentDuality (L := P1Twist (𝓞 K) n) (p1Atlas (𝓞 K) n)
    (p1Curve_finite_H0 K n) (p1Curve_finite_H1 K n)

end ArithCoh.Curves
