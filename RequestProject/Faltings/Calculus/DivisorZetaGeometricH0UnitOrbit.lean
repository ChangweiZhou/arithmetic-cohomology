import RequestProject.Faltings.Calculus.DivisorZetaUnitOrbitSectionSeries
import RequestProject.SerreLambda.CommonCechFiniteModel

/-!
# Faltings 1984, p.420: actual arithmetic-curve H⁰ unit orbits

Previously the O_K-unit quotient was constructed on an arbitrary
O_K-module M, leaving the original integral H⁰ section space open.

This file INSTANTIATES that quotient on the previously constructed
scheme-theoretic H⁰
  HR (baseHom C.f) L 0
of a genuine ProjectiveFlatRelativeCurve K and actual coherent
line-sheaf L. There is no new formal "section lattice" type.

Moreover the existing geometric comparison
  commonCechTruncationH0 C L :
    TwoTermH0 (commonCechTruncation C L) ≃ₗ[O_K]
      HR (baseHom C.f) L 0
identifies the true integral section unit orbits with the
independently constructed projective/Čech model unit orbits.
The quotient equivalence is DERIVED from linearity and not assumed.

This closes the *type and action* part of the p.420 geometry.
It does NOT prove that the original effective Cartier divisors
modulo vertical (-2)-components correspond to those orbits,
nor does it supply the Green/L² metrics or the generic-fibre
rank identity needed for convergence and the simple pole.

This is source-only WIP until focused pinned Lean typecheck.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.SerreLambda ArithCoh.SheafCoh
  ArithCoh.RelativeCanonical ArithCoh.ProjectiveFiniteness ArithCoh.ClosedImmersion
open scoped BigOperators ENNReal

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- A linear isomorphism preserves the nonzero integral sections,
with their actual scalar-module structure. -/
noncomputable def nonzeroSectionLinearEquiv
    {M N : Type*} [AddCommGroup M] [Module (𝓞 K) M]
    [AddCommGroup N] [Module (𝓞 K) N]
    (e : M ≃ₗ[𝓞 K] N) :
    {m : M // m ≠ 0} ≃ {n : N // n ≠ 0} where
  toFun m := ⟨e m.val, by
    intro h
    exact m.property (e.injective (by simpa using h))⟩
  invFun n := ⟨e.symm n.val, by
    intro h
    exact n.property (e.symm.injective (by simpa using h))⟩
  left_inv m := Subtype.ext (e.symm_apply_apply m.val)
  right_inv n := Subtype.ext (e.apply_symm_apply n.val)

/-- The equivariance is a CONSEQUENCE of the O_K-linear
equivalence and the ACTUAL integral unit scalar action,
not a premise about its orbit classes. -/
private theorem nonzeroSectionLinearEquiv_units
    {M N : Type*} [AddCommGroup M] [Module (𝓞 K) M]
    [AddCommGroup N] [Module (𝓞 K) N]
    (e : M ≃ₗ[𝓞 K] N)
    (u : (𝓞 K)ˣ) (m : {m : M // m ≠ 0}) :
    nonzeroSectionLinearEquiv e (u • m) =
      u • nonzeroSectionLinearEquiv e m := by
  apply Subtype.ext
  change e (u • m.val) = u • e m.val
  simpa only [Units.smul_def] using e.map_smul (u : 𝓞 K) m.val

/-- Every O_K-linear equivalence induces a canonical BIJECTION
between the genuine unit-orbit spaces of nonzero sections.
This is not an arbitrary selection of orbit representatives. -/
noncomputable def arithmeticUnitOrbitsOfLinearEquiv
    {M N : Type*} [AddCommGroup M] [Module (𝓞 K) M]
    [AddCommGroup N] [Module (𝓞 K) N]
    (e : M ≃ₗ[𝓞 K] N) :
    arithmeticSectionUnitOrbits (K := K) (M := M) ≃
      arithmeticSectionUnitOrbits (K := K) (M := N) where
  toFun := Quotient.map (nonzeroSectionLinearEquiv e) (by
    intro a b hab
    change a ∈ MulAction.orbit ((𝓞 K)ˣ) b at hab
    obtain ⟨u, hu⟩ := hab
    change u • b = a at hu
    apply MulAction.orbitRel_apply.mpr
    refine ⟨u, ?_⟩
    change u • nonzeroSectionLinearEquiv e b = nonzeroSectionLinearEquiv e a
    rw [← nonzeroSectionLinearEquiv_units e u b, hu])
  invFun := Quotient.map (nonzeroSectionLinearEquiv e.symm) (by
    intro a b hab
    change a ∈ MulAction.orbit ((𝓞 K)ˣ) b at hab
    obtain ⟨u, hu⟩ := hab
    change u • b = a at hu
    apply MulAction.orbitRel_apply.mpr
    refine ⟨u, ?_⟩
    change u • nonzeroSectionLinearEquiv e.symm b = nonzeroSectionLinearEquiv e.symm a
    rw [← nonzeroSectionLinearEquiv_units e.symm u b, hu])
  left_inv := by
    intro q
    refine Quotient.inductionOn' q (fun m => ?_)
    simp only [Quotient.map_mk]
    exact congrArg Quotient.mk'' ((nonzeroSectionLinearEquiv e).left_inv m)
  right_inv := by
    intro q
    refine Quotient.inductionOn' q (fun n => ?_)
    simp only [Quotient.map_mk]
    exact congrArg Quotient.mk'' ((nonzeroSectionLinearEquiv e).right_inv n)

/-- This is the REAL arithmetic-surface section space,
not an arbitrary O_K-module placeholder. -/
abbrev originalCurveIntegralH0
    (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) :=
  HR (baseHom C.f) L 0

/-!
## Actual integral H⁰: finite and torsion-free, from the source curve geometry

The DRR/SerreLambda construction ALREADY supplies finiteness and
flat-affine Čech torsion-freeness inside
`exists_commonCechFiniteModel`. We expose these as directly
reusable results on the TRUE sheaf cohomology H⁰, rather than
assuming torsion-freeness when applying the cyclic span criterion.

There is no class-zeta or unit-orbit input to either proof.
-/

/-- Finiteness of the ACTUAL integral global H⁰ under the original
projective-flat arithmetic-curve hypotheses. Reuse the existing
coherence/finite-generation producer. -/
theorem originalCurveIntegralH0_finite
    (C : ProjectiveFlatRelativeCurve K)
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    Module.Finite (𝓞 K) (originalCurveIntegralH0 C L) := by
  have hframes := localFrames_of_locallyRankOne L hL
  haveI := arithmeticCurve_compactSpace C
  exact arithmeticCurve_H0_finite C L hframes

/-- Actual H⁰ of an invertible sheaf on a projective FLAT
arithmetic curve is torsion-free over the integer ring.

The proof transports torsion-freeness through the already
proved Čech/sheaf H⁰ equivalence. The finite affine line atlas,
local structural-section torsion-freeness, and sheaf comparison
are all genuine earlier geometric theorems in the repository.
No arbitrary hTorsionFree parameter or desired orbit equality. -/
theorem originalCurveIntegralH0_torsionFree
    (C : ProjectiveFlatRelativeCurve K)
    (L : C.X.Modules) (hL : LocallyRankOne L) :
    Module.IsTorsionFree (𝓞 K) (originalCurveIntegralH0 C L) := by
  have hframes := localFrames_of_locallyRankOne L hL
  haveI := arithmeticCurve_compactSpace C
  haveI := C.flat
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas L hframes
  haveI : Module.IsTorsionFree (𝓞 K)
      (TwoTermH0 (cechComplexR (baseHom C.f) L 𝔘)) :=
    cechComplexR_H0_torsionFree (baseHom C.f) A
      (fun i => isTorsionFree_ΓR_of_flat C.f (𝔘.isAffine i))
  let e : originalCurveIntegralH0 C L ≃ₗ[𝓞 K]
      TwoTermH0 (cechComplexR (baseHom C.f) L 𝔘) :=
    (cechComplexR_H0_sheaf (baseHom C.f) L 𝔘).symm
  exact ArithCoh.isTorsionFree_of_injective
    (R := 𝓞 K)
    (M := originalCurveIntegralH0 C L)
    (N := TwoTermH0 (cechComplexR (baseHom C.f) L 𝔘))
    e.toLinearMap e.injective

/-- Unit orbits on true arithmetic-curve sheaf cohomology H⁰. -/
abbrev originalCurveH0UnitOrbits
    (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) :=
  arithmeticSectionUnitOrbits (K := K)
    (M := originalCurveIntegralH0 C L)

/-- Unit orbits on the already constructed actual Čech H⁰ model. -/
abbrev originalCurveCechUnitOrbits
    (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) :=
  arithmeticSectionUnitOrbits (K := K)
    (M := TwoTermH0 (commonCechTruncation C L))

/-- The source's arithmetic-curve H⁰ unit orbits and its
independently constructed Čech unit orbits are EQUIVALENT,
not merely equally numerous or conditionally identified.

The only producer invoked is the ALREADY ESTABLISHED
scheme-theoretic O_K-linear H⁰/Čech comparison. -/
noncomputable def originalCurveH0UnitOrbitCechEquiv
    (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) :
    originalCurveCechUnitOrbits C L ≃
      originalCurveH0UnitOrbits C L :=
  arithmeticUnitOrbitsOfLinearEquiv (commonCechTruncationH0 C L)

/-- The equality of every nonnegative classwise series after
transport from original H⁰ to its geometric Čech model is a
CONSEQUENCE of the constructed equivalence. There is no
hypothesis asserting a zeta-series comparison. -/
theorem originalCurveH0UnitOrbit_series_transport
    (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules)
    (weight : originalCurveH0UnitOrbits C L → ℝ≥0∞) :
    (∑' q : originalCurveH0UnitOrbits C L, weight q) =
      ∑' q : originalCurveCechUnitOrbits C L,
        weight (originalCurveH0UnitOrbitCechEquiv C L q) := by
  exact ((originalCurveH0UnitOrbitCechEquiv C L).tsum_eq weight).symm

end ArithCoh.Faltings.Calculus
