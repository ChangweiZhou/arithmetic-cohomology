import FaltingsRRFibreDivisorHodge
import FaltingsRRPublicNamesUnfold
import RequestProject.Zhang.NakaiReduction
import RequestProject.DRR.Divisor.CurveCrossEffect
import RequestProject.DRR.Divisor.CurveSerreVanishing

/-!
# Zhang (1992): the algebraic-geometry inputs, cited from Axiom Math's Stacks library

Zhang's §1 (arithmetic Nakai–Moishezon, Theorems 1.3/1.5, the `H¹ = 0` step
of `1.5 ⇒ 1.3`, Lemma 4.3) needs standard facts about proper schemes over a
Noetherian ring: Serre vanishing for an ample invertible sheaf, finiteness of
cohomology, and the degree criterion for ampleness on curves. These are
proved in Axiom Math's Stacks library

  https://github.com/AxiomMath/Stacks (commit `c496df0d9`, Lean 4.35.0,
  Mathlib v4.35.0),

which cannot be imported on this repository's toolchain (Lean 4.28.0,
Mathlib v4.28.0). Following the repository's convention, each needed result
is stated here as a named input `Prop` whose statement mirrors the Stacks
declaration as faithfully as the repository's API allows; nothing here is
proved, and no theorem uses these Props except as explicit hypotheses.
docs/ZHANG/STACKS_PORT.md explains what discharging them would take.

## API translation (applies to every input below)

* **Schemes and modules.** The arithmetic surface is the repository's
  `C : ProjectiveFlatRelativeCurve K` (`C.f : C.X ⟶ Spec 𝓞_K` proper: a
  closed subscheme of `ℙᴺ_{𝓞_K}`), with modules `C.X.Modules`
  (Mathlib's `Scheme.Modules`, the same category Stacks uses).
* **Cohomology.** The repository's `HR (baseHom C.f) F q` is Mathlib's
  `Sheaf.H'` of the underlying abelian sheaf at `⊤` — an `Ext` group of
  abelian sheaves — with its `𝓞_K`-module structure through `C.f`. (On this
  branch `HR` is derived-functor cohomology, not Čech cohomology.) Stacks
  states its results for `Hgroup X.ringCatSheaf ⊤ p F`, the right derived
  functors of `Γ` on `𝒪_X`-modules. Stacks itself proves that the two agree:
  Tag 03FD (`moduleSheafCohomologyIsoUnderlying`) and
  `Stacks.Cohomology.ModuleComparison.rightDerivedSectionsIsoCohomologyPresheaf`
  (StacksFrontier/Topology/Sheaves/Cohomology/ModuleComparison/
  CohomologyPresheafComparison.lean), including the transport of vanishing
  `isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf`.
* **Invertible sheaves and their powers.** The repository has no general
  tensor powers `ℒ^{⊗ n}` of `Scheme.Modules` and no `IsAmple`. Zhang only
  needs line bundles `O(D)` of divisors on the regular surface, so the
  inputs are stated for the repository's divisor sheaves
  `RR.divisorSheaf C hregular hdim D` (`LocallyRankOne`), with
  `O(n D + E) ≅ O(D)^{⊗ n} ⊗ O(E)` in place of `ℱ ⊗ ℒ^{⊗ n}` (`ℱ = O(E)`).
* **Ampleness.** Since the repository has no `IsAmple`, ampleness of `O(D)`
  is replaced by the numerical condition that implies it on an arithmetic
  surface: positive degree on every vertical prime (every irreducible
  component of every closed fibre, with the repository's native curve degree
  `actualRRNativeRestrictionDegree`, the analogue of Stacks's
  `invertibleCurveDegree`, Tag 0AYR) and positive generic degree. The
  passage "numerical positivity ⇒ ample" is itself a chain of Stacks
  results, cited in the docstring of `StacksSerreVanishingDivisor`.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Faltings
  ArithCoh.Faltings.Calculus ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- `O(D)` is **numerically positive** on the arithmetic surface: its native
degree on every vertical prime (irreducible component of a closed fibre) is
positive, and its generic degree is positive. By the chain cited in
`StacksSerreVanishingDivisor` this makes `O(D)` ample. -/
def NumericallyPositiveDivisor (D : RR.Divisor C) : Prop :=
  (∀ (p : RR.Prime C) (hp : (C.f p.1).asIdeal ≠ ⊥),
    0 < actualRRNativeRestrictionDegree C p hp (RR.divisorSheaf C hregular hdim D)
      (RR.divisorSheaf_locallyRankOne C hregular hdim D)) ∧
  0 < finiteGenericDegree (RR.primeGenericDegree C hregular hdim) D.1

/-- **Input (Stacks): Serre vanishing for numerically positive divisors.**
If `O(D)` is numerically positive (`NumericallyPositiveDivisor`), then for
every divisor `E` there is `n₀` with `Hᵠ(X, O(nD + E)) = 0` for all
`n ≥ n₀` and all `q > 0`.

Source chain in Axiom Math's Stacks (commit `c496df0d9`):
1. **Tag 0B5Y** (`AlgebraicGeometry.isAmple_iff_forall_invertibleCurveDegree_reducedComponent_pos`,
   StacksFrontier/AlgebraicGeometry/AmpleDegreeCriterion/ComponentCriterion.lean;
   one direction in ComponentPositivity.lean): on a proper scheme of
   dimension `≤ 1` over a field, an invertible sheaf is ample iff its degree
   on every one-dimensional irreducible component (reduced structure) is
   positive. Applied to every closed fibre `X_v` (components = the vertical
   primes over `v`) and to the generic fibre `X_K` (degree = generic degree).
   The degree here is the native restriction degree; Stacks's
   `invertibleCurveDegree` (Tag 0AYR, Variety/Curve/Degree.lean) is defined
   by `χ(L) − χ(O)` and Tags 0BS0/0BS1 (CurveIntersectionNumber/Basic.lean)
   identify it with the intersection number.
2. **Tag 0D2N** (`Stacks.AmpleFibreNeighbourhood.exists_mem_isRelativelyAmple_of_isAmple_fibre`,
   AmpleFibreNeighbourhood/RelativelyAmpleNeighbourhood.lean): ample on the
   fibre over `y` ⇒ relatively ample over a neighbourhood of `y` (`f` proper,
   base Noetherian); `Spec 𝓞_K` is quasi-compact and relative ampleness is
   local on the base (Tag 01VH, RelativeAmple/Basic.lean).
3. **Tag 01VK** (`isRelativelyAmple_iff_isAmple`, RelativeAmpleAffineBase/Basic.lean):
   over an affine base, relatively ample ⇔ ample.
4. **Tag 0B5T, clause (4)**
   (`Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist`,
   ProperAmpleCohomology/Basic.lean): `X` proper over a Noetherian ring,
   `ℒ` ample, `ℱ` coherent ⇒ `∃ d₀, ∀ d ≥ d₀, ∀ p > 0, Hᵖ(X, ℱ ⊗ ℒ^{⊗ d}) = 0`.
5. **Tag 03FD** comparison `Hgroup ≅ HR` (module docstring).

Translation: `ℱ ⊗ ℒ^{⊗ d}` becomes `O(dD + E)`; one `n₀` serves every
`q > 0` exactly as in Stacks's statement. -/
def StacksSerreVanishingDivisor : Prop :=
  ∀ D E : RR.Divisor C, NumericallyPositiveDivisor C hregular hdim D →
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ q : ℕ, 0 < q →
      Subsingleton (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim (n • D + E)) q)

/-- **Input (Stacks): finiteness of the cohomology of a proper scheme.**
For every divisor `E` and degree `q`, `Hᵠ(X, O(E))` is a finitely generated
`𝓞_K`-module.

Source: **Tag 0B5T, clause (3)**
(`Stacks.AlgebraicGeometry.ProperAmpleCohomology.moduleFinite_cohomology`,
ProperAmpleCohomology/CohomologyFinite.lean), which is the ampleness-free
`moduleFinite_cohomology_of_isProper` (**Tag 02O6**, coherent `ℱ` on `X`
proper over a Noetherian ring `R` ⇒ `Hᵖ(X, ℱ)` finite over `R`), at
`R = 𝓞_K`, `ℱ = O(E)` (coherent: locally free of rank one on a Noetherian
scheme). Translation: Stacks's `R`-module structure is
`restrictScalars (specAlgebraRingHom R f)`; the repository's is through
`baseHom C.f`; both are multiplication by the pulled-back global function. -/
def StacksProperCohomologyFinite : Prop :=
  ∀ (E : RR.Divisor C) (q : ℕ),
    Module.Finite (𝓞 K) (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim E) q)

/-- **`StacksProperCohomologyFinite` is proved on the branch** (no Stacks
citation needed): `curve_HR_finite` (RequestProject/DRR/Divisor/CurveCrossEffect.lean,
from `arithmeticCurve_Hq_finite`, RequestProject/ProjectiveFiniteness/ArithmeticCurve.lean)
gives finiteness of `Hᵠ(X, L)` over `𝓞_K` for every line bundle `L` on the
projective flat curve, via the closed embedding into `ℙᴺ_{𝓞_K}`. -/
theorem stacksProperCohomologyFinite_holds : StacksProperCohomologyFinite C hregular hdim :=
  fun E q => ArithCoh.DRR.Divisor.curve_HR_finite C _ (RR.divisorSheaf_locallyRankOne C hregular hdim E) q

include hregular hdim in
/-- **Serre vanishing for the very ample twist, proved on the branch.** For
`O_X(n) = ι^* O(n)` (`curveAmpleTwist`, `ι` the closed embedding into
`ℙᴺ_{𝓞_K}`) and every divisor `E`, `H¹(X, O(E) ⊗ O_X(n)) = 0` for `n ≫ 0`
(`arithmeticCurve_eventually_globallyGenerated_H1_vanishing`,
RequestProject/DRR/Divisor/CurveSerreVanishing.lean). This is the special case
of `StacksSerreVanishingDivisor` for the hyperplane class, in degree one; the
general numerically positive `D` still needs the Stacks input (and an
identification `O(nD + E) ≅ O(E) ⊗ O(D)^{⊗ n}`, which the branch's
list-ordered `RR.divisorSheaf` does not provide). -/
theorem serreVanishing_curveAmpleTwist (E : RR.Divisor C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Subsingleton (HR (baseHom C.f) (ArithCoh.RelativeCanonical.sheafTensor
        (RR.divisorSheaf C hregular hdim E) (ArithCoh.DRR.Divisor.curveAmpleTwist C n)) 1) := by
  obtain ⟨n₀, hn₀⟩ := ArithCoh.DRR.Divisor.arithmeticCurve_eventually_globallyGenerated_H1_vanishing
    C _ (RR.divisorSheaf_locallyRankOne C hregular hdim E)
  exact ⟨n₀, fun n hn => (hn₀ n hn).2⟩

/-- **Zhang, `1.5 ⇒ 1.3`, `H¹ = 0`, from the Stacks inputs.** For a
numerically positive `D` and any `E`, `H¹(X, O(nD + E)) = 0` for `n ≫ 0`,
and every such group is a finitely generated `𝓞_K`-module. Zhang deduces
the vanishing from fibrewise vanishing plus `subsingleton_of_prime_smul_surjective`;
with Stacks's Serre vanishing over `𝓞_K` it is immediate. -/
theorem zhang_h1_vanishing_of_stacks
    (hSerre : StacksSerreVanishingDivisor C hregular hdim)
    (D E : RR.Divisor C) (hD : NumericallyPositiveDivisor C hregular hdim D) :
    (∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Subsingleton (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim (n • D + E)) 1)) ∧
    ∀ n : ℕ, Module.Finite (𝓞 K)
      (HR (baseHom C.f) (RR.divisorSheaf C hregular hdim (n • D + E)) 1) := by
  obtain ⟨n₀, hn₀⟩ := hSerre D E hD
  exact ⟨⟨n₀, fun n hn => hn₀ n hn 1 one_pos⟩, fun n => stacksProperCohomologyFinite_holds C hregular hdim _ 1⟩

end ArithCoh.Zhang
