import FaltingsNoetherTheorem6
import FaltingsIfaceDelta
import FaltingsCanonicalCartierRiemannRoch
import RequestProject.Theta.Core.Theta
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.RingTheory.Length

/-! # Moduli interface: shapes for N05, N06, N07, N12, N13 and d8 `FaltingsModuliInput`

N lane, milestone M16 follow-up. Faltings 1984, §6, pp.412–416 [p✓]. These are the
consumer-side shapes the Deligne session proves against. Route C (M9M_PROBE.md §4–§5):
N14 consumes only **d8**, which packages N05, N06, N07 (global part), N12 and the final
comparison S9. The row shapes record what each row contributes. The theorems at the end
connect the shapes:
* `faltingsModuliInput_of_boundaryCoefficientsOne`: the N12 shape (with the
  degree identifications of the λ-lines) implies d8;
* `faltingsNoether_delta`: N14 as printed (p.416), from d8 and N03.

## Arithmetic surfaces and the normalization parameter

`FaltingsModuliSurface K` bundles an LCI arithmetic surface with the Props used
everywhere (integral, regular, dim ≤ 2, smooth geometrically irreducible generic fibre)
and **semistability** (`FaltingsModuliSemistable`, concrete: reduced fibres whose singular
points are ordinary double points, i.e. the tangent cone is a reduced conic).

Some objects that d8 compares are not yet defined in the tree. They enter as ONE explicit
parameter `N : FaltingsModuliNormalization g`, which is not a hypothesis: it is the slot
for the canonical choices, and d8 is to be asserted only at those choices:
* `P`, `A` (partition and area density; A must be μ_Ar: M3),
* `ν0` (the normalization of the λ-metric: T1-N, M5d),
* `omegaHat`, `eOmegaHat` (ω̂ = O(K̂) with the Arakelov metric: M5ce),
* `thetaNorm`, `detNorm` (‖θ‖(P₁+…+P_g−Q) and ‖det ω_j(P_k)‖ of d5: D02 and G01/G05, M8c),
* `lambdaOmega`, `lambdaOmega2` (λ(p_*ω), λ(p_*ω^{⊗2}) with Theorem-1 metrics: M8c/M5d).
Each later milestone replaces one field by a definition. At a non-canonical `N`, d8 is
false, so `FaltingsModuliInput g N` must never be assumed at one.

## No free field in a conclusion

* d8 quantifies the Mumford input `M` and its lines universally. The hypotheses
  `lam1.degree = χ(ω̂)`, `lam2.degree = χ(ω̂ + ω̂)` pin the left side, which is then
  `13 χ(ω̂) - χ(ω̂ + ω̂) - Σᶠ_v δ_v` (`FaltingsMumfordInput.infiniteDelta_sum_eq`).
* `c` is existentially quantified, uniform in `K`, `X` and the place; no value is fixed
  (p.416: "some fixed constant"). It absorbs T1-N, the 2^{-g/2} of D02 and the μ₄ of N09.
* d4 stays as it is (±1 normalization only). d8 uses the summed form, which needs only the
  product formula.

## N05, N06 (Siegel space)

There is no A_g, Satake compactification, Hartogs or GAGA in the tree or in Mathlib. What
the proof consumes from N05 + N06 (M9M_PROBE.md S3–S4) is stated on Siegel space
`H_g = {Z symmetric, Im Z > 0}` (`ArithCoh.Theta.IsSiegel`) with the level-2 congruence
subgroup Γ(2) ⊆ Sp(2g, ℤ) acting by `Z ↦ (AZ + B)(CZ + D)⁻¹`:
* N05 → `FaltingsModuliKoecherBounded g` (boundary of codim g ≥ 2, then Hartogs: a
  Γ(2)-invariant holomorphic function is bounded on `Im Z ≥ 1`);
* N06 → `FaltingsModuliUnitConstant g` (a nowhere-zero holomorphic function whose modulus
  is Γ(2)-invariant is constant: "an analytic isomorphism is a constant multiple of an
  algebraic one" on finite covers of A_g).
Holomorphy is on the coordinates `Fin g → Fin g → ℂ`, because `Matrix` carries no global
norm.

## N07

The stacks Q → A_g, P → M_g and the cartesian square over ℤ[1/2] belong to d8. The pointwise
content is `FaltingsModuliThetaCharacteristics g`: 2^{2g} half-integral characteristics, of
which 2^{g-1}(2^g + 1) are even (`HalfChar.dot` even). That is the degree 2^{2g} of the
covers and the even/odd split of symmetric theta divisors.

## N12 and N13

* N12 (`c_j = 1`) → `FaltingsModuliBoundaryCoefficientsOne g N`. This is the per-place form
  of Faltings's isomorphism `λ^{13} ≅ λ(ω²) ⊗ O(Σ c_j Δ_j)`, which multiplies norms by
  const·exp(δ), evaluated at X with all `c_j = 1`. It says there is a section `s` of the
  Mumford line of the canonical λ's with `ord_v s = nodeCount v` (no boundary correction:
  c_j = 1) and `-log ‖s‖_w = δ(X_w) + c`.
* N13 (node geometry, p.415: `Y² = Z² = -1`, `Y·Z = 1`) → `FaltingsModuliNodeGeometry`,
  stated with the actual pairing on a regular semistable X whose fibre over v is `Y ∪ Z`
  with a single rational node: `(Y,Y) = (Z,Z) = -log q_v`, `(Y,Z) = log q_v` (the pairing is
  `Σ_p (·,·)_p log Np`). The spin-cohomology vanishing of N13 is the Θ lane's
  `SpinThetaVanishing`.
-/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module IsDedekindDomain
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Jorgenson.OmegaAdjKaehler ArithCoh.Jorgenson.DeligneDualLine
open ArithCoh.Jorgenson.Degeneration.FaltingsOriginalPointOmegaAdjKaehler
open ArithCoh.Projective ArithCoh.Mumford.ExternalTensorSections
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.CanonicalCartier
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.Noether

local instance faltingsIfaceModuliTopology {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-! ### N05, N06: Siegel space and Γ(2) -/

section Siegel

/-- Siegel space `H_g` in the coordinates `Fin g → Fin g → ℂ`. -/
def faltingsModuliSiegelSpace (g : ℕ) : Set (Fin g → Fin g → ℂ) :=
  {Z | ArithCoh.Theta.IsSiegel (Matrix.of Z)}

/-- The level-2 congruence subgroup `Γ(2) = {γ ∈ Sp(2g, ℤ) | γ ≡ 1 mod 2}`. -/
def faltingsModuliGammaTwo (g : ℕ) : Set (Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :=
  {γ | γ ∈ Matrix.symplecticGroup (Fin g) ℤ ∧ γ.map (Int.castRingHom (ZMod 2)) = 1}

/-- `γ · Z = (A Z + B)(C Z + D)⁻¹` for `γ = (A B; C D)`. -/
def faltingsModuliSiegelAct {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (Z : Fin g → Fin g → ℂ) : Fin g → Fin g → ℂ :=
  let γc := γ.map (Int.castRingHom ℂ)
  Matrix.of.symm ((γc.toBlocks₁₁ * Matrix.of Z + γc.toBlocks₁₂) *
    (γc.toBlocks₂₁ * Matrix.of Z + γc.toBlocks₂₂)⁻¹)

/-- **N05, consumed form** (Satake boundary of codim g ≥ 2, plus Hartogs = Koecher): every
Γ(2)-invariant holomorphic function on `H_g` is bounded on `{Im Z ≥ 1}`. -/
def FaltingsModuliKoecherBounded (g : ℕ) : Prop :=
  2 ≤ g → ∀ f : (Fin g → Fin g → ℂ) → ℂ,
    DifferentiableOn ℂ f (faltingsModuliSiegelSpace g) →
    (∀ γ ∈ faltingsModuliGammaTwo g, ∀ Z ∈ faltingsModuliSiegelSpace g,
      f (faltingsModuliSiegelAct γ Z) = f Z) →
    BddAbove ((fun Z => ‖f Z‖) ''
      {Z ∈ faltingsModuliSiegelSpace g | ((Matrix.of Z).map Complex.im - 1).PosSemidef})

/-- **N06, consumed form**: a nowhere-zero holomorphic function on `H_g` (g ≥ 2) whose
modulus is Γ(2)-invariant (invariance up to a unitary character, as for finite covers of
A_g) is constant. -/
def FaltingsModuliUnitConstant (g : ℕ) : Prop :=
  2 ≤ g → ∀ f : (Fin g → Fin g → ℂ) → ℂ,
    DifferentiableOn ℂ f (faltingsModuliSiegelSpace g) →
    (∀ Z ∈ faltingsModuliSiegelSpace g, f Z ≠ 0) →
    (∀ γ ∈ faltingsModuliGammaTwo g, ∀ Z ∈ faltingsModuliSiegelSpace g,
      ‖f (faltingsModuliSiegelAct γ Z)‖ = ‖f Z‖) →
    ∃ a : ℂ, ∀ Z ∈ faltingsModuliSiegelSpace g, f Z = a

/-- **N07, pointwise form**: there are `2^{2g}` half-integral characteristics, and
`2^{g-1}(2^g + 1)` of them are even. -/
def FaltingsModuliThetaCharacteristics (g : ℕ) : Prop :=
  1 ≤ g →
    Fintype.card (ArithCoh.Theta.HalfChar (Fin g)) = 2 ^ (2 * g) ∧
    (Finset.univ.filter fun c : ArithCoh.Theta.HalfChar (Fin g) => Even c.dot).card =
      2 ^ (g - 1) * (2 ^ g + 1)

end Siegel

/-! ### Semistability and arithmetic surfaces -/

section Surfaces

variable {K : Type} [Field K] [NumberField K]

/-- An **ordinary double point** (local ring of a curve over a perfect field): embedding
dimension 2, dimension 1, Hilbert–Samuel function `ℓ(R/m^{n+1}) = 2n + 1` (multiplicity 2),
and reduced tangent cone (`f ∈ m^n`, `f² ∈ m^{2n+1}` ⇒ `f ∈ m^{n+1}`): the tangent cone is a
conic that is reduced over the algebraic closure, so it is two distinct lines. -/
def FaltingsModuliOrdinaryDoublePoint (R : Type*) [CommRing R] [IsLocalRing R] : Prop :=
  (IsLocalRing.maximalIdeal R).spanFinrank = 2 ∧ ringKrullDim R = 1 ∧
  (∀ n : ℕ, Module.length R (R ⧸ IsLocalRing.maximalIdeal R ^ (n + 1)) =
    ((2 * n + 1 : ℕ) : ℕ∞)) ∧
  ∀ (n : ℕ) (f : R), f ∈ IsLocalRing.maximalIdeal R ^ n →
    f ^ 2 ∈ IsLocalRing.maximalIdeal R ^ (2 * n + 1) → f ∈ IsLocalRing.maximalIdeal R ^ (n + 1)

/-- **Semi-stable** (Theorem 6's hypothesis, over the finite places): every closed fibre is
reduced and its singular points are ordinary double points. (κ(v) is finite, hence perfect,
so reducedness and the tangent-cone condition are geometric.) -/
def FaltingsModuliSemistable (C : ProjectiveFlatRelativeCurve K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K),
    IsReduced (C.f.fiber (faltingsNoetherBasePoint v)) ∧
    ∀ x ∈ faltingsNoetherFibreSingularSet C v,
      FaltingsModuliOrdinaryDoublePoint
        ((C.f.fiber (faltingsNoetherBasePoint v)).presheaf.stalk x)

/-- A semi-stable regular arithmetic surface over `O_K` (Theorem 6, p.412), bundled with the
Props every statement here uses. -/
structure FaltingsModuliSurface (K : Type) [Field K] [NumberField K] where
  C : LCIProjectiveFlatRelativeCurve K
  integral : IsIntegral C.X
  regular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y)
  dim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2
  smooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)
  geomIrred : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve)
  semistable : FaltingsModuliSemistable C.toProjectiveFlatRelativeCurve

/-- `X` is integral (registered as an instance, so no statement needs `haveI`). -/
instance FaltingsModuliSurface.instIsIntegral (X : FaltingsModuliSurface K) : IsIntegral X.C.X :=
  X.integral

/-- The underlying projective flat curve. -/
abbrev FaltingsModuliSurface.C₀ (X : FaltingsModuliSurface K) : ProjectiveFlatRelativeCurve K :=
  X.C.toProjectiveFlatRelativeCurve

/-- `X_w` is connected (built). -/
theorem FaltingsModuliSurface.connected (X : FaltingsModuliSurface K) (w : InfinitePlace K) :
    PreconnectedSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred

end Surfaces

/-! ### The normalization parameter -/

/-- **The slot for the canonical normalizations** (not a hypothesis; see the module doc).
Each field is replaced by a definition in a later milestone: `P`, `A` (A = μ_Ar, M3),
`ν0` (T1-N, M5d), `omegaHat`/`eOmegaHat` (ω̂, M5ce), `thetaNorm`/`detNorm` (D02, G01/G05,
M8c), `lambdaOmega`/`lambdaOmega2` (Theorem-1 λ-lines, M8c/M5d). -/
structure FaltingsModuliNormalization (g : ℕ) where
  P : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K), ComplexFibreFiniteFramePartition X.C₀ w.embedding X.smooth
      (SheafOfModules.unit X.C.X.ringCatSheaf)
  A : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K), ComplexFibreSmoothAreaDensity X.C₀ w.embedding X.smooth
      (SheafOfModules.unit X.C.X.ringCatSheaf)
  ν0 : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K), pointLambda X.C₀ w.embedding (complexLine X.C₀ w.embedding
      (SheafOfModules.unit X.C.X.ringCatSheaf)) → ℝ
  ν0_hom : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K) (c : ℂ) x, ν0 K X w (c • x) = ‖c‖ * ν0 K X w x
  ν0_pos : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K) x, x ≠ 0 → 0 < ν0 K X w x
  omegaHat : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    RR.Divisor X.C₀
  eOmegaHat : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    RR.divisorSheaf X.C₀ X.regular X.dim (omegaHat K X) ≅ omegaAdj X.C
  thetaNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) →
      ComplexRationalPoint X.C₀ w.embedding → ℝ
  detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ
  lambdaOmega : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
    ArithCoh.Parshin.MetrizedFractionalLine K
  lambdaOmega2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
    ArithCoh.Parshin.MetrizedFractionalLine K

section Normalized

variable {g : ℕ} (N : FaltingsModuliNormalization g)
  {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- The Arakelov pairing of `X` at the normalization `N`. -/
def faltingsModuliPairing : AdditiveIntersection (RR.Divisor X.C₀) :=
  actualRRIntersection X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected

/-- `χ(D)` (Green–Haar Euler characteristic) of `X` at the normalization `N`. -/
def faltingsModuliChi (D : RR.Divisor X.C₀) : ℝ :=
  actualRRGreenHaarChi X.C₀ X.regular X.dim X.smooth (N.P K X) (N.A K X) X.connected
    (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) D

/-- `δ(X_w)` (d5) at the normalization `N`, genus `g`. -/
def faltingsModuliDelta (w : InfinitePlace K) : ℝ :=
  faltingsDelta X.C₀ w.embedding X.smooth (N.P K X w) (N.A K X w) (X.connected w) g
    (N.thetaNorm K X w) (N.detNorm K X w)

/-- **Genus** `g` of the generic fibre: `deg ω_{X_K} = 2g - 2`, read through the actual
pairing with the fibre at infinity: `(K_X, F_w) = ε_w (2g - 2)` (d1 `fibre_right`). -/
def FaltingsModuliHasGenus (g' : ℕ) : Prop :=
  ∀ w : InfinitePlace K,
    (faltingsModuliPairing N X).pair (frrCanonicalOmegaRel X.C X.regular X.dim)
        (infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w 1) =
      (w.mult : ℝ) * (2 * (g' : ℝ) - 2)

end Normalized

/-! ### d8 -/

/-- **d8. `FaltingsModuliInput g N`** (Route C, M9M_PROBE.md §5; permanent named hypothesis
packaging N05, N06, N07 global part, N12 and the comparison S9 of p.416). For genus `g ≥ 2`
there is ONE real constant `c` such that for every number field `K`, every semi-stable
regular `X/O_K` of genus `g`, and every Mumford input `M` (d4) whose lines have the degrees
`χ(ω̂)`, `χ(ω̂ + ω̂)`:
`Σ_w ε_w · mumfordNormDefect M w = Σ_w ε_w · (δ(X_w) + c)`.
Summed over the places; no value of `c` is fixed. Asserted only at the canonical `N`. -/
structure FaltingsModuliInput (g : ℕ) (N : FaltingsModuliNormalization g) : Prop where
  two_le : 2 ≤ g
  arch_defect : ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    FaltingsModuliHasGenus N X g →
    ∀ (lam1 lam2 : ArithCoh.Parshin.MetrizedFractionalLine K) (mumfordScalar : K)
      (M : FaltingsMumfordInput X.C₀ lam1 lam2 mumfordScalar),
      lam1.degree = faltingsModuliChi N X (N.omegaHat K X) →
      lam2.degree = faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X) →
      ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w =
        ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta N X w + c)

/-! ### N12 and N13 -/

/-- **N12, consumed form (`c_j = 1`)**: Faltings's isomorphism
`λ(p_*ω)^{⊗13} ≅ λ(p_*ω^{⊗2}) ⊗ O(Σ c_j Δ_j)` multiplies norms by const·exp(δ); evaluated at
`X` with all `c_j = 1` it gives a section `s` of the Mumford line of the canonical λ-lines
with `ord_v s = nodeCount v` and `-log ‖s‖_w = δ(X_w) + c`, for one constant `c`. -/
def FaltingsModuliBoundaryCoefficientsOne (g : ℕ) (N : FaltingsModuliNormalization g) : Prop :=
  ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    FaltingsModuliHasGenus N X g →
    ∃ s : K, s ≠ 0 ∧
      (∀ v : HeightOneSpectrum (𝓞 K),
        faltingsNoetherSectionOrd (faltingsMumfordLine (N.lambdaOmega K X)
          (N.lambdaOmega2 K X)) s v = (faltingsNoetherNodeCount X.C₀ v : ℤ)) ∧
      ∀ w : InfinitePlace K,
        -faltingsNoetherSectionLogNorm (faltingsMumfordLine (N.lambdaOmega K X)
          (N.lambdaOmega2 K X)) s w = faltingsModuliDelta N X w + c

/-- **N13, node geometry (p.415: `Y² = Z² = -1`, `Y·Z = 1`)**, for the actual pairing: on a
semi-stable regular `X` whose closed fibre over `v` has exactly the two components `Y ≠ Z`
and a single (rational) singular point, `(Y,Y) = (Z,Z) = -log q_v` and `(Y,Z) = log q_v`. -/
def FaltingsModuliNodeGeometry {g : ℕ} (N : FaltingsModuliNormalization g)
    {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K) : Prop :=
  ∀ (v : HeightOneSpectrum (𝓞 K)) (Y Z : RR.Prime X.C₀), Y ≠ Z →
    (∀ p : RR.Prime X.C₀, X.C₀.f p.1 = faltingsNoetherBasePoint v ↔ p = Y ∨ p = Z) →
    faltingsNoetherNodeCount X.C₀ v = 1 →
    (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Y)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Y) =
      -Real.log (faltingsNoetherResidueCard v : ℝ) ∧
    (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Z)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Z) =
      -Real.log (faltingsNoetherResidueCard v : ℝ) ∧
    (faltingsModuliPairing N X).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Y)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) Z) =
      Real.log (faltingsNoetherResidueCard v : ℝ)

/-! ### How the shapes are consumed -/

/-- **N12 ⇒ d8.** If the canonical λ-lines have the degrees `χ(ω̂)`, `χ(ω̂ + ω̂)` (X02,
T1-N), then the N12 shape gives d8. Proof: the degree formula of d4 applied to the N12
section and to every Mumford input. -/
theorem faltingsModuliInput_of_boundaryCoefficientsOne {g : ℕ}
    (N : FaltingsModuliNormalization g) (hg : 2 ≤ g)
    (hN12 : FaltingsModuliBoundaryCoefficientsOne g N)
    (hdeg1 : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      (N.lambdaOmega K X).degree = faltingsModuliChi N X (N.omegaHat K X))
    (hdeg2 : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      (N.lambdaOmega2 K X).degree =
        faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X)) :
    FaltingsModuliInput g N := by
  obtain ⟨c, hc⟩ := hN12
  refine ⟨hg, c, ?_⟩
  intro K _ _ X hgen lam1 lam2 mumfordScalar M hlam1 hlam2
  obtain ⟨s, hs, hord, hnorm⟩ := hc K X hgen
  have hsec := faltingsNoether_degree_eq_section
    (faltingsMumfordLine (N.lambdaOmega K X) (N.lambdaOmega2 K X)) hs
  rw [faltingsMumfordLine_degree, hdeg1, hdeg2] at hsec
  have hfin : (∑ᶠ v : HeightOneSpectrum (𝓞 K),
      (faltingsNoetherSectionOrd (faltingsMumfordLine (N.lambdaOmega K X)
        (N.lambdaOmega2 K X)) s v : ℝ) * Real.log (faltingsNoetherResidueCard v : ℝ)) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v := by
    refine finsum_congr fun v => ?_
    rw [hord v, faltingsNoetherFiniteDelta]
    push_cast
    ring
  have hinf : ∑ w : InfinitePlace K, (w.mult : ℝ) *
        faltingsNoetherSectionLogNorm (faltingsMumfordLine (N.lambdaOmega K X)
          (N.lambdaOmega2 K X)) s w =
      -∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta N X w + c) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hnorm w]
    ring
  rw [hfin, hinf] at hsec
  have hM := M.infiniteDelta_sum_eq
  rw [hlam1, hlam2] at hM
  have hdef : ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w =
      ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w := rfl
  rw [hdef, hM]
  linarith

set_option maxHeartbeats 1000000 in
/-- **N14 as printed (p.416), from d8 and N03.** There is one constant `c` such that for
every semi-stable regular `X/O_K` of genus `g` (with the M7 inputs: `hκ` = M5ce and a
Mumford input `M` whose lines have degrees `χ(ω̂)`, `χ(ω̂ + ω̂)`):
`χ(ω̂) = (1/12)((ω̂, ω̂) + Σᶠ_v δ_v + Σ_w ε_w (δ(X_w) + c))`.
Hypotheses: `hmod` (d8) and, per surface, `hκ`, `M`, `hlam1`, `hlam2`. -/
theorem faltingsNoether_delta {g : ℕ} (N : FaltingsModuliNormalization g)
    (hmod : FaltingsModuliInput g N) :
    ∃ c : ℝ, ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
      FaltingsModuliHasGenus N X g →
      (∀ D : RR.Divisor X.C₀,
          actualRRLineBundleCanonicalPairing X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
              X.connected (N.omegaHat K X) (N.eOmegaHat K X) D =
            (faltingsModuliPairing N X).pair D (N.omegaHat K X)) →
      ∀ (lam1 lam2 : ArithCoh.Parshin.MetrizedFractionalLine K) (mumfordScalar : K)
        (_M : FaltingsMumfordInput X.C₀ lam1 lam2 mumfordScalar),
        lam1.degree = faltingsModuliChi N X (N.omegaHat K X) →
        lam2.degree = faltingsModuliChi N X (N.omegaHat K X + N.omegaHat K X) →
        faltingsModuliChi N X (N.omegaHat K X) =
          (1 / 12 : ℝ) * ((faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) +
            ((∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta X.C₀ v) +
              ∑ w : InfinitePlace K, (w.mult : ℝ) * (faltingsModuliDelta N X w + c))) := by
  obtain ⟨c, hc⟩ := hmod.arch_defect
  refine ⟨c, ?_⟩
  intro K _ _ X hgen hκ lam1 lam2 mumfordScalar M hlam1 hlam2
  have h6 := faltingsNoether_theorem6 X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
    (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) X.geomIrred (N.omegaHat K X) (N.eOmegaHat K X)
    hκ lam1 lam2 mumfordScalar M hlam1 hlam2
  have hsum := hc K X hgen lam1 lam2 mumfordScalar M hlam1 hlam2
  have hdef : ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w =
      ∑ w : InfinitePlace K, (w.mult : ℝ) * mumfordNormDefect M w := rfl
  rw [hdef, hsum] at h6
  exact h6

end ArithCoh.Faltings.Noether
