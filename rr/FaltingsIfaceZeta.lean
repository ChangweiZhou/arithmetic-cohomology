import FaltingsRRFibreDivisor
import FaltingsRRPublicNamesUnfold
import FaltingsIfaceModuli
import RequestProject.Faltings.Calculus.OriginalVerticalComponentGeometry
import RequestProject.Projective.P1Structure
import RequestProject.Faltings.OriginalCohomologyMixedJacobian

/-! # d10. The zeta setup interface `FaltingsZetaSetup` (Z lane, M21b, row Z01)

Faltings 1984, §8, pp. 419–420 [p✓]: "`X` denotes a semi-stable regular algebraic curve of
genus `g` over `B = Spec R` ... `L` is an Arakelov divisor on `X` with the property that
`⟨L, D⟩ ≥ 0` for any effective (= positive) divisor `D`, and that the irreducible components of
fibres perpendicular to `L` are the projective lines (which have self-intersection `−2`). We
further assume that `r = deg(L)` is positive."

**Label.** The roadmap (FRR_ROADMAP_NOETHER.md rev 4, §4) calls this interface "d8". The label
d8 is already taken by `FaltingsModuliInput` (rr/FaltingsIfaceModuli.lean), so this interface
is **d10**.

## The interface

`FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L : Prop` has only Prop fields, over
the built objects:
* the pairing is A04, the actual intersection `actualRRIntersection` through the d1 instance
  `ArakelovPairingSpec.actual` (every `ArakelovPairingSpec` equals it: `pair_unique`);
* the fibre components are the components of A01's full fibre `actualRRFibreDivisor C hregular 𝔭`
  (used directly, not as a hypothesis);
* the projective line is the literal component scheme `originalVerticalComponentScheme` with its
  map to `Spec κ(𝔭)`, compared with `ℙ¹ = Proj k[X₀,X₁]` (`ArithCoh.P1Geom.P1Proj`).

Fields:
* `semistable`: `X` is semi-stable (`FaltingsModuliSemistable`, reused from d8 `FaltingsModuli*`);
* `pos`: `0 ≤ ⟨L, D⟩` for every effective `D = (D_f, (λ_w)_w)`, i.e. `D_f ≥ 0` and all `λ_w ≥ 0`;
* `minus2`: every component `c` of a full fibre `F_𝔭` with `⟨L, c⟩ = 0` is a (−2)-curve
  (`FaltingsZetaMinusTwoCurve`): its component scheme is isomorphic over `κ(𝔭)` to `ℙ¹_k` for a
  finite extension `k/κ(𝔭)`, and `⟨c, c⟩ = −2 log #k`;
* `deg_pos`: `0 < r = deg L_K` (the generic degree `faltingsZetaDegree`);
* `one_le_genus`: `1 ≤ g`, with `g = dim_K H¹(X_K, O)` (`faltingsZetaGenus`).

No field mentions ζ, its abscissa or its pole, and there is no data field (rule (f)3).

## Z01 FLAG: the printed "(This implies g > 1, ...)" is NOT used (decision 10)

On p.420 Faltings writes "(This implies g > 1, and we may then choose ω_X for L.)". This does
not follow from the displayed hypotheses: on `X = ℙ¹_{O_K}` (genus 0, smooth, so every fibre is
irreducible and no component is perpendicular to `L`) a divisor `L = O(1)` shifted by a large
positive multiple of the fibres at infinity has `⟨L, D⟩ ≥ 0` for every effective `D` and
`deg L = 1 > 0`. Hence `1 ≤ g` is carried as the separately named field `one_le_genus`; no
theorem here or downstream may derive it, or `g > 1`, from the other fields. (The proof of
Theorem 8 divides by `2gd`, p.421, and needs only `1 ≤ g`.) The counterexample is recorded here as
a remark; it is not formalized.

## Deviations

1. The (−2)-curve condition allows `ℙ¹` over a finite extension `k` of `κ(𝔭)` (a non-split
   component of a semi-stable fibre). The self-intersection `−2` is then measured over `k`:
   `⟨c, c⟩ = −2 log #k = −2 [k : κ(𝔭)] log N𝔭`, in the normalization of A04 (vertical
   self-intersections are `κ(𝔭)`-degrees times `log N𝔭`). For `k = κ(𝔭)` this is the printed
   `C² = −2`.
2. `semistable` is an added field: the setting of §8 (p.419) assumes `X` semi-stable.

## Also proved (consequences of the fields; nothing is unfolded)

* `FaltingsZetaSetup.pair_prime_nonneg`: `0 ≤ ⟨L, c⟩` for every prime divisor `c`;
* `FaltingsZetaSetup.pair_infiniteFibre`: `⟨L, F_w⟩ = ε_w r`, and `pair_infiniteFibre_pos`;
* `FaltingsZetaSetup.genus_ne_zero`.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical BigOperators

namespace ArithCoh.Faltings.Zeta

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-! ### Objects that do not need the pairing -/

/-- An Arakelov divisor `D = (D_f, (λ_w))` is **effective** (= positive, p.419) when all its
finite multiplicities and all its fibre coefficients at infinity are `≥ 0`. -/
def FaltingsZetaEffective (D : RR.Divisor C) : Prop :=
  0 ≤ D.1 ∧ 0 ≤ D.2

/-- A prime divisor is effective. -/
theorem faltingsZetaEffective_finitePrime (c : RR.Prime C) :
    FaltingsZetaEffective C (finitePrime (RR.Prime C) (InfinitePlace K) c) :=
  ⟨Finsupp.single_nonneg.mpr zero_le_one, le_refl _⟩

/-- The genus `g = dim_K H¹(X_K, O_{X_K})` of the generic fibre (via flat base change,
`K ⊗ H¹(X, O_X)`). -/
def faltingsZetaGenus : ℕ :=
  originalHRRank C (SheafOfModules.unit C.X.ringCatSheaf) 1

/-- The finite place below a vertical prime divisor. -/
def faltingsZetaPlace (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥) :
    HeightOneSpectrum (𝓞 K) :=
  ⟨(C.f c.1).asIdeal, (C.f c.1).isPrime, hc⟩

theorem faltingsZetaPlace_asIdeal (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥) :
    (faltingsZetaPlace C c hc).asIdeal = (C.f c.1).asIdeal := rfl

theorem faltingsZetaPlace_base (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥) :
    C.f c.1 = originalFiniteBasePrime (faltingsZetaPlace C c hc) :=
  PrimeSpectrum.ext rfl

section Integral
variable [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

/-- The generic degree `deg D_K = Σ_p D_p [K(p) : K]` of a finite divisor (`r = deg L` is
`faltingsZetaDegree L.1`). -/
def faltingsZetaDegree (d : RR.Prime C →₀ ℤ) : ℝ :=
  finiteGenericDegree (RR.primeGenericDegree C hregular hdim) d

/-- A component of A01's full fibre `F_𝔭` lies over `𝔭`. -/
theorem faltingsZetaFibre_base {𝔭 : HeightOneSpectrum (𝓞 K)} {c : RR.Prime C}
    (h : c ∈ (RR.actualRRFibreDivisor C hregular 𝔭).1.support) :
    C.f c.1 = originalFiniteBasePrime 𝔭 :=
  PrimeSpectrum.ext ((RR.actualRRFibreDivisor_mem_support_iff C hregular 𝔭 c).mp h)

/-- Every vertical prime divisor is a component of the full fibre over its place (A01). -/
theorem faltingsZeta_mem_fibre_support (c : RR.Prime C) (hc : (C.f c.1).asIdeal ≠ ⊥) :
    c ∈ (RR.actualRRFibreDivisor C hregular (faltingsZetaPlace C c hc)).1.support :=
  (RR.actualRRFibreDivisor_mem_support_iff C hregular _ c).mpr rfl

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance faltingsIfaceZetaTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))

/-- **(−2)-curve** (p.420): the component `c` over `𝔭` is a projective line, i.e. its literal
component scheme is isomorphic over `κ(𝔭)` to `ℙ¹_k = Proj k[X₀,X₁]` for a finite extension
`k/κ(𝔭)`, and its self-intersection is `−2` over `k`: `⟨c, c⟩ = −2 log #k` (A04 pairing). -/
def FaltingsZetaMinusTwoCurve (𝔭 : HeightOneSpectrum (𝓞 K)) (c : RR.Prime C)
    (hc : C.f c.1 = originalFiniteBasePrime 𝔭) : Prop :=
  ∃ (k : Type) (_ : Field k)
    (_ : Algebra ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime 𝔭)) k)
    (_ : Module.Finite ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime 𝔭)) k)
    (e : originalVerticalComponentScheme C c 𝔭 hc ≅ ArithCoh.P1Geom.P1Proj k),
    e.hom ≫ ArithCoh.P1Geom.p1Struct k ≫ Spec.map (CommRingCat.ofHom (algebraMap
        ((Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime 𝔭)) k)) =
      originalVerticalComponentToResidueField C c 𝔭 hc ∧
    (ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected).pair
        (finitePrime (RR.Prime C) (InfinitePlace K) c)
        (finitePrime (RR.Prime C) (InfinitePlace K) c) =
      -2 * Real.log (Nat.card k)

/-- **d10. `FaltingsZetaSetup L`** (row Z01, p.419–420). Prop fields only:
* `semistable`: `X` is semi-stable;
* `pos`: `0 ≤ ⟨L, D⟩` for every effective Arakelov divisor `D`;
* `minus2`: every component `c` of a full fibre `F_𝔭` (A01) with `⟨L, c⟩ = 0` is a (−2)-curve;
* `deg_pos`: `0 < r = deg L_K`;
* `one_le_genus`: `1 ≤ g`, a separately named hypothesis (decision 10: Faltings' "this implies
  `g > 1`" does not follow from the other fields and is never used). -/
structure FaltingsZetaSetup (L : RR.Divisor C) : Prop where
  semistable : ArithCoh.Faltings.Noether.FaltingsModuliSemistable C
  pos : ∀ D : RR.Divisor C, FaltingsZetaEffective C D →
    0 ≤ (ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected).pair L D
  minus2 : ∀ (𝔭 : HeightOneSpectrum (𝓞 K)) (c : RR.Prime C)
    (hc : c ∈ (RR.actualRRFibreDivisor C hregular 𝔭).1.support),
    (ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected).pair L
        (finitePrime (RR.Prime C) (InfinitePlace K) c) = 0 →
      FaltingsZetaMinusTwoCurve C hregular hdim hSmooth P A hConnected 𝔭 c
        (faltingsZetaFibre_base C hregular hc)
  deg_pos : 0 < faltingsZetaDegree C hregular hdim L.1
  one_le_genus : 1 ≤ faltingsZetaGenus C

namespace FaltingsZetaSetup

variable {C hregular hdim hSmooth P A hConnected} {L : RR.Divisor C}

/-- `0 ≤ ⟨L, c⟩` for every prime divisor `c` (horizontal or vertical). -/
theorem pair_prime_nonneg (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (c : RR.Prime C) :
    0 ≤ (ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected).pair L
      (finitePrime (RR.Prime C) (InfinitePlace K) c) :=
  h.pos _ (faltingsZetaEffective_finitePrime C c)

/-- `⟨L, F_w⟩ = ε_w · r` (d1 `fibre_right`). -/
theorem pair_infiniteFibre (_h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (w : InfinitePlace K) :
    (ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected).pair L
        (infiniteFibre (RR.Prime C) (InfinitePlace K) w 1) =
      (w.mult : ℝ) * faltingsZetaDegree C hregular hdim L.1 :=
  ArakelovPairingSpec.fibre_right_one _ L w

/-- `⟨L, F_w⟩ > 0`. -/
theorem pair_infiniteFibre_pos (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L)
    (w : InfinitePlace K) :
    0 < (ArakelovPairingSpec.actual C hregular hdim hSmooth P A hConnected).pair L
        (infiniteFibre (RR.Prime C) (InfinitePlace K) w 1) := by
  rw [h.pair_infiniteFibre w]
  exact mul_pos (by exact_mod_cast w.mult_pos) h.deg_pos

/-- `g ≠ 0` (from the named field `one_le_genus` only). -/
theorem genus_ne_zero (h : FaltingsZetaSetup C hregular hdim hSmooth P A hConnected L) :
    faltingsZetaGenus C ≠ 0 :=
  Nat.one_le_iff_ne_zero.mp h.one_le_genus

end FaltingsZetaSetup

end Integral

end ArithCoh.Faltings.Zeta
