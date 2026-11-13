import FaltingsRRBaseChange
import FaltingsRRBaseChangeFinrank
import FaltingsTheorem5Reduced

/-! # A05 / X03 as ONE classical citation: `FaltingsArithmeticBaseChange`

Faltings 1984 uses base change `O_K → O_{K'}` (`K'/K` finite) in three places:
* p. 391 (A05): intersection numbers are multiplied by `[K' : K]`;
* p. 405 (X03): `χ(M ⊗ R') = [K' : K] χ(M)` "with the obvious notation for extending Haar measures";
* p. 410, proof of Theorem 5(b) (C05): "by extending basefields we are thus reduced to the case that
  `D = s(B)`" — for a semi-stable `X`, after a finite extension `K'/K` and resolution of the
  singularities of `X ×_{O_K} O_{K'}` the horizontal prime `D` becomes a sum of sections.
(p. 422, Z11 in the proof of Theorem 8, uses the same reduction; in the tree it sits inside the named
input `FaltingsZetaClassData.UniformEnvelope` and does not consume a base-change Prop.)

`FaltingsArithmeticBaseChange g N` packages these as one named classical input with three fields:
* `intersection` = `ActualRRIntersectionBaseChange` for EVERY base-change model `M` (the plain fibre
  product `X' = X ×_{O_K} O_{K'}` as a pullback square, assumed regular of dimension ≤ 2 — the case
  where no resolution is needed — with the pullback of Arakelov divisors pinned by `M`'s fields) and
  every compatible archimedean datum (`ActualRRArchBaseChange`);
* `haarChi` = `ActualRRHaarChiBaseChange` for every such model, every compatible archimedean datum
  and every pair `ν0, ν0'` compatible in the sense of `ActualRRLambdaBaseChange`;
* `semistableSections` (the RESOLVED model, exactly in the form p. 410 uses): for a semi-stable
  minimal `X` of genus `g` and a horizontal prime `p` there are a finite extension `K'/K` (an
  `Algebra K K'`), a semi-stable regular minimal `X'/O_{K'}` of genus `g` (the minimal desingularization of
  `X ×_{O_K} O_{K'}`), a morphism `π : X' → X` over `Spec O_{K'} → Spec O_K`, and `deg p` sections
  `S_i` of `X'` lying over `p` with `(ω̂', Σ S_i) = [K' : K]·(ω̂, p)` and `(ω̂', ω̂') = [K' : K]·(ω̂, ω̂)`.

## Classical sources and why each field is true
* Flat base change of cohomology (Hartshorne III.9.3): `H^i(X', π^*F) = H^i(X, F) ⊗_{O_K} O_{K'}`
  for `O_K → O_{K'}` flat; lengths under the finite flat `O_K → O_{K'}` (`O_{K'}` locally free of
  rank `[K' : K]`): `Σ_{x' ↦ x} length O_{X',x'}/(f, g) · log #κ(x') = [K' : K]·length O_{X,x}/(f, g)·log #κ(x)`;
  at infinity `Σ_{w' | w} ε_{w'} = [K' : K] ε_w` and the Green functions of `X'_{w'}(ℂ) ≅ X_w(ℂ)`
  correspond (`ActualRRArchBaseChange.potential_eq`, `areaMeasure_map`). These give `intersection`;
  with `H⁰`, `H¹` and the Haar measures extended (Faltings' "obvious notation") and the
  `ν0'`/`χ(O)` normalisation of `ActualRRLambdaBaseChange`, they give `haarChi`.
* Resolution of singularities for arithmetic surfaces (Lipman, *Desingularization of
  two-dimensional schemes*, Ann. Math. 107 (1978)); for semi-stable `X` the base change has only
  `A_n` singularities and their minimal resolution is crepant, so `ω_{X'} = π^*ω_X`, `X'` is
  semi-stable and minimal (Deligne–Mumford 1969; Liu, *Algebraic Geometry and Arithmetic Curves*,
  10.3.34–36); after `K'` contains a Galois closure of `κ(p)/K`, the strict transform of `p` is
  `deg p` sections (valuative criterion), the exceptional `(−2)`-curves meet `π^*ω` trivially, and the
  projection formula gives the two pairing identities. These give `semistableSections`.

## Free data, checked
* `intersection`, `haarChi`: no pairing and no `χ` is a parameter (the earlier free versions are
  FALSE: `ActualRRIntersectionBaseChange_free_FALSE`); the divisor pullback `M.pb` is pinned by
  `pb_finite`/`pb_finite_off`/`pb_infinite`; `P'`, `A'` are pinned only through the area measure and
  the normalized Green potential (`areaMeasure_map`, `potential_eq`); `ν0'` through
  `ActualRRLambdaBaseChange` (scale fixed by `χ'(O) = [K' : K] χ(O)`). Caveat (reported, not proved):
  that `actualRRIntersection` reads `P, A` only through these two (the diagonal
  `actualRRHorizontalSelfRestrictionDegree` evaluates a Green "pole coefficient" in a chart of `P`)
  is not checked in Lean. The square in `M` is the PLAIN fibre product, so these fields say nothing
  when `X ×_{O_K} O_{K'}` is singular (no `M` exists then).
* `semistableSections`: `ω̂ = N.omegaHat` is the normalization SLOT of `N`, so this field is true at
  the canonical `N` (`omegaHat` = ω with the Arakelov metric, `P, A` the Arakelov data), the only `N`
  at which it is asserted; for an arbitrary `N` it can fail. This is exactly the status of the
  former hypothesis `FaltingsTheorem5BaseChange g N` it replaces (which is implied:
  `faltingsTheorem5BaseChange_of_arithmeticBaseChange`, with `e = [K' : K]` pinned instead of free).

## Consumers, restated with the one citation (new names)
* `actualRRIntersectionBaseChange_of_citation`, `actualRRHaarChiBaseChange_of_citation` (A05, X03).
* `faltingsTheorem5_C05_horizontal_of_arithmeticBaseChange`, `faltingsTheorem5b_of_arithmeticBaseChange`
  (Theorem 5(b)), `faltingsTheorem5a_of_conclusion_arithmeticBaseChange`,
  `faltingsTheorem5a_of_R08_reduced_arithmeticBaseChange` (Theorem 5(a)): the hypothesis
  `hBC : FaltingsTheorem5BaseChange g N` is replaced by `hBC : FaltingsArithmeticBaseChange g N`.
No other theorem of §2–§7 in the tree consumes A05/X03 (grep: `ActualRRIntersectionBaseChange`,
`ActualRRHaarChiBaseChange` occur only in rr/FaltingsRRBaseChange*.lean; `FaltingsTheorem5BaseChange`
only in rr/FaltingsTheorem5*.lean).
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Faltings ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open ArithCoh.Faltings.R08 ArithCoh.Faltings.RR
open scoped Classical BigOperators

namespace ArithCoh.Faltings.HodgeIndex

local instance faltingsArithBCPointTopology {L : Type} [Field L] [NumberField L]
    (X : ProjectiveFlatRelativeCurve L) (σ : L →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint X σ) :=
  complexRationalPointTopology X σ

local instance faltingsArithBCPointMeasurable {L : Type} [Field L] [NumberField L]
    (X : ProjectiveFlatRelativeCurve L) (σ : L →+* ℂ) :
    MeasurableSpace (ComplexRationalPoint X σ) :=
  borel (ComplexRationalPoint X σ)

/-- A05 for every plain base-change model (all data quantified). -/
def FaltingsBaseChangeIntersectionAll : Prop :=
  ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (C' : ProjectiveFlatRelativeCurve K') [IsIntegral C'.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hregular' : ∀ y : C'.X,
      ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C'.X.presheaf.stalk y))
    (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hSmooth' : SmoothOfRelativeDimension 1 (genericFibreMap C'))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (P' : ∀ w' : InfinitePlace K', ComplexFibreFiniteFramePartition C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf))
    (A' : ∀ w' : InfinitePlace K', ComplexFibreSmoothAreaDensity C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf))
    (hConnected' : ∀ w' : InfinitePlace K',
      PreconnectedSpace (ComplexRationalPoint C' w'.embedding))
    (M : ActualRRBaseChangeModel C C'),
    ActualRRIntersectionBaseChange C C' hregular hdim hregular' hdim' hSmooth hSmooth' P A
      hConnected P' A' hConnected' M

/-- X03 for every plain base-change model (all data quantified). -/
def FaltingsBaseChangeHaarChiAll : Prop :=
  ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (C' : ProjectiveFlatRelativeCurve K') [IsIntegral C'.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hregular' : ∀ y : C'.X,
      ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C'.X.presheaf.stalk y))
    (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hSmooth' : SmoothOfRelativeDimension 1 (genericFibreMap C'))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (P' : ∀ w' : InfinitePlace K', ComplexFibreFiniteFramePartition C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf))
    (A' : ∀ w' : InfinitePlace K', ComplexFibreSmoothAreaDensity C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf))
    (hConnected' : ∀ w' : InfinitePlace K',
      PreconnectedSpace (ComplexRationalPoint C' w'.embedding))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (ν0' : ∀ w' : InfinitePlace K',
      pointLambda C' w'.embedding (complexLine C' w'.embedding
        (SheafOfModules.unit C'.X.ringCatSheaf)) → ℝ)
    (hν0Hom' : ∀ w' (c : ℂ) x, ν0' w' (c • x) = ‖c‖ * ν0' w' x)
    (hν0Pos' : ∀ w' x, x ≠ 0 → 0 < ν0' w' x)
    (M : ActualRRBaseChangeModel C C'),
    ActualRRHaarChiBaseChange C C' hregular hdim hregular' hdim' hSmooth hSmooth' P A hConnected
      P' A' hConnected' ν0 hν0Hom hν0Pos ν0' hν0Hom' hν0Pos' M

variable (g : ℕ) (N : FaltingsModuliNormalization g)

/-- Base change to sections on the resolved semi-stable model, as used on p. 410 (with
`e = [K' : K]` pinned, a morphism `π : X' → X` over `Spec O_{K'} → Spec O_K`, and the sections lying
over `p`). -/
def FaltingsSemistableBaseChangeSections : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K),
    FaltingsModuliHasGenus N X g → FaltingsModuliMinimal N X →
    ∀ p : RR.Prime X.C₀, (X.C₀.f p.1).asIdeal = ⊥ →
    ∃ (K' : Type) (_ : Field K') (_ : NumberField K') (_ : Algebra K K')
      (X' : FaltingsModuliSurface K') (π : X'.C.X ⟶ X.C.X) (S : Finset (RR.Prime X'.C₀)),
      π ≫ X.C₀.f = X'.C₀.f ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 K'))) ∧
      FaltingsModuliHasGenus N X' g ∧ FaltingsModuliMinimal N X' ∧
      (∀ s ∈ S, FaltingsTheorem5IsSection X' s ∧ π s.1 = p.1) ∧
      (S.card : ℝ) = RR.primeGenericDegree X.C₀ X.regular X.dim p ∧
      ∑ s ∈ S, (faltingsModuliPairing N X').pair (N.omegaHat K' X')
          (finitePrime (RR.Prime X'.C₀) (InfinitePlace K') s) =
        (Module.finrank K K' : ℝ) * (faltingsModuliPairing N X).pair (N.omegaHat K X)
          (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) ∧
      (faltingsModuliPairing N X').pair (N.omegaHat K' X') (N.omegaHat K' X') =
        (Module.finrank K K' : ℝ) *
          (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X)

/-- **`FaltingsArithmeticBaseChange g N`: the ONE classical citation for base change `O_K → O_{K'}`**
(Faltings pp. 391, 405, 410; see the module docstring for the sources — flat base change of
cohomology, Hartshorne III.9.3; lengths under the finite flat `O_K → O_{K'}`; resolution of
singularities of arithmetic surfaces, Lipman 1978, crepant for the `A_n` singularities of a
semi-stable base change). Fields: A05 and X03 on every regular plain fibre product, and the
resolved semi-stable reduction to sections of p. 410 at the normalization `N` (true at the canonical
`N`). -/
structure FaltingsArithmeticBaseChange : Prop where
  intersection : FaltingsBaseChangeIntersectionAll
  haarChi : FaltingsBaseChangeHaarChiAll
  semistableSections : FaltingsSemistableBaseChangeSections g N

variable {g N}

/-! ### A05 and X03 from the citation -/

/-- **A05 from the citation.** -/
theorem actualRRIntersectionBaseChange_of_citation (hBC : FaltingsArithmeticBaseChange g N)
    {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (C' : ProjectiveFlatRelativeCurve K') [IsIntegral C'.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hregular' : ∀ y : C'.X,
      ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C'.X.presheaf.stalk y))
    (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hSmooth' : SmoothOfRelativeDimension 1 (genericFibreMap C'))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (P' : ∀ w' : InfinitePlace K', ComplexFibreFiniteFramePartition C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf))
    (A' : ∀ w' : InfinitePlace K', ComplexFibreSmoothAreaDensity C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf))
    (hConnected' : ∀ w' : InfinitePlace K',
      PreconnectedSpace (ComplexRationalPoint C' w'.embedding))
    (M : ActualRRBaseChangeModel C C') :
    ActualRRIntersectionBaseChange C C' hregular hdim hregular' hdim' hSmooth hSmooth' P A
      hConnected P' A' hConnected' M :=
  hBC.intersection K K' C C' hregular hdim hregular' hdim' hSmooth hSmooth' P A hConnected
    P' A' hConnected' M

set_option maxHeartbeats 2000000 in
/-- **X03 from the citation.** -/
theorem actualRRHaarChiBaseChange_of_citation (hBC : FaltingsArithmeticBaseChange g N)
    {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (C' : ProjectiveFlatRelativeCurve K') [IsIntegral C'.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hregular' : ∀ y : C'.X,
      ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C'.X.presheaf.stalk y))
    (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hSmooth' : SmoothOfRelativeDimension 1 (genericFibreMap C'))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (P' : ∀ w' : InfinitePlace K', ComplexFibreFiniteFramePartition C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf))
    (A' : ∀ w' : InfinitePlace K', ComplexFibreSmoothAreaDensity C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf))
    (hConnected' : ∀ w' : InfinitePlace K',
      PreconnectedSpace (ComplexRationalPoint C' w'.embedding))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (ν0' : ∀ w' : InfinitePlace K',
      pointLambda C' w'.embedding (complexLine C' w'.embedding
        (SheafOfModules.unit C'.X.ringCatSheaf)) → ℝ)
    (hν0Hom' : ∀ w' (c : ℂ) x, ν0' w' (c • x) = ‖c‖ * ν0' w' x)
    (hν0Pos' : ∀ w' x, x ≠ 0 → 0 < ν0' w' x)
    (M : ActualRRBaseChangeModel C C') :
    ActualRRHaarChiBaseChange C C' hregular hdim hregular' hdim' hSmooth hSmooth' P A hConnected
      P' A' hConnected' ν0 hν0Hom hν0Pos ν0' hν0Hom' hν0Pos' M :=
  hBC.haarChi K K' C C' hregular hdim hregular' hdim' hSmooth hSmooth' P A hConnected
    P' A' hConnected' ν0 hν0Hom hν0Pos ν0' hν0Hom' hν0Pos' M

/-! ### Theorem 5 from the citation -/

/-- `[K' : K] > 0` for an extension of number fields. -/
theorem faltingsArithBC_finrank_pos (K K' : Type) [Field K] [NumberField K] [Field K']
    [NumberField K'] [Algebra K K'] : (0 : ℝ) < (Module.finrank K K' : ℝ) := by
  haveI : Module.Finite K K' := Module.Finite.of_restrictScalars_finite ℚ K K'
  exact_mod_cast Module.finrank_pos

/-- The citation implies the former Theorem-5 hypothesis (with `e = [K' : K]`). -/
theorem faltingsTheorem5BaseChange_of_arithmeticBaseChange (hBC : FaltingsArithmeticBaseChange g N) :
    FaltingsTheorem5BaseChange g N := by
  intro K _ _ X hgen hmin p hp
  obtain ⟨K', _, _, _, X', π, S, -, hgen', hmin', hsec, hcard, hsum, hsq⟩ :=
    hBC.semistableSections K X hgen hmin p hp
  exact ⟨K', inferInstance, inferInstance, X', (Module.finrank K K' : ℝ), S,
    faltingsArithBC_finrank_pos K K', hgen', hmin', fun s hs => (hsec s hs).1, hcard, hsum, hsq⟩

variable (N) {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- **C05, horizontal primes**, from the one base-change citation. -/
theorem faltingsTheorem5_C05_horizontal_of_arithmeticBaseChange (hg : 2 ≤ g)
    (hmin : FaltingsModuliMinimal N X) (hgen : FaltingsModuliHasGenus N X g)
    (hBC : FaltingsArithmeticBaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal = ⊥) :
    (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) /
        (4 * (g : ℝ) * ((g : ℝ) - 1)) * RR.primeGenericDegree X.C₀ X.regular X.dim p ≤
      (faltingsModuliPairing N X).pair (N.omegaHat K X)
        (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p) :=
  faltingsTheorem5_C05_horizontal N X hg hmin hgen
    (faltingsTheorem5BaseChange_of_arithmeticBaseChange hBC) hX' p hp

/-- **Theorem 5(b)** (p. 410) with the one base-change citation. -/
theorem faltingsTheorem5b_of_arithmeticBaseChange (hg : 2 ≤ g) (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsArithmeticBaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (D : RR.Divisor X.C₀) (hD : FaltingsArakelovPositive D) :
    (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) /
        (4 * (g : ℝ) * ((g : ℝ) - 1)) * faltingsHodgeDeg X D ≤
      (faltingsModuliPairing N X).pair (N.omegaHat K X) D :=
  faltingsTheorem5b N X hg hmin hgen slot (faltingsTheorem5BaseChange_of_arithmeticBaseChange hBC)
    hX' D hD

local instance faltingsArithBCTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

/-- **Theorem 5(a)** (p. 410) from the Corollary's conclusion, with the one base-change citation. -/
theorem faltingsTheorem5a_of_conclusion_arithmeticBaseChange (hg : 2 ≤ g)
    (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsArithmeticBaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim
      X.smooth (N.P K X) (N.A K X) X.connected f)
    (w₀ : InfinitePlace K)
    (hCorr : ∀ r : ℝ, 0 < (faltingsModuliPairing N X).pair
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r) →
      FaltingsRRCorollaryConclusion X.C X.regular X.smooth (N.P K X) (N.A K X)
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)) :
    0 ≤ (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) :=
  faltingsTheorem5a_of_conclusion N X hg hmin hgen slot
    (faltingsTheorem5BaseChange_of_arithmeticBaseChange hBC) hX' hM5b w₀ hCorr

/-- **Theorem 5(a)** (p. 410) through the corrected Corollary chain, with the one base-change
citation. -/
theorem faltingsTheorem5a_of_R08_reduced_arithmeticBaseChange (hg : 2 ≤ g)
    (hmin : FaltingsModuliMinimal N X)
    (hgen : FaltingsModuliHasGenus N X g) (slot : FaltingsTheorem5CanonicalSlot N X)
    (hBC : FaltingsArithmeticBaseChange g N) (hX' : FaltingsTheorem5SectionInputs g N)
    (hM5b : ∀ f : X.C₀.X.functionFieldˣ, RR.ArakelovPrincipalHorizontalBalance X.C₀ X.regular X.dim
      X.smooth (N.P K X) (N.A K X) X.connected f)
    (hμ1 : ∀ w, faltingsRRCorMeasure X.C X.smooth (N.P K X) (N.A K X) w Set.univ = 1)
    (w₀ : InfinitePlace K)
    (hR : ∀ r : ℝ, 0 < (faltingsModuliPairing N X).pair
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r)
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r) →
      Nonempty (FaltingsR08ReducedInput X.C X.regular X.dim X.smooth (N.P K X) (N.A K X)
        (N.ν0 K X) (N.ν0_hom K X) (N.ν0_pos K X) X.geomIrred
        (N.omegaHat K X + infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w₀ r))) :
    0 ≤ (faltingsModuliPairing N X).pair (N.omegaHat K X) (N.omegaHat K X) :=
  faltingsTheorem5a_of_R08_reduced N X hg hmin hgen slot
    (faltingsTheorem5BaseChange_of_arithmeticBaseChange hBC) hX' hM5b hμ1 w₀ hR

end ArithCoh.Faltings.HodgeIndex

#print axioms ArithCoh.Faltings.HodgeIndex.FaltingsArithmeticBaseChange
#print axioms ArithCoh.Faltings.HodgeIndex.actualRRIntersectionBaseChange_of_citation
#print axioms ArithCoh.Faltings.HodgeIndex.actualRRHaarChiBaseChange_of_citation
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsArithBC_finrank_pos
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5BaseChange_of_arithmeticBaseChange
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5_C05_horizontal_of_arithmeticBaseChange
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5b_of_arithmeticBaseChange
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5a_of_conclusion_arithmeticBaseChange
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5a_of_R08_reduced_arithmeticBaseChange
