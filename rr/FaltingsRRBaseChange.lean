import FaltingsRRHaarChi
import FaltingsIfacePairing
import FaltingsRRPublicNames
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Mathlib.RingTheory.FractionalIdeal.Norm

/-! # A05 / X03: base change `O_K → O_K'` (lane F, M12)

Faltings p. 391 and p. 405: under a finite extension `K'/K` the intersection numbers and the
Euler characteristics are multiplied by `[K' : K]`; for modules,
`χ(M ⊗_R R') = [K' : K] · χ(M)` with "the obvious notation for extending Haar measures".

Proved here (module level, rank one):
* `actualRRHaarChi_fractionalIdeal_scale`: `χ(I, c·μ_K) = −log c − log N(I)`.
* `actualRRHaarChi_baseChange_rankOne` (**X03, rank one**): for a nonzero integral ideal `J` of
  `O_K` and the extended Haar measure (scale `c ↦ c^n`),
  `χ_{K'}(J·O_{K'}, c^n·μ_{K'}) = n · χ_K(J, c·μ_K)`, with `n = actualRRBaseChangeDegree K K'`,
  the degree of the fraction-field extension `Frac(O_{K'}) / Frac(O_K)` (that is, `[K' : K]`; the
  identification of this `finrank` with `Module.finrank K K'` is not proved here; it is
  `actualRRBaseChangeDegree_eq_finrank` in rr/FaltingsRRBaseChangeFinrank.lean).

Isolated as named Props at the ACTUAL objects (blocked; see the docstrings for what each needs).
Both take a base-change model `M : ActualRRBaseChangeModel C C'` (`X' = X ×_{O_K} O_{K'}` as a
pullback square, with the divisor pullback `pb` pinned down by its fields) and an archimedean
compatibility `ActualRRArchBaseChange` (identification `X'_{w'}(ℂ) ≃ₜ X_w(ℂ)` over `π`, up to
complex conjugation, carrying the area measures and Green potentials of `P', A'` to those of
`P, A`). No pairing or χ is a parameter.
* `ActualRRIntersectionBaseChange` (A05):
  `(actualRRIntersection C' …).pair (pb D) (pb E) = [K' : K] · (actualRRIntersection C …).pair D E`.
* `ActualRRHaarChiBaseChange` (X03): `actualRRGreenHaarChi C' … (pb D) = [K' : K] ·
  actualRRGreenHaarChi C … D`, given also `ActualRRLambdaBaseChange` (`ν0' = ν0 ∘ λ`-identification
  and the `χ(O)` normalization).
Sanity case `K' = K` with identity data: the hypotheses are inhabited
(`actualRRBaseChangeModelSelf`, `actualRRArchBaseChangeSelf`, `actualRRLambdaBaseChangeSelf`) and
both Props hold (`actualRRIntersectionBaseChange_self`, `actualRRHaarChiBaseChange_self`).

The earlier versions, which quantified over a FREE `pair`/`pair'` (resp. `chi`/`chi'`) occurring
only in the conclusion, are FALSE; they are kept as `ActualRRIntersectionBaseChange_free_FALSE`,
`ActualRRHaarChiBaseChange_free_FALSE` with the counterexamples
`actualRRIntersectionBaseChange_free_FALSE_counterexample`,
`actualRRHaarChiBaseChange_free_FALSE_counterexample` (`K' = K`, `π = 𝟙`, `pb = id`, `1` vs `0`).

The pullback-to-a-prime part of A05 is already built:
`actualRRFiniteWordRestrictionDegree_eq_intersection`
(rr/FaltingsRRHorizontalFixedWordRestrictionDegree.lean), and the projection-formula rows
`(D, F_w) = ε_w deg D_K`, `(F_v, F_w) = 0` are the d1 fields `fibre_right`, `fibre_fibre`.
-/
noncomputable section
set_option autoImplicit false
open MeasureTheory Module NumberField AlgebraicGeometry CategoryTheory
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.RiemannRochConstruction
open scoped Classical nonZeroDivisors

namespace ArithCoh.Faltings.RR

/-! ### Rank one, any scale -/

section Scale
variable {K : Type*} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)

/-- `χ(I, c·μ_K) = −log c − log N(I)`. -/
theorem actualRRHaarChi_fractionalIdeal_scale (c : ℝ) (hc : 0 < c) :
    actualRRHaarChi K (actualRRIdealRealization I) (ENNReal.ofReal c • actualRRMixedHaar K) =
      -Real.log c - Real.log (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K)) := by
  have hN : (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) ≠ 0 := by
    rw [Rat.cast_ne_zero, Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact I.ne_zero
  have hd : √|(discr K : ℝ)| ≠ 0 := by
    rw [Real.sqrt_ne_zero', abs_pos]; exact_mod_cast discr_ne_zero K
  rw [actualRRHaarChi, actualRRCovolume_mixedHaar_smul _ _ _ hc, actualRRIdealRealization_range,
    actualRRIdealCovolume, actualRRIdeal_torsion_eq_bot, actualRRIdeal_finrank,
    actualRRBaseCovolume_eq]
  simp only [Nat.card_unique, Nat.cast_one, div_one]
  rw [Real.log_mul hc.ne' (mul_ne_zero hN hd), Real.log_mul hN hd]
  ring

end Scale

/-! ### X03 in rank one -/

section RankOneBaseChange
variable (K K' : Type*) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

attribute [local instance] FractionRing.liftAlgebra

/-- The degree `[K' : K]`, as the degree of `Frac(O_{K'}) / Frac(O_K)`. -/
def actualRRBaseChangeDegree : ℕ :=
  Module.finrank (FractionRing (𝓞 K)) (FractionRing (𝓞 K'))

variable {K K'}

/-- A nonzero integral ideal as a unit fractional ideal. -/
def actualRRIdealUnit {L : Type*} [Field L] [NumberField L] (J : Ideal (𝓞 L)) (hJ : J ≠ ⊥) :
    (FractionalIdeal (𝓞 L)⁰ L)ˣ :=
  Units.mk0 (J : FractionalIdeal (𝓞 L)⁰ L)
    (by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hJ)

theorem actualRRIdealUnit_absNorm {L : Type*} [Field L] [NumberField L] (J : Ideal (𝓞 L))
    (hJ : J ≠ ⊥) :
    (FractionalIdeal.absNorm ((actualRRIdealUnit J hJ : (FractionalIdeal (𝓞 L)⁰ L)ˣ) :
      FractionalIdeal (𝓞 L)⁰ L) : ℝ) = (Ideal.absNorm J : ℝ) := by
  rw [actualRRIdealUnit, Units.val_mk0, FractionalIdeal.coeIdeal_absNorm]
  simp

omit [NumberField K] [NumberField K'] in
theorem actualRRIdeal_map_ne_bot (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) :
    J.map (algebraMap (𝓞 K) (𝓞 K')) ≠ ⊥ := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 K')) := by
    intro x y hxy
    have h := congrArg (fun z : 𝓞 K' => (z : K')) hxy
    have h2 : algebraMap K K' (x : K) = algebraMap K K' (y : K) := h
    exact RingOfIntegers.ext ((algebraMap K K').injective h2)
  rw [Ne, Ideal.map_eq_bot_iff_le_ker, (RingHom.injective_iff_ker_eq_bot _).mp hinj, le_bot_iff]
  exact hJ

/-- **X03 in rank one.** For a nonzero ideal `J ⊂ O_K` and a Haar measure of scale `c` on `K ⊗ ℝ`,
extended to scale `c^n` on `K' ⊗ ℝ`: `χ_{K'}(J·O_{K'}) = n · χ_K(J)`, `n = [K' : K]`. -/
theorem actualRRHaarChi_baseChange_rankOne (J : Ideal (𝓞 K)) (hJ : J ≠ ⊥) (c : ℝ) (hc : 0 < c) :
    actualRRHaarChi K'
        (actualRRIdealRealization (actualRRIdealUnit (J.map (algebraMap (𝓞 K) (𝓞 K')))
          (actualRRIdeal_map_ne_bot J hJ)))
        (ENNReal.ofReal (c ^ actualRRBaseChangeDegree K K') • actualRRMixedHaar K') =
      (actualRRBaseChangeDegree K K' : ℝ) *
        actualRRHaarChi K (actualRRIdealRealization (actualRRIdealUnit J hJ))
          (ENNReal.ofReal c • actualRRMixedHaar K) := by
  rw [actualRRHaarChi_fractionalIdeal_scale _ _ (pow_pos hc _),
    actualRRHaarChi_fractionalIdeal_scale _ _ hc, actualRRIdealUnit_absNorm,
    actualRRIdealUnit_absNorm, Ideal.absNorm_algebraMap, Nat.cast_pow, Real.log_pow,
    Real.log_pow]
  rw [actualRRBaseChangeDegree]
  ring

end RankOneBaseChange

/-! ### The original free-pairing statements: FALSE, kept as `…_free_FALSE` -/

section FreeFalse
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

/-- **FALSE as stated; do not use or prove.** The original A05 interface (formerly named
`ActualRRIntersectionBaseChange`). It quantifies over ARBITRARY pairings `pair`, `pair'`, which
appear only in the conclusion, so the premises cannot constrain them: with `K' = K`, `C' = C`,
`π = 𝟙`, `pb = id`, `pair = 1`, `pair' = 0` both premises hold and the conclusion reads `0 = 1`
(`actualRRIntersectionBaseChange_free_FALSE_counterexample`). Superseded by
`ActualRRIntersectionBaseChange`, which is stated at `actualRRIntersection`. -/
def ActualRRIntersectionBaseChange_free_FALSE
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
    (π : C'.X ⟶ C.X) (pb : ArithCoh.Faltings.RR.Divisor C →+ ArithCoh.Faltings.RR.Divisor C')
    (pair : ArithCoh.Faltings.RR.Divisor C → ArithCoh.Faltings.RR.Divisor C → ℝ)
    (pair' : ArithCoh.Faltings.RR.Divisor C' → ArithCoh.Faltings.RR.Divisor C' → ℝ) : Prop :=
  (∀ D, Nonempty (ArithCoh.Faltings.RR.divisorSheaf C' hregular' hdim' (pb D) ≅
      (Scheme.Modules.pullback π).obj (ArithCoh.Faltings.RR.divisorSheaf C hregular hdim D))) →
  (∀ D (w' : InfinitePlace K'), (pb D).2 w' = D.2 (w'.comap (algebraMap K K'))) →
  ∀ D E, pair' (pb D) (pb E) = (Module.finrank K K' : ℝ) * pair D E

/-- **FALSE as stated; do not use or prove.** The original X03 interface (formerly named
`ActualRRHaarChiBaseChange`). It quantifies over ARBITRARY `chi`, `chi'`, which appear only in
the conclusion: with `K' = K`, `C' = C`, `π = 𝟙`, `pb = id`, `chi = 1`, `chi' = 0` the premises
hold and the conclusion reads `0 = 1` (`actualRRHaarChiBaseChange_free_FALSE_counterexample`).
Superseded by `ActualRRHaarChiBaseChange`, which is stated at `actualRRGreenHaarChi`. -/
def ActualRRHaarChiBaseChange_free_FALSE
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
    (π : C'.X ⟶ C.X) (pb : ArithCoh.Faltings.RR.Divisor C →+ ArithCoh.Faltings.RR.Divisor C')
    (chi : ArithCoh.Faltings.RR.Divisor C → ℝ) (chi' : ArithCoh.Faltings.RR.Divisor C' → ℝ) :
    Prop :=
  (∀ D, Nonempty (ArithCoh.Faltings.RR.divisorSheaf C' hregular' hdim' (pb D) ≅
      (Scheme.Modules.pullback π).obj (ArithCoh.Faltings.RR.divisorSheaf C hregular hdim D))) →
  (∀ D (w' : InfinitePlace K'), (pb D).2 w' = D.2 (w'.comap (algebraMap K K'))) →
  ∀ D, chi' (pb D) = (Module.finrank K K' : ℝ) * chi D

/-- **The counterexample to the free A05 statement**: `K' = K`, `C' = C`, `π = 𝟙`, `pb = id`,
`pair = 1`, `pair' = 0`. -/
theorem actualRRIntersectionBaseChange_free_FALSE_counterexample
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) :
    ¬ ActualRRIntersectionBaseChange_free_FALSE (K' := K) C C hregular hdim hregular hdim
      (𝟙 C.X) (AddMonoidHom.id _) (fun _ _ => 1) (fun _ _ => 0) := by
  intro h
  have h0 := h (fun D => ⟨((Scheme.Modules.pullbackId C.X).app _).symm⟩) (fun _ _ => rfl) 0 0
  rw [Module.finrank_self] at h0
  norm_num at h0

/-- **The counterexample to the free X03 statement**: `K' = K`, `C' = C`, `π = 𝟙`, `pb = id`,
`chi = 1`, `chi' = 0`. -/
theorem actualRRHaarChiBaseChange_free_FALSE_counterexample
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2) :
    ¬ ActualRRHaarChiBaseChange_free_FALSE (K' := K) C C hregular hdim hregular hdim
      (𝟙 C.X) (AddMonoidHom.id _) (fun _ => 1) (fun _ => 0) := by
  intro h
  have h0 := h (fun D => ⟨((Scheme.Modules.pullbackId C.X).app _).symm⟩) (fun _ _ => rfl) 0
  rw [Module.finrank_self] at h0
  norm_num at h0

end FreeFalse

/-! ### A05 and X03 restated at the actual objects -/

section Restated
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']

local instance actualRRBaseChangePointTopology {L : Type} [Field L] [NumberField L]
    (X : ProjectiveFlatRelativeCurve L) (σ : L →+* ℂ) :
    TopologicalSpace (ComplexRationalPoint X σ) :=
  complexRationalPointTopology X σ

local instance actualRRBaseChangePointMeasurable {L : Type} [Field L] [NumberField L]
    (X : ProjectiveFlatRelativeCurve L) (σ : L →+* ℂ) :
    MeasurableSpace (ComplexRationalPoint X σ) :=
  borel (ComplexRationalPoint X σ)

/-- The multiplicity of a prime `q` of `C'` in the pullback of the prime `π(q)` of `C`:
`length O_{X',q} / m_{π q} O_{X',q}` (the ramification index of `q` over `π q` for flat `π`).
It is computed from `π`; it is not a parameter. -/
def actualRRPullbackMultiplicity {C : ProjectiveFlatRelativeCurve K}
    {C' : ProjectiveFlatRelativeCurve K'} (π : C'.X ⟶ C.X)
    (q : ArithCoh.Faltings.RR.Prime C') : ℤ :=
  ((Module.length (C'.X.presheaf.stalk q.1)
    (C'.X.presheaf.stalk q.1 ⧸
      (IsLocalRing.maximalIdeal (C.X.presheaf.stalk (π q.1))).map
        (π.stalkMap q.1).hom)).toNat : ℤ)

/-- **Base-change model** `X' = X ×_{O_K} O_{K'}`: the square `π, C'.f, C.f, Spec(O_K → O_{K'})`
is a pullback square (so this is the case where the base change is itself regular; the
resolution case is not covered), with the pullback `pb` of Arakelov divisors. `pb` is a data
field but it is determined completely by `pb_finite`, `pb_finite_off` (the finite part is the
Weil pullback, with the multiplicity `actualRRPullbackMultiplicity` computed from `π`) and
`pb_infinite` (`F_w` pulls back to `∑_{w' | w} F_{w'}`). -/
structure ActualRRBaseChangeModel (C : ProjectiveFlatRelativeCurve K)
    (C' : ProjectiveFlatRelativeCurve K') where
  π : C'.X ⟶ C.X
  isPullback : IsPullback π C'.f C.f
    (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 K'))))
  pb : ArithCoh.Faltings.RR.Divisor C →+ ArithCoh.Faltings.RR.Divisor C'
  pb_finite : ∀ (D : ArithCoh.Faltings.RR.Divisor C) (q : ArithCoh.Faltings.RR.Prime C')
    (p : ArithCoh.Faltings.RR.Prime C), π q.1 = p.1 →
      (pb D).1 q = D.1 p * actualRRPullbackMultiplicity π q
  pb_finite_off : ∀ (D : ArithCoh.Faltings.RR.Divisor C) (q : ArithCoh.Faltings.RR.Prime C'),
    (∀ p : ArithCoh.Faltings.RR.Prime C, π q.1 ≠ p.1) → (pb D).1 q = 0
  pb_infinite : ∀ (D : ArithCoh.Faltings.RR.Divisor C) (w' : InfinitePlace K'),
    (pb D).2 w' = D.2 (w'.comap (algebraMap K K'))

/-- **Compatibility of the archimedean data under base change.** For each `w'` over
`w = w'.comap`: the complex fibres `X'_{w'}(ℂ)` and `X_w(ℂ)` are not identified anywhere in the
tree, so the identification is a field `pointEquiv w'`, pinned down by `pointEquiv_over`: it is
`x' ↦ π ∘ x'`, up to the twist `τ_{w'} ∈ {id, conj}` (`conj` when `w.embedding` is the conjugate
of `w'.embedding|_K`). Along it the frame partition / area density data `P', A'` at `w'` are
those of `P, A` at `w`: the area measures correspond (`areaMeasure_map`) and so do the normalized
Green log-potentials (`potential_eq`). All fields hold for the genuine base change with
transported `P, A`, and for `K' = K` with identity data (`actualRRArchBaseChangeSelf`). -/
structure ActualRRArchBaseChange {C : ProjectiveFlatRelativeCurve K}
    {C' : ProjectiveFlatRelativeCurve K'} (M : ActualRRBaseChangeModel C C')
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
      PreconnectedSpace (ComplexRationalPoint C' w'.embedding)) where
  twist : InfinitePlace K' → (ℂ →+* ℂ)
  twist_cases : ∀ w', twist w' = RingHom.id ℂ ∨ twist w' = starRingEnd ℂ
  pointEquiv : ∀ w' : InfinitePlace K', ComplexRationalPoint C' w'.embedding ≃ₜ
    ComplexRationalPoint C (w'.comap (algebraMap K K')).embedding
  pointEquiv_over : ∀ (w' : InfinitePlace K') (x' : ComplexRationalPoint C' w'.embedding),
    ComplexRationalPoint.toArithmetic C' w'.embedding x' ≫ M.π =
      Spec.map (CommRingCat.ofHom (twist w')) ≫
        ComplexRationalPoint.toArithmetic C (w'.comap (algebraMap K K')).embedding
          (pointEquiv w' x')
  areaMeasure_map : ∀ w' : InfinitePlace K',
    Measure.map (pointEquiv w')
        (complexFibreGlobalAreaMeasure C' w'.embedding hSmooth'
          (SheafOfModules.unit C'.X.ringCatSheaf) (P' w') (A' w')) =
      complexFibreGlobalAreaMeasure C (w'.comap (algebraMap K K')).embedding hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) (P (w'.comap (algebraMap K K')))
        (A (w'.comap (algebraMap K K')))
  potential_eq : ∀ (w' : InfinitePlace K') (x' y' : ComplexRationalPoint C' w'.embedding),
    complexFibreNormalizedLogPotential C' w'.embedding hSmooth' (P' w') (A' w')
        (hConnected' w') x' y' =
      complexFibreNormalizedLogPotential C (w'.comap (algebraMap K K')).embedding hSmooth
        (P (w'.comap (algebraMap K K'))) (A (w'.comap (algebraMap K K')))
        (hConnected (w'.comap (algebraMap K K'))) (pointEquiv w' x') (pointEquiv w' y')

/-- **A05 (base change of the pairing), at the actual pairing.** For a base-change model `M`
(`X' = X ×_{O_K} O_{K'}`, `pb` the actual divisor pullback) and archimedean data `P', A'` on `C'`
compatible with `P, A` (`ActualRRArchBaseChange`):
`(pb D, pb E)_{X'} = [K' : K] · (D, E)_X` for the actual Arakelov pairings `actualRRIntersection`.
No pairing is a parameter. Blocked on: the finite projection formula for the flat `π`
(local lengths, using `FiniteModuleBaseChange`-type counting) and the archimedean comparison of
the horizontal self-restriction degrees along `pointEquiv`. For `K' = K` with identity data it
holds (`actualRRIntersectionBaseChange_self`). -/
def ActualRRIntersectionBaseChange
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
    (M : ActualRRBaseChangeModel C C') : Prop :=
  ActualRRArchBaseChange M hSmooth hSmooth' P A hConnected P' A' hConnected' →
  ∀ D E : ArithCoh.Faltings.RR.Divisor C,
    (actualRRIntersection C' hregular' hdim' hSmooth' P' A' hConnected').pair (M.pb D) (M.pb E) =
      (Module.finrank K K' : ℝ) *
        (actualRRIntersection C hregular hdim hSmooth P A hConnected).pair D E

/-- **Compatibility of `ν0'` with `ν0` under base change.** The canonical identification
`λ(O_{X'_{w'}}) ≅ λ(O_{X_w})` (flat base change of `H⁰`, `H¹` of the structure sheaf of the complex
fibres, along `pointEquiv`) is not in the tree; it is the explicit (existentially supplied) datum
`lambdaEquiv w'`, additive and `τ_{w'}`-semilinear, with `ν0' = ν0 ∘ lambdaEquiv`. These properties do not pin the
scale of `lambdaEquiv` (any real multiple satisfies them), and `χ` is sensitive to exactly that
scale, so the remaining normalization is recorded as the second conjunct: `χ'(O) = [K' : K] · χ(O)`
(true for the canonical identification). (A `Prop`, not a structure: a structure with
`pointLambda`-valued fields costs ~20 s to elaborate.) With it, the content of X03 is the statement for `D ≠ 0`. -/
def ActualRRLambdaBaseChange
    {C : ProjectiveFlatRelativeCurve K} [IsIntegral C.X]
    {C' : ProjectiveFlatRelativeCurve K'} [IsIntegral C'.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hregular' : ∀ y : C'.X,
      ((IsLocalRing.maximalIdeal (C'.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C'.X.presheaf.stalk y))
    (hdim' : ∀ y : C'.X, ringKrullDim (C'.X.presheaf.stalk y) ≤ 2)
    {M : ActualRRBaseChangeModel C C'}
    {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}
    {hSmooth' : SmoothOfRelativeDimension 1 (genericFibreMap C')}
    {P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)}
    {A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)}
    {hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding)}
    {P' : ∀ w' : InfinitePlace K', ComplexFibreFiniteFramePartition C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf)}
    {A' : ∀ w' : InfinitePlace K', ComplexFibreSmoothAreaDensity C' w'.embedding hSmooth'
      (SheafOfModules.unit C'.X.ringCatSheaf)}
    {hConnected' : ∀ w' : InfinitePlace K',
      PreconnectedSpace (ComplexRationalPoint C' w'.embedding)}
    (arch : ActualRRArchBaseChange M hSmooth hSmooth' P A hConnected P' A' hConnected')
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
    (ν0' : ∀ w' : InfinitePlace K',
      pointLambda C' w'.embedding (complexLine C' w'.embedding
        (SheafOfModules.unit C'.X.ringCatSheaf)) → ℝ)
    (hν0Hom' : ∀ w' (c : ℂ) x, ν0' w' (c • x) = ‖c‖ * ν0' w' x)
    (hν0Pos' : ∀ w' x, x ≠ 0 → 0 < ν0' w' x) : Prop :=
  (∃ lambdaEquiv : ∀ w' : InfinitePlace K',
      pointLambda C' w'.embedding (complexLine C' w'.embedding
          (SheafOfModules.unit C'.X.ringCatSheaf)) ≃+
        pointLambda C (w'.comap (algebraMap K K')).embedding
          (complexLine C (w'.comap (algebraMap K K')).embedding
            (SheafOfModules.unit C.X.ringCatSheaf)),
    (∀ (w' : InfinitePlace K') (c : ℂ) x,
      lambdaEquiv w' (c • x) = arch.twist w' c • lambdaEquiv w' x) ∧
    ∀ (w' : InfinitePlace K') x,
      ν0' w' x = ν0 (w'.comap (algebraMap K K')) (lambdaEquiv w' x)) ∧
  actualRRGreenHaarChi C' hregular' hdim' hSmooth' P' A' hConnected' ν0' hν0Hom' hν0Pos' 0 =
    (Module.finrank K K' : ℝ) *
      actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos 0

/-- **X03 (surface level), at the actual Green–Haar χ.** For a base-change model `M`, archimedean
data compatible in the sense of `ActualRRArchBaseChange`, and `ν0'` compatible with `ν0`
(`ActualRRLambdaBaseChange`): `χ_{X'}(pb D) = [K' : K] · χ_X(D)` for `actualRRGreenHaarChi`.
No `χ` is a parameter. Blocked on flat base change of `H⁰`, `H¹` and of their Haar volumes for
the model (the finite-module case is `ArithCoh.Deligne.FRR.card_tensor_ringOfIntegers_eq_pow`,
the rank-one module case `actualRRHaarChi_baseChange_rankOne`). For `K' = K` with identity data
it holds (`actualRRHaarChiBaseChange_self`). -/
def ActualRRHaarChiBaseChange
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
    (M : ActualRRBaseChangeModel C C') : Prop :=
  ∀ arch : ActualRRArchBaseChange M hSmooth hSmooth' P A hConnected P' A' hConnected',
  ActualRRLambdaBaseChange hregular hdim hregular' hdim' arch
    ν0 hν0Hom hν0Pos ν0' hν0Hom' hν0Pos' →
  ∀ D : ArithCoh.Faltings.RR.Divisor C,
    actualRRGreenHaarChi C' hregular' hdim' hSmooth' P' A' hConnected' ν0' hν0Hom' hν0Pos'
        (M.pb D) =
      (Module.finrank K K' : ℝ) *
        actualRRGreenHaarChi C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos D

/-! #### Sanity case `K' = K` with identity data: the hypotheses are satisfiable and the
restated Props hold. -/

omit [NumberField K] in
/-- The ring map `O_K → O_K` induced by `Algebra.id K` is the identity. -/
theorem actualRRRingOfIntegers_algebraMap_self :
    algebraMap (𝓞 K) (𝓞 K) = RingHom.id (𝓞 K) :=
  RingHom.ext fun _ => RingOfIntegers.ext rfl

/-- For `π = 𝟙` every multiplicity is `1`. -/
theorem actualRRPullbackMultiplicity_id (C : ProjectiveFlatRelativeCurve K)
    (q : ArithCoh.Faltings.RR.Prime C) :
    actualRRPullbackMultiplicity (K' := K) (𝟙 C.X) q = 1 := by
  have hm : (IsLocalRing.maximalIdeal (C.X.presheaf.stalk ((𝟙 C.X : C.X ⟶ C.X) q.1))).map
      ((𝟙 C.X : C.X ⟶ C.X).stalkMap q.1).hom =
        IsLocalRing.maximalIdeal (C.X.presheaf.stalk q.1) := by
    rw [Scheme.Hom.stalkMap_id]
    exact Ideal.map_id _
  unfold actualRRPullbackMultiplicity
  rw [hm]
  haveI : IsSimpleModule (C.X.presheaf.stalk q.1)
      (C.X.presheaf.stalk q.1 ⧸ IsLocalRing.maximalIdeal (C.X.presheaf.stalk q.1)) :=
    isSimpleModule_iff_isCoatom.mpr
      (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal _))
  rw [Module.length_eq_one]
  rfl

/-- The identity base-change model `K' = K`, `C' = C`, `π = 𝟙`, `pb = id`. -/
def actualRRBaseChangeModelSelf (C : ProjectiveFlatRelativeCurve K) :
    ActualRRBaseChangeModel (K' := K) C C where
  π := 𝟙 C.X
  isPullback := by
    rw [actualRRRingOfIntegers_algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    exact IsPullback.of_id_fst
  pb := AddMonoidHom.id _
  pb_finite := by
    intro D q p hqp
    have hq : q = p := Subtype.ext hqp
    subst hq
    rw [actualRRPullbackMultiplicity_id, mul_one]
    rfl
  pb_finite_off := fun _ q h => absurd rfl (h q)
  pb_infinite := fun _ _ => rfl

/-- The identity archimedean compatibility: `P' = P`, `A' = A`, `pointEquiv = id`. -/
def actualRRArchBaseChangeSelf (C : ProjectiveFlatRelativeCurve K)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding)) :
    ActualRRArchBaseChange (actualRRBaseChangeModelSelf C) hSmooth hSmooth P A hConnected
      P A hConnected where
  twist := fun _ => RingHom.id ℂ
  twist_cases := fun _ => Or.inl rfl
  pointEquiv := fun _ => Homeomorph.refl _
  pointEquiv_over := fun _ _ => by
    rw [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]
    exact Category.comp_id _
  areaMeasure_map := fun _ => Measure.map_id
  potential_eq := fun _ _ _ => rfl

/-- **Sanity: A05 holds for `K' = K` with identity data.** -/
theorem actualRRIntersectionBaseChange_self
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding)) :
    ActualRRIntersectionBaseChange C C hregular hdim hregular hdim hSmooth hSmooth
      P A hConnected P A hConnected (actualRRBaseChangeModelSelf C) := by
  intro _ D E
  rw [Module.finrank_self, Nat.cast_one, one_mul]
  rfl

/-- The identity `λ`-compatibility: `ν0' = ν0`, `lambdaEquiv = id`. -/
theorem actualRRLambdaBaseChangeSelf (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x) :
    ActualRRLambdaBaseChange hregular hdim hregular hdim
      (actualRRArchBaseChangeSelf C hSmooth P A hConnected)
      ν0 hν0Hom hν0Pos ν0 hν0Hom hν0Pos :=
  ⟨⟨fun _ => AddEquiv.refl _, fun _ _ _ => rfl, fun _ _ => rfl⟩,
    by rw [Module.finrank_self, Nat.cast_one, one_mul]⟩

/-- **Sanity: X03 holds for `K' = K` with identity data.** -/
theorem actualRRHaarChiBaseChange_self
    (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
    (hregular : ∀ y : C.X,
      ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
        ringKrullDim (C.X.presheaf.stalk y))
    (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (hConnected : ∀ w : InfinitePlace K,
      PreconnectedSpace (ComplexRationalPoint C w.embedding))
    (ν0 : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding
        (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
    (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
    (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x) :
    ActualRRHaarChiBaseChange C C hregular hdim hregular hdim hSmooth hSmooth
      P A hConnected P A hConnected ν0 hν0Hom hν0Pos ν0 hν0Hom hν0Pos
      (actualRRBaseChangeModelSelf C) := by
  intro _ _ D
  rw [Module.finrank_self, Nat.cast_one, one_mul]
  rfl

end Restated

end ArithCoh.Faltings.RR
