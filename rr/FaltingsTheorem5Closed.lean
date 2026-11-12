import FaltingsHodgeTheorem4Closed
import FaltingsTheorem4Families
import FaltingsNoetherTheorem6Serre
import FaltingsRRCorollaries
import FaltingsRRHorizontalUnitPointReadback
import FaltingsArakelovPrincipalArch


/-! # Faltings 1984, Theorem 5(a), (b) (p. 410), closed up to named classical citations

## What the two open inputs of the previous Theorem-5 theorems assert, and their status
* `FaltingsTheorem5CanonicalSlot N X` (rr/FaltingsHodgeIndexInput.lean) has five fields about the
  slot `ω̂ = N.omegaHat K X`: `vertical` (`(V, ω̂) = (V, ω_rel)` for vertical primes `V`), `degree`
  (`deg ω̂_K = deg ω_rel,K`), `unitFrame` (A07 `FrrCanonicalUnitFrameDiscriminant` at every
  horizontal prime: `Q_B(w)² = ‖σ_w(disc r)‖`; it does not mention `N`), `a3` (the A3 identity
  `ActualRRTraceAdjunctionIdentity` for `(ω̂, eOmegaHat)`) and `defect_zero` (δ(S) = 0 for `ω̂` at
  sections). No field is free: each is a statement about the actual `P, A, ω̂` of `N`. For an
  arbitrary `N` it can fail (e.g. `ω̂ = 0`); at the canonical normalization it is TRUE and PROVED
  here (`faltingsTheorem5CanonicalSlot_serre`), from genus `> 0` and GAGA in degree one
  (`ArakelovGagaH1Unit`, the Theorem-3 citation) only:
  - `vertical`, `degree`: `ω̂ = ω_rel + Σ_w c_w F_w` and `(V, F_w) = 0` for vertical `V`;
  - `unitFrame` (all horizontal primes, unconditionally): `frrCanonicalUnitFrameDiscriminant_holds`
    (`Q_B = ‖det τ_j(r_k)‖`, the components of `ℂ ⊗ L` are the `K`-embeddings of `L`, and
    `σ(disc r) = det(τ_j(r_k))²`);
  - `a3` (unconditionally, any `ω`): `actualRRTraceFrameCartierFactor_holds`;
  - `defect_zero` (all horizontal primes): the log ratio of `(ω_rel, eOmega)` is the constant
    `c_w` (M5ce at `μ_Ar`, GAGA), and that of `(K̂, eOmegaHat)` is `c_w − c_w = 0`
    (`t5c_logRatio_shift`).
* `FaltingsTheorem5SectionInputs g N` = for every minimal `X'` of genus `g`: the last assertion
  of Theorem 4 and the slot. At the canonical normalization it is PROVED here
  (`faltingsTheorem5SectionInputs_serre`) from `FaltingsGagaH1UnitAll` (GAGA on every surface) and
  `FaltingsTheorem5ThetaInputsAll` (Theorem 4's citations `T`, H05, `FaltingsThetaFamilyWeilHeight`,
  H07 on every surface), via `faltingsHodge_index_nonpos_families`. Both are quantified over all
  surfaces only because the base change of 5(b) produces a new surface `X'`; the existence of the
  sections after base change is the field `semistableSections` of the accepted citation
  `FaltingsArithmeticBaseChange` (already there, nothing new is cited for it).
* `hlowSys` of `faltingsTheorem5a_closed_balance` is DERIVED in `faltingsTheorem5a_final` from the
  three Theorem-2 citations by `xSigma_nu_lower_all`, at `A = N.A K X = faltingsCanonicalA X`,
  which is `μ_Ar` (`dif_pos`, genus `> 0`).

## Final theorems (canonical normalization `faltingsCanonicalNormalizationSerre`, Rev 8.0)
* **`faltingsTheorem5b_final`**: `(ω̂, D) ≥ (ω̂, ω̂)/(4g(g−1)) · deg D` for positive `D`.
* **`faltingsTheorem5a_final`**: `(ω̂, ω̂) ≥ 0`.
Conclusions are stated with the canonical objects `faltingsCanonicalP X`, `faltingsCanonicalA X`
(= `μ_Ar`), `faltingsCanonicalOmegaHat X` (= `K̂`); no free variable occurs in them. Hypotheses:
paper (`2 ≤ g`, genus, minimality, `D` positive) and the named citations `FaltingsGagaH1UnitAll`,
`FaltingsArithmeticBaseChange`, `FaltingsTheorem5ThetaInputsAll` (H05, `FaltingsThetaFamilyWeilHeight`,
H07), and for 5(a) at `X`: Γb, `FaltingsGagaSectionDictionary`, `FaltingsGagaRealGram`,
`XSigmaJacobiRepresentationDiv`, `XSigmaAbelPrincipal`, `XSigmaPrincipalPairGenerated` (with base
points `p₀`), plus the standing instance `ConnectedSpace X_w(ℂ)` (derivable from `p₀`:
`faltingsTheorem5_connectedSpace`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Faltings.Calculus
open scoped Classical BigOperators TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction

section A07
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)

attribute [local instance] coordinateAlgebra

/-- **A07 holds** (`FrrCanonicalUnitFrameDiscriminant`, every horizontal prime, every place):
`Q_B(w)² = ‖σ_w(disc r)‖`. `Q_B(w) = ‖det(τ_{e a}(r_k))‖` (`actualRRRestrictionUnitFrameNorm_eq_embedding_det`),
the components of `ℂ ⊗_{K,σ_w} L` are exactly the `K`-embeddings `L → ℂ`
(`primeHorizontalEmbedding_bijective`), and `σ(disc r) = det(τ_j(r_k))²`
(`Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two`). -/
theorem frrCanonicalUnitFrameDiscriminant_holds (p : RR.Prime C.toProjectiveFlatRelativeCurve)
    (hp : (C.f p.1).asIdeal = ⊥) :
    FrrCanonicalUnitFrameDiscriminant C hregular hdim p hp := by
  intro w
  haveI : IsIntegral (RR.horizontalCartier C.toProjectiveFlatRelativeCurve hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C.toProjectiveFlatRelativeCurve hregular hdim p hp
  set E := RR.horizontalCartier C.toProjectiveFlatRelativeCurve hregular hdim p hp with hE
  letI : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E
  letI : FiniteDimensional K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    primeHorizontalGenericField_finite C.toProjectiveFlatRelativeCurve E
  letI : Algebra.IsSeparable K (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
    primeHorizontalGenericField_separable C.toProjectiveFlatRelativeCurve E
  letI : Algebra K ℂ := w.embedding.toAlgebra
  let e := actualRRRestrictionUnitPointIndexEquiv C.toProjectiveFlatRelativeCurve E w.embedding
  have hQ := actualRRRestrictionUnitFrameNorm_eq_embedding_det C E w.embedding e
  let e' : Fin (originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).rank ≃
      (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E →ₐ[K] ℂ) :=
    e.trans (Equiv.ofBijective _ (primeHorizontalEmbedding_bijective K
      (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) w.embedding))
  have hd := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two K ℂ (frrCanonicalUnitBasis C E) e'
  have hM : (fun a k => actualHorizontalResidueSupportEmbedding C E w.embedding (e a)
      (actualHorizontalUnitH0GenericEquiv C E
        ((originalSupportedUnitDetData C.toProjectiveFlatRelativeCurve E).basis k))) =
      (Algebra.embeddingsMatrixReindex K ℂ (frrCanonicalUnitBasis C E) e').transpose := by
    funext a k
    simp only [Matrix.transpose_apply, Algebra.embeddingsMatrixReindex, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply, Equiv.symm_symm,
      Algebra.embeddingsMatrix_apply, frrCanonicalUnitBasis, Basis.map_apply]
    rfl
  rw [hQ, hM, Matrix.det_transpose, ← norm_pow, ← hd]
  rfl

end A07


section LogRatioShift
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance t5cTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K,
    PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding))

/-- The Green-vs-residue log ratio of `(a, r)` and of `(a, r')` (same finite part, same `eOmega`)
differ by `r' w − r w`: the infinite part only rescales the Green metric by `exp(−r_w)`. -/
theorem t5c_logRatio_pair_shift (a : RR.Prime C.toProjectiveFlatRelativeCurve →₀ ℤ)
    (r r' : InfinitePlace K → ℝ)
    (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim (a, r) ≅ omegaAdj C)
    (p : RR.Prime C.toProjectiveFlatRelativeCurve) (hp : (C.f p.1).asIdeal = ⊥)
    (w : InfinitePlace K) (j) :
    actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected (a, r') eOmega p hp w j =
      actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected (a, r) eOmega p hp w j -
        (r' w - r w) := by
  unfold actualRROmegaGreenResidueLogRatio
  refine Eq.trans (m5ce_body_eq C hregular hdim hSmooth P A hConnected (a, r') eOmega w _
    (mul_pos (Real.exp_pos _) (m5ce_greenCoefficient_pos C hregular hdim hSmooth P A hConnected
      (a, r') w _))) ?_
  refine Eq.trans ?_ (congrArg (· - (r' w - r w)) (m5ce_body_eq C hregular hdim hSmooth P A
    hConnected (a, r) eOmega w _ (mul_pos (Real.exp_pos _) (m5ce_greenCoefficient_pos C hregular
      hdim hSmooth P A hConnected (a, r) w _)))).symm
  unfold m5ceLogRatio m5ceGreenNorm
  haveI : IsIntegral (RR.horizontalCartier C.toProjectiveFlatRelativeCurve hregular hdim p hp).D :=
    RR.horizontalCartier_isIntegral C.toProjectiveFlatRelativeCurve hregular hdim p hp
  have hpos := actualRRFiniteSheafListPointNorm_pos C.toProjectiveFlatRelativeCurve hregular hdim
    w.embedding hSmooth (P w) (A w) (hConnected w) a a.support.toList
    (actualHorizontalResidueSupportPoint C
      (RR.horizontalCartier C.toProjectiveFlatRelativeCurve hregular hdim p hp) w.embedding j)
    ((m5ceGreenCoordinate C hregular hdim hSmooth P A hConnected (a, r) w
      (actualHorizontalResidueSupportPoint C
        (RR.horizontalCartier C.toProjectiveFlatRelativeCurve hregular hdim p hp) w.embedding j)).symm 1)
    ((LinearEquiv.map_ne_zero_iff _).mpr one_ne_zero)
  have key : ∀ (x y z z' s t : ℝ), 0 < x → x = y → z = z' →
      Real.log (Real.exp (-s) * x) - z = Real.log (Real.exp (-t) * y) - z' - (s - t) := by
    intro x y z z' s t hx hxy hz
    subst hxy hz
    rw [Real.log_mul (Real.exp_pos _).ne' hx.ne', Real.log_mul (Real.exp_pos _).ne' hx.ne',
      Real.log_exp, Real.log_exp]
    ring
  exact key _ _ _ _ _ _ hpos rfl rfl

/-- The shift for any `omega'` with the finite part of `omega` and `eOmega' = eqToIso ≫ eOmega`. -/
theorem t5c_logRatio_shift (omega omega' : RR.Divisor C.toProjectiveFlatRelativeCurve)
    (eOmega : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega ≅ omegaAdj C)
    (h1 : omega'.1 = omega.1)
    (hS : RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega' =
      RR.divisorSheaf C.toProjectiveFlatRelativeCurve hregular hdim omega)
    (p : RR.Prime C.toProjectiveFlatRelativeCurve) (hp : (C.f p.1).asIdeal = ⊥)
    (w : InfinitePlace K) (j) :
    actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected omega'
        (eqToIso hS ≪≫ eOmega) p hp w j =
      actualRROmegaGreenResidueLogRatio C hregular hdim hSmooth P A hConnected omega eOmega p hp w j -
        (omega'.2 w - omega.2 w) := by
  obtain ⟨a', r'⟩ := omega'
  obtain ⟨a, r⟩ := omega
  dsimp only at h1
  subst h1
  have hI : eqToIso hS ≪≫ eOmega = eOmega := Iso.ext (Category.id_comp eOmega.hom)
  rw [hI]
  exact t5c_logRatio_pair_shift C hregular hdim hSmooth P A hConnected a' r r' eOmega p hp w j

end LogRatioShift

end ArithCoh.Faltings.RiemannRochConstruction

/-! ## The canonical slot `FaltingsTheorem5CanonicalSlot` at the canonical normalization -/

namespace ArithCoh.Faltings.HodgeIndex

open ArithCoh.Faltings ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge

section CanonicalSlot

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance t5cSlotTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding

/-- The infinite part of `ω̂ = K̂` at `w` is the M5ce constant `c_w`. -/
theorem faltingsCanonicalOmegaHat_snd (w : InfinitePlace K) :
    (faltingsCanonicalOmegaHat X).2 w = faltingsCanonicalOmegaConst X w := by
  unfold faltingsCanonicalOmegaHat arakelovCanonicalDivisor
  simp [Prod.snd_sum, Finset.sum_apply, infiniteFibre, includeInfinite,
    frrCanonicalOmegaRel_infinite]

/-- **M5ce (a) at the canonical choices** (`A = μ_Ar`): the Green-vs-residue log ratio of
`(ω_rel, eOmega)` is the constant `c_w = faltingsCanonicalOmegaConst X w` at every point of every
horizontal prime. Inputs: genus `> 0` at every place and GAGA in degree one (`ArakelovGagaH1Unit`). -/
theorem faltingsCanonical_logRatioConstant
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) :
    ArakelovOmegaLogRatioConstant X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
      (frrCanonicalEOmega X.C X.regular X.dim) (faltingsCanonicalOmegaConst X) := by
  have hGc := arakelovOmegaRelGreenContinuous_holds X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
    (frrCanonicalEOmega X.C X.regular X.dim)
  have hG : ArakelovOmegaRelGreenAdmissible X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X)
      (frrCanonicalEOmega X.C X.regular X.dim) := by
    apply arakelovOmegaRelGreenAdmissible_holds
    intro w _
    rw [faltingsCanonicalA_eq X hg]
    exact arakelovArakelovArea_real_univ X.C w.embedding X.smooth (faltingsCanonicalP X w)
      (complexFibreHolomorphicOneFormsBasePointFree_of_geomIrred X.C₀ w.embedding X.smooth
        X.geomIrred (hg w))
  have hA := faltingsCanonicalA_eq X hg
  rw [hA] at hG hGc
  have h := arakelovOmegaLogRatioConstant_muAr X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalOmegaRel X) (frrCanonicalEOmega X.C X.regular X.dim)
    X.geomIrred hg (fun w => arakelovGreenBergmanIdentity_holds X.C w.embedding X.smooth _ _ _)
    (fun w => arakelovGagaH1UnitFinrank_of_bijective X.C w.embedding X.smooth (hGaga w)) hG hGc
  unfold faltingsCanonicalOmegaConst
  rw [hA]
  exact h

/-- **δ(E) = 0 for `ω̂ = K̂`** at every horizontal prime (the R00 part of C02): the log ratio of
`(K̂, eOmegaHat)` is `c_w − c_w = 0` (`t5c_logRatio_shift`, `faltingsCanonical_logRatioConstant`). -/
theorem faltingsCanonical_traceAdjunctionDefect_eq_zero
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth)
    (p : RR.Prime X.C₀) (hp : (X.C₀.f p.1).asIdeal = ⊥) :
    actualRRTraceAdjunctionDefect X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaHat X)
      (faltingsCanonicalEOmegaHat X) p hp = 0 := by
  have hc := faltingsCanonical_logRatioConstant X hg hGaga
  have hj : ∀ (w : InfinitePlace K) (j),
      actualRROmegaGreenResidueLogRatio X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaHat X)
        (faltingsCanonicalEOmegaHat X) p hp w j = 0 := by
    intro w j
    have h := t5c_logRatio_shift X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaRel X) (faltingsCanonicalOmegaHat X)
      (frrCanonicalEOmega X.C X.regular X.dim) (faltingsCanonicalOmegaHat_fst X)
      (faltingsCanonicalOmegaHat_sheaf X) p hp w j
    rw [hc p hp w j, faltingsCanonicalOmegaHat_snd] at h
    simp only [faltingsCanonicalOmegaRel, frrCanonicalOmegaRel_infinite, Pi.zero_apply, sub_zero,
      sub_self] at h
    exact h
  unfold actualRRTraceAdjunctionDefect
  simp only [hj, Finset.sum_const_zero, mul_zero]

/-- **`FaltingsTheorem5CanonicalSlot` holds at the canonical normalization** (`P`, `A = μ_Ar`,
`ω̂ = K̂`; `faltingsCanonicalNormalizationSerre`, Rev 8.0). Inputs: genus `> 0` at every place and
GAGA in degree one at every place (the Theorem-3 citation `ArakelovGagaH1Unit`). Fields:
`vertical`, `degree` (ω̂ − ω_rel = Σ_w c_w F_w is numerically trivial on vertical primes and has no
finite part), `unitFrame` (A07, `frrCanonicalUnitFrameDiscriminant_holds`), `a3` (the A3 identity,
unconditional: `actualRRTraceFrameCartierFactor_holds`), `defect_zero`
(`faltingsCanonical_traceAdjunctionDefect_eq_zero`). -/
theorem faltingsTheorem5CanonicalSlot_serre {g : ℕ}
    (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
      (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
    (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
      ArithCoh.Parshin.MetrizedFractionalLine K)
    (hg : ∀ w : InfinitePlace K, 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth)
    (hGaga : ∀ w : InfinitePlace K, ArakelovGagaH1Unit X.C w.embedding X.smooth) :
    FaltingsTheorem5CanonicalSlot (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X where
  vertical p hp := by
    have h0 : (actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (∑ w : InfinitePlace K, infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w
          (faltingsCanonicalOmegaConst X w)) = 0 := by
      rw [m5ce_pair_fibres]
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [finitePrime, includeFinite, RR.primeGenericDegree_vertical X.C₀ X.regular X.dim p hp]
    change (actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected).pair (finitePrime (RR.Prime X.C₀) (InfinitePlace K) p)
        (faltingsCanonicalOmegaRel X + ∑ w : InfinitePlace K,
          infiniteFibre (RR.Prime X.C₀) (InfinitePlace K) w (faltingsCanonicalOmegaConst X w)) = _
    rw [AdditiveIntersection.add_right, h0, add_zero]
    rfl
  degree := by
    change finiteGenericDegree (RR.primeGenericDegree X.C₀ X.regular X.dim)
        (faltingsCanonicalOmegaHat X).1 = _
    rw [faltingsCanonicalOmegaHat_fst]
    rfl
  unitFrame p hp := frrCanonicalUnitFrameDiscriminant_holds X.C X.regular X.dim p hp
  a3 p hp := actualRRTraceAdjunction_of_pointNorms X.C X.regular X.dim X.smooth
    (faltingsCanonicalP X) (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaHat X)
    (faltingsCanonicalEOmegaHat X)
    (actualRRTraceFramePointNorms_of_cartierFactors X.C X.regular X.dim X.smooth
      (faltingsCanonicalP X) (faltingsCanonicalA X) X.connected (faltingsCanonicalOmegaHat X)
      (faltingsCanonicalEOmegaHat X)
      (fun p hp w j => actualRRTraceFrameCartierFactor_holds X.C X.regular X.dim p hp X.smooth
        (faltingsCanonicalP X) (faltingsCanonicalA X) X.connected w j)) p hp
  defect_zero p hp _ := faltingsCanonical_traceAdjunctionDefect_eq_zero X hg hGaga p hp

end CanonicalSlot

end ArithCoh.Faltings.HodgeIndex

/-! ## `FaltingsTheorem5SectionInputs` and Theorem 5(a), (b) at the canonical normalization -/

namespace ArithCoh.Faltings.HodgeIndex

open ArithCoh.Faltings ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether
open ArithCoh.Faltings.CanonicalCartier ArithCoh.Faltings.Hodge ArithCoh.Faltings.RRCorollary
open ArithCoh.Faltings.R08

/-- **Citation: GAGA in degree one for `O`, on every moduli surface and at every infinite place**
(Serre, GAGA). This is the Theorem-3 citation `ArakelovGagaH1Unit` (rr/FaltingsArakelovAdmissibleOmegaGaga.lean),
quantified over all surfaces because the proof of 5(b) applies it to the base-changed surfaces `X'`
produced by `FaltingsArithmeticBaseChange.semistableSections`. -/
def FaltingsGagaH1UnitAll : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K) (w : InfinitePlace K),
    ArakelovGagaH1Unit X.C w.embedding X.smooth

/-- **Theorem 4's citations on every minimal surface of genus `g`** (the inputs of the last
assertion of Theorem 4 in its Rev 8.3 form `faltingsHodge_index_nonpos_families`): a theta datum
`T` (the Picard variety `P` of degree `g − 1`) with H05 (`FaltingsHodgeH05`), the bounded
Theorem-1-in-families citation `FaltingsThetaFamilyWeilHeight` and H07 (`FaltingsHodgeNeronTate`).
Quantified over all surfaces because the proof of 5(b) uses the last assertion of Theorem 4 on the
base-changed surfaces `X'` of `FaltingsArithmeticBaseChange.semistableSections`. -/
def FaltingsTheorem5ThetaInputsAll (g : ℕ) (N : FaltingsModuliNormalization g) : Prop :=
  ∀ (K' : Type) [Field K'] [NumberField K'] (X' : FaltingsModuliSurface K'),
    FaltingsModuliHasGenus N X' g → FaltingsModuliMinimal N X' →
      ∃ T : FaltingsHodgeThetaData N X',
        FaltingsHodgeH05 T ∧ FaltingsThetaFamilyWeilHeight T ∧ FaltingsHodgeNeronTate T

section Genus

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

/-- The pairing form of the genus gives the genus: `FaltingsModuliHasGenus N X g ⇒ g(X_K) = g`
(converse of `faltingsModuliHasGenus_of_genus`). -/
theorem faltingsModuli_genus_of_hasGenus {g : ℕ} (N : FaltingsModuliNormalization g)
    (hgen : FaltingsModuliHasGenus N X g) : ArakelovOmegaMetric.genus X.C = g := by
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  have h := hgen w
  unfold faltingsModuliPairing at h
  rw [ArakelovPairingSpec.actual_fibre_right, one_mul] at h
  have hdeg := actualRRCanonicalDegree_from_existingS3B X.C X.regular X.dim w.embedding X.smooth
    X.geomIrred (frrCanonicalOmegaRel X.C X.regular X.dim) (frrCanonicalEOmega X.C X.regular X.dim)
  have key : (w.mult : ℝ) * (2 * (ArakelovOmegaMetric.genus X.C : ℝ) - 2) =
      (w.mult : ℝ) * (2 * (g : ℝ) - 2) := by
    rw [← h]
    unfold ArakelovOmegaMetric.genus
    congr 1
    exact hdeg.symm
  have hm : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
  have : (ArakelovOmegaMetric.genus X.C : ℝ) = g := by
    have := mul_left_cancel₀ hm.ne' key
    linarith
  exact_mod_cast this

/-- Genus `g ≥ 1` and GAGA give `g(X_w) > 0` at every place. -/
theorem faltingsTheorem5_analyticGenus_pos {g : ℕ} (hg : 2 ≤ g)
    (hgen : ArakelovOmegaMetric.genus X.C = g) (hGaga : FaltingsGagaH1UnitAll)
    (w : InfinitePlace K) : 0 < complexFibreAnalyticGenus X.C₀ w.embedding X.smooth :=
  faltingsCanonical_analyticGenus_pos X (le_trans (by norm_num) hg) hgen (hGaga K X) w

end Genus

variable {g : ℕ}
  (detNorm : ∀ (K : Type) [Field K] [NumberField K] (X : FaltingsModuliSurface K)
    (w : InfinitePlace K), (Fin g → ComplexRationalPoint X.C₀ w.embedding) → ℝ)
  (lamΩ lamΩ2 : ∀ (K : Type) [Field K] [NumberField K] (_X : FaltingsModuliSurface K),
    ArithCoh.Parshin.MetrizedFractionalLine K)

/-- **`FaltingsTheorem5SectionInputs` at the canonical normalization**, from GAGA (all surfaces)
and Theorem 4's inputs (all surfaces): the last assertion of Theorem 4 by
`faltingsHodge_index_nonpos_families`, the slot by `faltingsTheorem5CanonicalSlot_serre` (genus of
`X'` from `FaltingsModuliHasGenus`). -/
theorem faltingsTheorem5SectionInputs_serre (hg : 2 ≤ g) (hGaga : FaltingsGagaH1UnitAll)
    (hT4 : FaltingsTheorem5ThetaInputsAll g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2)) :
    FaltingsTheorem5SectionInputs g (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) := by
  intro K' _ _ X' hgen' hmin'
  obtain ⟨T, h05, hW, h07⟩ := hT4 K' X' hgen' hmin'
  exact ⟨faltingsHodge_index_nonpos_families _ X' T h05 hW h07,
    faltingsTheorem5CanonicalSlot_serre X' detNorm lamΩ lamΩ2
      (faltingsTheorem5_analyticGenus_pos X' hg (faltingsModuli_genus_of_hasGenus X' _ hgen') hGaga)
      (hGaga K' X')⟩

variable {K : Type} [Field K] [NumberField K] (X : FaltingsModuliSurface K)

local instance t5cFinalTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  complexRationalPointTopology X.C₀ w.embedding
local instance t5cFinalMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  borel (ComplexRationalPoint X.C₀ w.embedding)

/-- **Faltings 1984, Theorem 5(b)** (p. 410), at the canonical choices (`P`, `A = μ_Ar`,
`ω̂ = K̂` = ω_X with the Arakelov metric). For `g ≥ 2`, `X` minimal of genus `g` and every positive
Arakelov divisor `D`: `(ω̂, D) ≥ (ω̂, ω̂)/(4g(g − 1)) · deg D_K`.

Hypotheses: the paper's (`hg`, `hgen`, `hmin`, `hD`) and the named citations
* `hGaga : FaltingsGagaH1UnitAll` (GAGA in degree one, the Theorem-3 citation, on all surfaces);
* `hBC : FaltingsArithmeticBaseChange g N` (base change incl. semi-stable reduction to sections);
* `hT4 : FaltingsTheorem5ThetaInputsAll g N` (Theorem 4's citations `T`, H05,
  `FaltingsThetaFamilyWeilHeight`, H07 on all surfaces).
`detNorm`, `lamΩ`, `lamΩ2` only complete the normalization record; the conclusion does not
mention them. -/
theorem faltingsTheorem5b_final (hg : 2 ≤ g) (hGaga : FaltingsGagaH1UnitAll)
    (hBC : FaltingsArithmeticBaseChange g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hT4 : FaltingsTheorem5ThetaInputsAll g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hmin : FaltingsModuliMinimal (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X)
    (D : RR.Divisor X.C₀) (hD : FaltingsArakelovPositive D) :
    (actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected).pair (faltingsCanonicalOmegaHat X)
        (faltingsCanonicalOmegaHat X) / (4 * (g : ℝ) * ((g : ℝ) - 1)) * faltingsHodgeDeg X D ≤
      (actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected).pair (faltingsCanonicalOmegaHat X) D :=
  faltingsTheorem5b_of_arithmeticBaseChange _ X hg hmin
    (faltingsModuliHasGenus_of_genus X _ hgen)
    (faltingsTheorem5CanonicalSlot_serre X detNorm lamΩ lamΩ2
      (faltingsTheorem5_analyticGenus_pos X hg hgen hGaga) (hGaga K X))
    hBC (faltingsTheorem5SectionInputs_serre detNorm lamΩ lamΩ2 hg hGaga hT4) D hD

set_option maxHeartbeats 4000000 in
/-- **Faltings 1984, Theorem 5(a)** (p. 410), at the canonical choices: `(ω̂, ω̂) ≥ 0` for
`g ≥ 2`, `X` minimal of genus `g`.

Hypotheses: the paper's (`hg`, `hgen`, `hmin`), the standing instance `ConnectedSpace X_w(ℂ)`
(derivable from `p₀`: `faltingsTheorem5_connectedSpace`), and the named citations
* those of 5(b): `hGaga`, `hBC`, `hT4`;
* the Corollary to Theorem 3 at `X`: `Γb` (`FaltingsGagaCanonicalBase` at every place), `hdict`
  (`FaltingsGagaSectionDictionary`), `hreal` (`FaltingsGagaRealGram`, vacuous for totally complex `K`);
* Theorem 2's three citations at `X` with base points `p₀`: `hrep`
  (`XSigmaJacobiRepresentationDiv`), `hAbel` (`XSigmaAbelPrincipal`), `hpair`
  (`XSigmaPrincipalPairGenerated`). From these the lower bound `hlowSys` of
  `faltingsTheorem5a_closed_balance` is DERIVED here (`xSigma_nu_lower_all` at `A = N.A K X = μ_Ar`). -/
theorem faltingsTheorem5a_final (hg : 2 ≤ g) (hGaga : FaltingsGagaH1UnitAll)
    (hBC : FaltingsArithmeticBaseChange g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hT4 : FaltingsTheorem5ThetaInputsAll g
      (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2))
    (hgen : ArakelovOmegaMetric.genus X.C = g)
    (hmin : FaltingsModuliMinimal (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2) X)
    [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding)]
    (Γb : FrcGagaCitation X.C X.regular X.dim X.smooth (faltingsCanonicalP X)
      (faltingsCanonicalA X) X.geomIrred)
    (hdict : FaltingsGagaSectionDictionary Γb) (hreal : FaltingsGagaRealGram Γb)
    (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (hrep : ∀ w : InfinitePlace K, haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨p₀ w⟩
      XSigmaJacobiRepresentationDiv X.C w.embedding X.smooth (faltingsCanonicalP X w) X.geomIrred
        (faltingsTheorem5_analyticGenus_pos X hg hgen hGaga w) (X.connected w) (p₀ w))
    (hAbel : ∀ w : InfinitePlace K,
      XSigmaAbelPrincipal X.C w.embedding X.smooth (faltingsCanonicalP X w)
        (faltingsTheorem5_analyticGenus_pos X hg hgen hGaga w) (X.connected w) (p₀ w))
    (hpair : ∀ w : InfinitePlace K, haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨p₀ w⟩
      XSigmaPrincipalPairGenerated X.C w.embedding X.smooth (faltingsCanonicalP X w) X.geomIrred
        (faltingsTheorem5_analyticGenus_pos X hg hgen hGaga w) (X.connected w) (p₀ w)) :
    0 ≤ (actualRRIntersection X.C₀ X.regular X.dim X.smooth (faltingsCanonicalP X)
        (faltingsCanonicalA X) X.connected).pair (faltingsCanonicalOmegaHat X)
        (faltingsCanonicalOmegaHat X) := by
  have hgw := faltingsTheorem5_analyticGenus_pos X hg hgen hGaga
  have hμ1 : ∀ w, faltingsRRCorMeasure X.C X.smooth (faltingsCanonicalP X) (faltingsCanonicalA X)
      w Set.univ = 1 := by
    intro w
    rw [faltingsCanonicalA_eq X hgw]
    exact frc_muAr_univ X.C X.smooth (faltingsCanonicalP X) X.geomIrred hgw w
  have hlow : ∀ (w : InfinitePlace K) (ν : ComplexFibreAnalyticDivisor X.C₀ w.embedding → ℝ),
      (xSigmaGreenInsertionData X.C₀ w.embedding X.smooth (faltingsCanonicalP X w)
        (faltingsCanonicalA X w)
        (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred)).IsSystem ν →
      ∃ c : ℝ, 0 < c ∧ ∀ E : ComplexFibreAnalyticDivisor X.C₀ w.embedding,
        Module.finrank ℂ ((xSigmaGreenInsertionData X.C₀ w.embedding X.smooth
          (faltingsCanonicalP X w) (faltingsCanonicalA X w)
          (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred)).L E) = 0 →
        Module.finrank ℂ ((xSigmaGreenInsertionData X.C₀ w.embedding X.smooth
          (faltingsCanonicalP X w) (faltingsCanonicalA X w)
          (complexRationalPoint_preconnected X.C₀ w.embedding X.smooth X.geomIrred)).Ω E) = 0 →
        c ≤ ν E := by
    intro w ν hν
    haveI : Nonempty (ComplexRationalPoint X.C₀ w.embedding) := ⟨p₀ w⟩
    have hAw : faltingsCanonicalA X w =
        arakelovMuAr X.C w.embedding X.smooth X.geomIrred (hgw w) := dif_pos (hgw w)
    rw [hAw] at hν ⊢
    exact xSigma_nu_lower_all X.C w.embedding X.smooth (faltingsCanonicalP X w) X.geomIrred (hgw w)
      (X.connected w) (p₀ w)
      (xSigmaJacobiRepresentation_of_div X.C w.embedding X.smooth (faltingsCanonicalP X w)
        X.geomIrred (hgw w) (X.connected w) (p₀ w) (hrep w))
      (xSigmaT1iiGeneral_of_pairGenerated X.C w.embedding X.smooth (faltingsCanonicalP X w)
        X.geomIrred (hgw w) (X.connected w) (p₀ w) (hAbel w) (hpair w)) hν
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  exact faltingsTheorem5a_closed_balance (faltingsCanonicalNormalizationSerre g detNorm lamΩ lamΩ2)
    X hg hmin (faltingsModuliHasGenus_of_genus X _ hgen)
    (faltingsTheorem5CanonicalSlot_serre X detNorm lamΩ lamΩ2 hgw (hGaga K X)) hBC
    (faltingsTheorem5SectionInputs_serre detNorm lamΩ lamΩ2 hg hGaga hT4) hμ1 hgw Γb hdict hreal
    hlow w₀

/-- The standing instance of 5(a) is derivable: `X_w(ℂ)` is connected (preconnected by `hGI`,
nonempty by a base point). -/
theorem faltingsTheorem5_connectedSpace (p₀ : ∀ w : InfinitePlace K, ComplexRationalPoint X.C₀ w.embedding)
    (w : InfinitePlace K) : ConnectedSpace (ComplexRationalPoint X.C₀ w.embedding) :=
  { toPreconnectedSpace := X.connected w, toNonempty := ⟨p₀ w⟩ }

end ArithCoh.Faltings.HodgeIndex

#print axioms ArithCoh.Faltings.RiemannRochConstruction.frrCanonicalUnitFrameDiscriminant_holds
#print axioms ArithCoh.Faltings.RiemannRochConstruction.t5c_logRatio_pair_shift
#print axioms ArithCoh.Faltings.RiemannRochConstruction.t5c_logRatio_shift
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsCanonicalOmegaHat_snd
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsCanonical_logRatioConstant
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsCanonical_traceAdjunctionDefect_eq_zero
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5CanonicalSlot_serre
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsModuli_genus_of_hasGenus
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5_analyticGenus_pos
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5SectionInputs_serre
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5b_final
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5a_final
#print axioms ArithCoh.Faltings.HodgeIndex.faltingsTheorem5_connectedSpace
