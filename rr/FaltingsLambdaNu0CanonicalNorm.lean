import FaltingsLambdaNu0Canonical
import FaltingsTheorem7bFinal

/-! # Faltings' normalisation (T1-N) of the canonical metric on `λ(O)`, every genus

Faltings 1984, p. 394 and p. 401: on `λ(RΓ(X_σ, O)) = det H⁰(O) ⊗ det H¹(O)^{-1}` the metric is
`‖1‖ = 1` on `H⁰(O) = ℂ`, and on `H¹(O)` the metric dual, through the residue Serre duality
`H¹(O) ≅ H⁰(Ω¹)^∨`, to the L² metric `‖ω‖² = (i/2)∫ ω ∧ ω̄` on `H⁰(Ω¹)`.

**Precise statement** (`faltingsLambdaNu0Canonical_serreDual_sq`). Let `g = h¹(X_σ, O)`, let
`ω_1, …, ω_g ∈ H⁰(X_σ, Ω¹)` and let `α_1, …, α_g` be a basis of `H¹(X_σ, O)` Serre-dual to them,
`e1(α_j)(ω_k) = δ_jk` (`e1` the GAGA/residue-Serre comparison of the citation `FaltingsGagaSerreBase`).
Then for the element `1 ⊗ (α_1 ∧ … ∧ α_g)^∨ = detLineVector (1) α` of `λ(O)`

  `faltingsLambdaNu0Canonical (1 ⊗ (α_1 ∧ … ∧ α_g)^∨)² = det ( ⟨ω_j, ω_k⟩_{L²} )_{j,k}`,

`⟨ω, ψ⟩_{L²} = complexFibreHolomorphicOneFormPairing ω ψ = (i/2)∫ ψ ∧ ω̄` (the Gram determinant is
real and `≥ 0`, so `ν = √det`, `faltingsLambdaNu0Canonical_serreDual_eq_sqrt`). Equivalently the norm
of `α_1 ∧ … ∧ α_g` itself is `det(⟨ω_j, ω_k⟩)^{-1/2}`; the element of `λ(O)` that the tree's
`detLineVector` produces is the *dual* `1 ⊗ (α∧)^∨`, whose norm is `det^{+1/2}`. This is the form of
the genus-one Prop `FaltingsT7bHodgeDz` (rr/FaltingsTheorem7bClosed.lean): the norm of `1 ⊗ dz`
(through GAGA) is `‖dz‖_{L²}`. For an L²-orthonormal `ω` the value is `1`
(`faltingsLambdaNu0Canonical_serreDual_of_orthonormal`), which is Faltings' normalisation; for every
basis `ω` of `H⁰(Ω)` the Serre-dual basis exists (`faltingsLambdaSerreDualBasis`,
`faltingsLambdaNu0Canonical_serreDualBasis_sq`).

**Proof (the `π^g`).** By the `serre` field, `e1(α)(ω) = ε (2πi)⁻¹ ∫ α_Dol ∧ ω = (ε/π)·⟪v_ω, α_Dol⟫`
with `v_ω` the Dolbeault class of the complementary section of `ω`, and `⟪v_ω, v_ψ⟫ = ⟨ψ, ω⟩_{L²}`
(`faltingsLambdaNu0CanonicalNorm_complementary_inner`, the polarised `faltingsT7b_complementary_norm`).
Vector by vector the Serre-dual norm is `1/π` times the Dolbeault-L² norm. If `c` is the
Dolbeault-orthonormal basis of `faltingsLambdaNu0` (an orthonormal basis of the whole Dolbeault `H¹`,
by dimension count from GAGA), the transition matrix is `α.toMatrix c = (ε/π) • (⟪v_{ω_j}, c_i⟫)`,
so `|det| = π^{-g} · |det N|` and `|det N|² = det Gram` (Parseval). Hence
`faltingsLambdaNu0 (1 ⊗ α^∨) = π^{-g} √det` and the factor `π^g = π^{h¹}` of
`faltingsLambdaNu0Canonical` cancels it exactly, at every genus. This proves the `π^{h¹}` claim of the
docstring of rr/FaltingsLambdaNu0Canonical.lean (stated there as prose for `g ≥ 2`):
`faltingsLambdaNu0Canonical` IS Faltings' normalisation, given the citation `FaltingsGagaSerreBase`.

Hypotheses: the citation `Γ : FaltingsGagaSerreBase` only (GAGA + residue Serre duality compatible
with Dolbeault, constant `(2πi)⁻¹` exact; already used at genus one), at the canonical unit metric.
No genus hypothesis.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open AlgebraicGeometry NumberField Module
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.Theta ArithCoh.Theta.LambdaLine
open ArithCoh.Theta.LambdaLine.InsertionData
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Noether ArithCoh.Faltings.Elliptic
open ArithCoh.RelativeCanonical
open scoped Real InnerProductSpace ComplexConjugate

namespace ArithCoh.Faltings.Lambda

/-! ### Generic linear algebra: Parseval for the transition determinant -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- `|det (⟪v_j, u_i⟫)|² = det (⟪v_j, v_k⟫)` for an orthonormal basis `u` (given as an orthonormal
family of length `finrank`). -/
theorem faltingsLambdaNu0CanonicalNorm_det_mul_star {n : ℕ} (u v : Fin n → E)
    (hu : Orthonormal ℂ u) (hn : n = finrank ℂ E) :
    (Matrix.of fun j i => ⟪v j, u i⟫_ℂ).det * star (Matrix.of fun j i => ⟪v j, u i⟫_ℂ).det =
      (Matrix.of fun j k => ⟪v j, v k⟫_ℂ).det := by
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range u) :=
    (hu.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])).ge
  set b := OrthonormalBasis.mk hu hsp
  have hb : ⇑b = u := OrthonormalBasis.coe_mk hu hsp
  rw [← Matrix.det_conjTranspose, ← Matrix.det_mul]
  congr 1
  ext j k
  rw [Matrix.mul_apply, Matrix.of_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [← b.sum_inner_mul_inner (v j) (v k), hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm (u i) (v k)]
  rfl

end Generic

/-! ### The complementary sections: polarised norm identity -/

section Complementary

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local instance faltingsLambdaNu0CanonicalNormTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Hc" => complexFibreCanonicalUnitMetric C σ hSmooth

set_option maxHeartbeats 2000000 in
/-- **Polarised `faltingsT7b_complementary_norm`**: the Dolbeault classes of the complementary
sections of `ω, ψ` have the L² inner product of the forms (canonical unit metric). -/
theorem faltingsLambdaNu0CanonicalNorm_complementary_inner
    (ω ψ : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth) :
    ⟪(complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm
        ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω),
      (complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm
        ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ψ)⟫_ℂ =
      complexFibreHolomorphicOneFormPairing C σ hSmooth P ψ ω := by
  have hU : ∀ dz : ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth,
      complexFibreHolomorphicOneFormToUnitL2 C σ hSmooth P dz =
        complexFibreSmoothFormToL2 C σ hSmooth O P Hc
          (complexFibreComplementaryInverseMetricForm C σ hSmooth O Hc
            ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm dz)) := by
    intro dz
    show complexFibreSmoothFormToL2 C σ hSmooth O P Hc
      ((complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth)
        ((complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hh : ∀ t, complexFibreIntegratedH1LinearEquivHarmonic C σ hSmooth O P A Hc
      ((complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm t) =
      complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth O P A Hc t := fun t =>
    complexFibreIntegratedH1EquivComplementaryHolomorphic_symm_harmonic C σ hSmooth O P A Hc t
  have a2 := complexFibreIntegratedHarmonicOne_input_inner C σ hSmooth O P A Hc
    (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth O P A Hc
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω))
    (complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth O P A Hc
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ψ))
  calc _ = ⟪complexFibreIntegratedH1LinearEquivHarmonic C σ hSmooth O P A Hc
          ((complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm
            ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω)),
        complexFibreIntegratedH1LinearEquivHarmonic C σ hSmooth O P A Hc
          ((complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm
            ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ψ))⟫_ℂ :=
        complexFibreIntegratedH1_inner C σ hSmooth O P A Hc _ _
    _ = ⟪complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth O P A Hc
          ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ω),
        complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth O P A Hc
          ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm ψ)⟫_ℂ :=
        congrArg₂ (inner ℂ) (hh _) (hh _)
    _ = ⟪complexFibreHolomorphicOneFormToUnitL2 C σ hSmooth P ω,
        complexFibreHolomorphicOneFormToUnitL2 C σ hSmooth P ψ⟫_ℂ :=
        a2.symm.trans (congrArg₂ (inner ℂ)
          ((complexFibreComplementaryHolomorphicToHarmonicOne_input C σ hSmooth O P A Hc _).trans
            (hU ω).symm)
          ((complexFibreComplementaryHolomorphicToHarmonicOne_input C σ hSmooth O P A Hc _).trans
            (hU ψ).symm))
    _ = _ := (complexFibreHolomorphicOneFormPairing_eq_unitInner C σ hSmooth P ψ ω).symm

end Complementary

/-! ### The normalisation at every genus -/

section Norm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X] (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local instance faltingsLambdaNu0CanonicalNormTopology' :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hGI : GeometricallyIrreducible (genericFibreMap C))
  [ConnectedSpace (ComplexRationalPoint C σ)]

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Hc" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "g1" => finrank ℂ (FaltingsLambdaUnitH C σ 1)

variable {C σ hSmooth P A hConnected hregular hdim hGI}

/-- The L² Gram matrix `(⟨ω_j, ω_k⟩)_{j,k}`, `⟨ω, ψ⟩ = (i/2)∫ ψ ∧ ω̄`, of a family in `H⁰(X_σ, Ω¹)`. -/
def faltingsLambdaL2Gram {n : ℕ} (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (ω : Fin n → complexFibreAnalyticOmegaSubmodule C σ hSmooth 0) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k => complexFibreHolomorphicOneFormPairing C σ hSmooth P
    (faltingsT7bOmegaZeroForm C σ hSmooth (ω j)) (faltingsT7bOmegaZeroForm C σ hSmooth (ω k))

/-- Through a Serre-dual basis, coordinates are values of the GAGA/Serre comparison `e1`. -/
theorem faltingsLambdaNu0CanonicalNorm_repr
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (ω : Fin g1 → complexFibreAnalyticOmegaSubmodule C σ hSmooth 0)
    (α : Basis (Fin g1) ℂ (FaltingsLambdaUnitH C σ 1))
    (hα : ∀ j k, (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1 (α j) (ω k) =
      if j = k then 1 else 0)
    (x : FaltingsLambdaUnitH C σ 1) (j : Fin g1) :
    α.repr x j = (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1 x (ω j) := by
  classical
  conv_rhs => rw [← α.sum_repr x]
  rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
  simp only [LinearEquiv.map_smul, LinearMap.smul_apply, hα, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxHeartbeats 4000000 in
/-- **Faltings' normalisation (iii) of `λ(O)`, every genus — the norm of `1 ⊗ (α∧)^∨`.** For any
family `ω_1, …, ω_g` in `H⁰(X_σ, Ω¹)` (`g = h¹(X_σ, O)`) and any basis `α` of `H¹(X_σ, O)` Serre-dual
to it (`e1(α_j)(ω_k) = δ_jk`), the canonical metric `faltingsLambdaNu0Canonical = π^{h¹}·faltingsLambdaNu0`
(canonical unit metric) of `1 ⊗ (α_1 ∧ … ∧ α_g)^∨` is the modulus of the transition determinant to a
Dolbeault-orthonormal basis, and its square is the L² Gram determinant `det((i/2)∫ ω_k ∧ ω̄_j)`. -/
theorem faltingsLambdaNu0Canonical_serreDual_sq
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (ω : Fin g1 → complexFibreAnalyticOmegaSubmodule C σ hSmooth 0)
    (α : Basis (Fin g1) ℂ (FaltingsLambdaUnitH C σ 1))
    (hα : ∀ j k, (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1 (α j) (ω k) =
      if j = k then 1 else 0) :
    ((faltingsLambdaNu0Canonical C σ hSmooth P A Hc hGI
        (detLineVector (faltingsLambdaH0Basis C σ hSmooth hGI) α) : ℝ) : ℂ) ^ 2 =
      (faltingsLambdaL2Gram P ω).det := by
  classical
  obtain ⟨ε, hε, hS⟩ := Γ.serre
  set b0 := faltingsLambdaH0Basis C σ hSmooth hGI
  set c := faltingsLambdaH1Basis C σ hSmooth P A Hc
  set u : Fin g1 → ComplexFibreIntegratedH1 C σ hSmooth O P A Hc :=
    fun i => faltingsLambdaH1Map C σ hSmooth P A Hc (c i) with hudef
  have hon : Orthonormal ℂ u :=
    faltingsLambdaH1Basis_orthonormal C σ hSmooth P A Hc Γ.h1Map_injective
  set v : Fin g1 → ComplexFibreIntegratedH1 C σ hSmooth O P A Hc := fun j =>
    (complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth O Hc P A).symm
      ((complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).symm
        (faltingsT7bOmegaZeroForm C σ hSmooth (ω j))) with hvdef
  -- dimension count: `h¹(O) = dim H¹_Dol`
  have hdimH : g1 = finrank ℂ (ComplexFibreIntegratedH1 C σ hSmooth O P A Hc) := by
    rw [(Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1.finrank_eq,
      Subspace.dual_finrank_eq,
      ← complexFibreComplementaryHolomorphic_finrank_eq_h1 C σ hSmooth O P A Hc,
      (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth).finrank_eq]
    change finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth 0) = _
    rw [complexFibreAnalyticOmegaSubmodule_zero]
  -- step 1: the metric is `π^g · |det(α → c)|`
  have h1 : faltingsLambdaNu0Canonical C σ hSmooth P A Hc hGI (detLineVector b0 α) =
      π ^ g1 * ‖α.det c‖ := by
    rw [faltingsLambdaNu0Canonical_apply]
    congr 1
    change ‖detLineCoordinate b0 c (detLineVector b0 α)‖ = _
    rw [detLineCoordinate_change b0 b0 α c, detLineCoordinate_detLineVector, Basis.det_self,
      one_mul, mul_one]
  -- step 2: the transition matrix is `(ε/π) • ⟪v_j, u_i⟫`
  have hmat : α.toMatrix c = ((ε / π : ℂ)) • Matrix.of fun j i => ⟪v j, u i⟫_ℂ := by
    ext j i
    rw [Basis.toMatrix_apply, faltingsLambdaNu0CanonicalNorm_repr Γ ω α hα, hS,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    change ε * (2 * π * Complex.I)⁻¹ * ((2 * Complex.I) * ⟪v j, u i⟫_ℂ) = _
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
    field_simp
  have hdet : α.det c = (ε / π : ℂ) ^ g1 * (Matrix.of fun j i => ⟪v j, u i⟫_ℂ).det := by
    rw [Basis.det_apply, hmat, Matrix.det_smul, Fintype.card_fin]
  -- step 3: Parseval
  have hpars := faltingsLambdaNu0CanonicalNorm_det_mul_star u v hon hdimH
  have hgram : (Matrix.of fun j k => ⟪v j, v k⟫_ℂ) = (faltingsLambdaL2Gram P ω).transpose := by
    ext j k
    rw [Matrix.of_apply, Matrix.transpose_apply, faltingsLambdaL2Gram, Matrix.of_apply]
    exact faltingsLambdaNu0CanonicalNorm_complementary_inner C σ hSmooth P A _ _
  rw [hgram, Matrix.det_transpose] at hpars
  -- assemble
  set dN := (Matrix.of fun j i => ⟪v j, u i⟫_ℂ).det
  have hε1 : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hreal : π ^ g1 * ‖α.det c‖ = ‖dN‖ := by
    rw [hdet, norm_mul, norm_pow, norm_div, hε1, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, ← mul_assoc, ← mul_pow, mul_one_div_cancel
        Real.pi_pos.ne', one_pow, one_mul]
  rw [h1, hreal, ← hpars, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- **T1-N, square-root form**: `faltingsLambdaNu0Canonical (1 ⊗ (α∧)^∨) = √det(Gram)`; the Gram
determinant is real and nonnegative. -/
theorem faltingsLambdaNu0Canonical_serreDual_eq_sqrt
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (ω : Fin g1 → complexFibreAnalyticOmegaSubmodule C σ hSmooth 0)
    (α : Basis (Fin g1) ℂ (FaltingsLambdaUnitH C σ 1))
    (hα : ∀ j k, (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1 (α j) (ω k) =
      if j = k then 1 else 0) :
    faltingsLambdaNu0Canonical C σ hSmooth P A Hc hGI
        (detLineVector (faltingsLambdaH0Basis C σ hSmooth hGI) α) =
      Real.sqrt (faltingsLambdaL2Gram P ω).det.re ∧
    (faltingsLambdaL2Gram P ω).det = (((faltingsLambdaL2Gram P ω).det.re : ℝ) : ℂ) ∧
    0 ≤ (faltingsLambdaL2Gram P ω).det.re := by
  have h := faltingsLambdaNu0Canonical_serreDual_sq Γ ω α hα
  set ν := faltingsLambdaNu0Canonical C σ hSmooth P A Hc hGI
    (detLineVector (faltingsLambdaH0Basis C σ hSmooth hGI) α)
  have hre : (faltingsLambdaL2Gram P ω).det.re = ν ^ 2 := by
    rw [← h]; norm_cast
  have hν : 0 ≤ ν := (faltingsLambdaNu0Canonical_pos C σ hSmooth P A Hc hGI _
    (by
      intro h0
      have := congrArg (detLineCoordinate (faltingsLambdaH0Basis C σ hSmooth hGI) α) h0
      rw [detLineCoordinate_detLineVector, LinearEquiv.map_zero] at this
      exact one_ne_zero this)).le
  refine ⟨?_, ?_, ?_⟩
  · rw [hre, Real.sqrt_sq hν]
  · rw [hre, ← h]; push_cast; ring
  · rw [hre]; positivity

/-- **Faltings' normalisation**: for an L²-orthonormal family `ω` (`(i/2)∫ ω_k ∧ ω̄_j = δ_jk`)
and its Serre-dual basis `α`, `faltingsLambdaNu0Canonical (1 ⊗ (α_1 ∧ … ∧ α_g)^∨) = 1`. -/
theorem faltingsLambdaNu0Canonical_serreDual_of_orthonormal
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (ω : Fin g1 → complexFibreAnalyticOmegaSubmodule C σ hSmooth 0)
    (hω : faltingsLambdaL2Gram P ω = 1)
    (α : Basis (Fin g1) ℂ (FaltingsLambdaUnitH C σ 1))
    (hα : ∀ j k, (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1 (α j) (ω k) =
      if j = k then 1 else 0) :
    faltingsLambdaNu0Canonical C σ hSmooth P A Hc hGI
        (detLineVector (faltingsLambdaH0Basis C σ hSmooth hGI) α) = 1 := by
  rw [(faltingsLambdaNu0Canonical_serreDual_eq_sqrt Γ ω α hα).1, hω, Matrix.det_one,
    Complex.one_re, Real.sqrt_one]

/-- **The Serre-dual basis** of `H¹(X_σ, O)` of a basis `ω` of `H⁰(X_σ, Ω¹)` (indexed by
`Fin h¹(O)`): `α_j = e1⁻¹(ω_j^*)`. -/
def faltingsLambdaSerreDualBasis
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (ω : Basis (Fin g1) ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth 0)) :
    Basis (Fin g1) ℂ (FaltingsLambdaUnitH C σ 1) :=
  ω.dualBasis.map (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1.symm

theorem faltingsLambdaSerreDualBasis_spec
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (ω : Basis (Fin g1) ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth 0)) (j k : Fin g1) :
    (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1
        (faltingsLambdaSerreDualBasis Γ ω j) (ω k) = if j = k then 1 else 0 := by
  classical
  have h := LinearEquiv.apply_symm_apply (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1
    (ω.dualBasis j)
  have h2 := LinearMap.congr_fun h (ω k)
  refine h2.trans ((ω.dualBasis_apply_self j k).trans ?_)
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg (Ne.symm hjk), if_neg hjk]

/-- **T1-N for every basis of `H⁰(Ω¹)`, every genus**: with `α` the Serre-dual basis of `ω`,
`faltingsLambdaNu0Canonical (1 ⊗ (α∧)^∨)² = det((i/2)∫ ω_k ∧ ω̄_j)`. -/
theorem faltingsLambdaNu0Canonical_serreDualBasis_sq
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (ω : Basis (Fin g1) ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth 0)) :
    ((faltingsLambdaNu0Canonical C σ hSmooth P A Hc hGI
        (detLineVector (faltingsLambdaH0Basis C σ hSmooth hGI)
          (faltingsLambdaSerreDualBasis Γ ω)) : ℝ) : ℂ) ^ 2 =
      (faltingsLambdaL2Gram P ⇑ω).det :=
  faltingsLambdaNu0Canonical_serreDual_sq Γ ω _ (faltingsLambdaSerreDualBasis_spec Γ ω)

/-- **The `1/π` defect of `faltingsLambdaNu0`, every genus**: the Dolbeault-L² normalisation gives
`π^{-g}·√det(Gram)`, i.e. `faltingsLambdaNu0 = π^{-h¹} · ` Faltings' normalisation. -/
theorem faltingsLambdaNu0_serreDual_eq
    (Γ : FaltingsGagaSerreBase C σ hSmooth P A hConnected hregular hdim hGI)
    (ω : Fin g1 → complexFibreAnalyticOmegaSubmodule C σ hSmooth 0)
    (α : Basis (Fin g1) ℂ (FaltingsLambdaUnitH C σ 1))
    (hα : ∀ j k, (Γ.toGaga.gaga (complexLine C σ O) 0 FoldLine.unit).e1 (α j) (ω k) =
      if j = k then 1 else 0) :
    faltingsLambdaNu0 C σ hSmooth P A Hc hGI
        (detLineVector (faltingsLambdaH0Basis C σ hSmooth hGI) α) =
      Real.sqrt (faltingsLambdaL2Gram P ω).det.re / π ^ g1 := by
  rw [← (faltingsLambdaNu0Canonical_serreDual_eq_sqrt Γ ω α hα).1,
    faltingsLambdaNu0Canonical_apply]
  field_simp

end Norm

end ArithCoh.Faltings.Lambda

#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0CanonicalNorm_det_mul_star
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0CanonicalNorm_complementary_inner
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaL2Gram
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0CanonicalNorm_repr
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0Canonical_serreDual_sq
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0Canonical_serreDual_eq_sqrt
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0Canonical_serreDual_of_orthonormal
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaSerreDualBasis
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaSerreDualBasis_spec
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0Canonical_serreDualBasis_sq
#print axioms ArithCoh.Faltings.Lambda.faltingsLambdaNu0_serreDual_eq
