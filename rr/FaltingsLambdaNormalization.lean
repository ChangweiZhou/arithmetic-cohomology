import FaltingsArakelovAdmissibleOmegaGaga
import FaltingsOriginalUnitConstants
import RequestProject.Archimedean.ComplexFibreIntegratedH1Metric
import RequestProject.Archimedean.ComplexFibreCanonicalUnitPartition
import RequestProject.FiniteHermitian.DeterminantLine
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion

/-! # M5d / T1-N: the canonical normalization `ν0` of the λ-metric on `X_σ`

Faltings 1984, p.401 [p✓]: *"Our previously defined volumes were only given up to a common
factor. We choose this factor such that the norm on `λ(RΓ(X, Ω¹)) = Λ^g Γ(X, Ω¹)` is the one
determined by the scalar product on `Γ(X, Ω¹)`."*

In this tree the common factor is the norm `ν0` on the point λ-line of `O`,
`λ(O) = pointLambda C σ (complexLine C σ O) = Λ^{h⁰} H⁰(X_σ, O) ⊗ (Λ^{h¹} H¹(X_σ, O))^∨`
(algebraic cohomology of the complex fibre); every λ(O(D)) norm of
`actualRRGreenHaarChi` is folded from it. Under Serre duality `λ(O) ≅ λ(Ω¹)`
(`H¹(O) ≅ H⁰(Ω¹)^∨`, `H¹(Ω¹) ≅ ℂ` by the trace, dual to `1 ∈ H⁰(O)`), Faltings' normalization
of `λ(Ω¹)` is the **Hodge metric on `λ(O)`**:
* on `H⁰(X_σ, O) = ℂ · 1`, the norm with `‖1‖ = 1`;
* on `H¹(X_σ, O)`, the L² (harmonic) metric of Dolbeault `H¹_∂̄(X_σ, O)`, transported along
  the actual algebraic-to-Dolbeault comparison map `H¹(X_σ, O) → H¹_∂̄(X_σ, O)` (injective by
  GAGA, `ArakelovGagaH1Unit`).

## What is defined and proved

* `faltingsLambdaH0Unit`: the actual linear iso `H⁰(X_σ, O) ≃ ℂ` (constants; uses `hGI`), with
  inverse sending `1` to the unit section.
* `faltingsLambdaH1Map`: the actual algebraic-to-Dolbeault map in degree one, into the
  integrated H¹ (`ComplexFibreIntegratedH1 … P A H`) carrying its harmonic L² inner product.
* `faltingsLambdaNu0`: the canonical `ν0`. If the comparison map is injective it is the
  coordinate norm for `b₀ = (1)` and an L²-orthonormal basis of `H¹(O)`; otherwise (never at
  the canonical choices once GAGA holds) a coordinate norm of a fixed basis.
* `faltingsLambdaNu0_smul`, `faltingsLambdaNu0_pos`: the two properties `actualRRGreenHaarChi`
  needs (`hν0Hom`, `hν0Pos`).
* `faltingsLambdaNu0_eq_of_orthonormal` (**the normalization**): given injectivity (from
  `ArakelovGagaH1Unit`: `faltingsLambdaH1Map_injective_of_gaga`), for EVERY basis `c` of
  `H¹(X_σ, O)` whose image is L²-orthonormal,
  `ν0 t = ‖coordinate of t in (1) ⊗ (c₁ ∧ … ∧ c_g)^∨‖`; in particular
  `ν0 (1 ⊗ (c₁ ∧ … ∧ c_g)^∨) = 1` (`faltingsLambdaNu0_detLineVector`). No choice survives.

## Not proved here (stated in prose only)

The identification of this Hodge metric with the Serre dual of the `formInner` (Petersson)
metric on `Γ(X_σ, Ω¹)` and with the fold of ν0 at `K̂` is a universal-constant statement
(conventions `i/2`, `2πi` of the trace); every such constant is absorbed by the uniform
constant `c` of d8 (`FaltingsModuliInput`, p.416 "some fixed constant").
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean ArithCoh.SheafCoh
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.Faltings.RiemannRochConstruction
open scoped InnerProductSpace TensorProduct

local macro "unitConstants%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsOriginalUnitConstants
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.Lambda

/-! ### Coordinate norms on a determinant line -/

section Generic

variable {n m : ℕ} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The coordinate norm `t ↦ ‖t / (b₁ ∧ … ∧ bₙ ⊗ (c₁ ∧ … ∧ c_m)^∨)‖`. -/
def faltingsLambdaCoordNorm (b : Basis (Fin n) ℂ V) (c : Basis (Fin m) ℂ W)
    (t : DetLine n m V W) : ℝ :=
  ‖detLineCoordinate b c t‖

theorem faltingsLambdaCoordNorm_smul (b : Basis (Fin n) ℂ V) (c : Basis (Fin m) ℂ W)
    (z : ℂ) (t : DetLine n m V W) :
    faltingsLambdaCoordNorm b c (z • t) = ‖z‖ * faltingsLambdaCoordNorm b c t := by
  unfold faltingsLambdaCoordNorm
  rw [map_smul, smul_eq_mul, norm_mul]

theorem faltingsLambdaCoordNorm_pos (b : Basis (Fin n) ℂ V) (c : Basis (Fin m) ℂ W)
    (t : DetLine n m V W) (ht : t ≠ 0) : 0 < faltingsLambdaCoordNorm b c t := by
  unfold faltingsLambdaCoordNorm
  exact norm_pos_iff.2 fun h => ht ((detLineCoordinate b c).map_eq_zero_iff.1 h)

theorem faltingsLambdaCoordNorm_detLineVector (b : Basis (Fin n) ℂ V)
    (c : Basis (Fin m) ℂ W) : faltingsLambdaCoordNorm b c (detLineVector b c) = 1 := by
  unfold faltingsLambdaCoordNorm
  rw [detLineCoordinate_detLineVector, norm_one]

/-- Change of bases multiplies the coordinate norm by `|det| · |det|`. -/
theorem faltingsLambdaCoordNorm_change (b b' : Basis (Fin n) ℂ V)
    (c c' : Basis (Fin m) ℂ W) (t : DetLine n m V W) :
    faltingsLambdaCoordNorm b' c' t =
      ‖b'.det b‖ * ‖c.det c'‖ * faltingsLambdaCoordNorm b c t := by
  unfold faltingsLambdaCoordNorm
  rw [detLineCoordinate_change b b' c c', norm_mul, norm_mul]

end Generic

/-! ### Bases that are orthonormal after an injective map into an inner product space -/

section Pullback

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/-- A basis of `V` whose image under the injective `ι` is orthonormal. -/
def faltingsPullbackONBasis (ι : V →ₗ[ℂ] W) (hι : Function.Injective ι) :
    Basis (Fin (finrank ℂ V)) ℂ V :=
  ((stdOrthonormalBasis ℂ (LinearMap.range ι)).toBasis.map
      (LinearEquiv.ofInjective ι hι).symm).reindex
    (finCongr (LinearEquiv.ofInjective ι hι).finrank_eq.symm)

theorem faltingsPullbackONBasis_apply (ι : V →ₗ[ℂ] W) (hι : Function.Injective ι)
    (i : Fin (finrank ℂ V)) :
    ι (faltingsPullbackONBasis ι hι i) =
      ((stdOrthonormalBasis ℂ (LinearMap.range ι))
        (finCongr (LinearEquiv.ofInjective ι hι).finrank_eq i) : W) := by
  unfold faltingsPullbackONBasis
  rw [Basis.reindex_apply, Basis.map_apply, OrthonormalBasis.coe_toBasis]
  set y := (stdOrthonormalBasis ℂ (LinearMap.range ι))
    ((finCongr (LinearEquiv.ofInjective ι hι).finrank_eq.symm).symm i)
  have h := LinearEquiv.ofInjective_apply ι (h := hι) ((LinearEquiv.ofInjective ι hι).symm y)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [← h]
  rfl

theorem faltingsPullbackONBasis_orthonormal (ι : V →ₗ[ℂ] W) (hι : Function.Injective ι) :
    Orthonormal ℂ (ι ∘ faltingsPullbackONBasis ι hι) := by
  have h1 := ((stdOrthonormalBasis ℂ (LinearMap.range ι)).orthonormal.comp_linearIsometry
    (LinearMap.range ι).subtypeₗᵢ).comp _
    (finCongr (LinearEquiv.ofInjective ι hι).finrank_eq).injective
  convert h1 using 1
  funext i
  exact faltingsPullbackONBasis_apply ι hι i

omit [FiniteDimensional ℂ W] in
/-- Two bases of `V` with orthonormal images have a unimodular change-of-basis determinant. -/
theorem faltingsPullback_det_norm (ι : V →ₗ[ℂ] W) (hι : Function.Injective ι)
    {k : ℕ} (b c : Basis (Fin k) ℂ V) (hb : Orthonormal ℂ (ι ∘ b))
    (hc : Orthonormal ℂ (ι ∘ c)) : ‖b.det c‖ = 1 := by
  let e := LinearEquiv.ofInjective ι hι
  have hcoe : ∀ v : V, ((e v : LinearMap.range ι) : W) = ι v := fun v => by
    rw [LinearEquiv.ofInjective_apply]
  have hon : ∀ d : Basis (Fin k) ℂ V, Orthonormal ℂ (ι ∘ d) →
      Orthonormal ℂ (d.map e) := by
    intro d hd
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have := hd.1 i
      show ‖(d.map e) i‖ = 1
      rw [Basis.map_apply, Submodule.coe_norm, hcoe]
      exact this
    · have := hd.2 hij
      show ⟪(d.map e) i, (d.map e) j⟫_ℂ = 0
      rw [Basis.map_apply, Basis.map_apply, Submodule.coe_inner, hcoe, hcoe]
      exact this
  let B := (b.map e).toOrthonormalBasis (hon b hb)
  let Cc := (c.map e).toOrthonormalBasis (hon c hc)
  have hdet : b.det c = B.toBasis.det Cc := by
    rw [Module.Basis.toBasis_toOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
      Basis.det_map]
    congr 1
    funext i
    simp only [Function.comp_apply, Basis.map_apply, LinearEquiv.symm_apply_apply]
  rw [hdet]
  exact B.det_to_matrix_orthonormalBasis Cc

end Pullback

/-! ### The complex fibre -/

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance faltingsLambdaPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- `H^q(X_σ, O)` (algebraic, base `ℂ`-structure): the factors of `pointLambda`. -/
abbrev FaltingsLambdaUnitH (q : ℕ) :=
  HR (baseHom (complexFibreMap C σ)) (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) q

/-- **`H⁰(X_σ, O) ≃ ℂ`**, the actual constants isomorphism: `x ↦ the constant value`;
its inverse sends `1` to the unit section. -/
def faltingsLambdaH0Unit (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    FaltingsLambdaUnitH C σ 0 ≃ₗ[ℂ] ℂ :=
  letI := (complexFibreMap C σ).sectionsAlgebra ⊤
  (cohomologyEquiv (baseHom (complexFibreMap C σ)) (pullbackUnitIso (complexFibreι C σ)) 0).trans
    (((unitConstants% originalComplexUnitH0Sections) C σ).trans
      (AlgEquiv.ofBijective (Algebra.ofId ℂ Γ(complexFibre C σ, ⊤))
        ((unitConstants% originalComplexConstants_bijective) C σ hSmooth hGI)).toLinearEquiv.symm)

include hSmooth in
theorem faltingsLambdaH0_finrank (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    1 = finrank ℂ (FaltingsLambdaUnitH C σ 0) := by
  rw [(faltingsLambdaH0Unit C σ hSmooth hGI).finrank_eq, finrank_self]

/-- The basis `(1)` of `H⁰(X_σ, O)`: the unit section. -/
def faltingsLambdaH0Basis (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    Basis (Fin (finrank ℂ (FaltingsLambdaUnitH C σ 0))) ℂ (FaltingsLambdaUnitH C σ 0) :=
  ((Basis.singleton (Fin 1) ℂ).map (faltingsLambdaH0Unit C σ hSmooth hGI).symm).reindex
    (finCongr (faltingsLambdaH0_finrank C σ hSmooth hGI))

/-- The basis vector of `H⁰(X_σ, O)` is the constant `1`. -/
theorem faltingsLambdaH0Basis_apply (hGI : GeometricallyIrreducible (genericFibreMap C))
    (i : Fin (finrank ℂ (FaltingsLambdaUnitH C σ 0))) :
    faltingsLambdaH0Unit C σ hSmooth hGI (faltingsLambdaH0Basis C σ hSmooth hGI i) = 1 := by
  unfold faltingsLambdaH0Basis
  rw [Basis.reindex_apply, Basis.map_apply, LinearEquiv.apply_symm_apply,
    Basis.singleton_apply]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- **The algebraic-to-Dolbeault map in degree one**, `H¹(X_σ, O) → H¹_∂̄(X_σ, O)`, landing in
the integrated H¹ that carries the harmonic L² inner product for `P, A, H`. -/
def faltingsLambdaH1Map :
    FaltingsLambdaUnitH C σ 1 →ₗ[ℂ]
      ComplexFibreIntegratedH1 C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A H :=
  (complexFibreAlgebraicToDolbeaultH1Linear C σ (SheafOfModules.unit C.X.ringCatSheaf) hSmooth
      (complexFibreUnitLine_locallyRankOne C)).comp
    (arakelovHRLinearEquiv C σ (SheafOfModules.unit C.X.ringCatSheaf) 1).toLinearMap

/-- A fixed basis of `H¹(X_σ, O)`, used only off the GAGA locus. -/
def faltingsLambdaH1FallbackBasis :
    Basis (Fin (finrank ℂ (FaltingsLambdaUnitH C σ 1))) ℂ (FaltingsLambdaUnitH C σ 1) :=
  haveI := complexFibre_line_cohomology_finite C σ
    (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (complexLine_locallyRankOne C σ _ (complexFibreUnitLine_locallyRankOne C)) 1
  Module.finBasis ℂ _

open Classical in
/-- The `H¹` basis of the normalization: L²-orthonormal after the comparison map when that map
is injective (GAGA), the fallback basis otherwise. -/
def faltingsLambdaH1Basis :
    Basis (Fin (finrank ℂ (FaltingsLambdaUnitH C σ 1))) ℂ (FaltingsLambdaUnitH C σ 1) :=
  if h : Function.Injective (faltingsLambdaH1Map C σ hSmooth P A H) then
    faltingsPullbackONBasis (faltingsLambdaH1Map C σ hSmooth P A H) h
  else faltingsLambdaH1FallbackBasis C σ

/-- **M5d / T1-N: the canonical normalization `ν0` of the λ-metric** on
`λ(O) = Λ H⁰(X_σ, O) ⊗ (Λ H¹(X_σ, O))^∨`: the Hodge metric, i.e. the coordinate norm in the
unit section of `H⁰` and an L²-orthonormal basis of `H¹`. -/
def faltingsLambdaNu0 (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ :=
  faltingsLambdaCoordNorm (faltingsLambdaH0Basis C σ hSmooth hGI)
    (faltingsLambdaH1Basis C σ hSmooth P A H)

theorem faltingsLambdaNu0_smul (hGI : GeometricallyIrreducible (genericFibreMap C)) (c : ℂ)
    (x : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) :
    faltingsLambdaNu0 C σ hSmooth P A H hGI (c • x) =
      ‖c‖ * faltingsLambdaNu0 C σ hSmooth P A H hGI x :=
  faltingsLambdaCoordNorm_smul _ _ c x

theorem faltingsLambdaNu0_pos (hGI : GeometricallyIrreducible (genericFibreMap C))
    (x : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) (hx : x ≠ 0) :
    0 < faltingsLambdaNu0 C σ hSmooth P A H hGI x :=
  faltingsLambdaCoordNorm_pos _ _ x hx

/-- On the GAGA locus the `H¹` basis is L²-orthonormal after the comparison map. -/
theorem faltingsLambdaH1Basis_orthonormal
    (h : Function.Injective (faltingsLambdaH1Map C σ hSmooth P A H)) :
    Orthonormal ℂ (faltingsLambdaH1Map C σ hSmooth P A H ∘ faltingsLambdaH1Basis C σ hSmooth P A H) := by
  unfold faltingsLambdaH1Basis
  rw [dif_pos h]
  exact faltingsPullbackONBasis_orthonormal _ h

/-- **The normalization, basis-free.** If the comparison map `H¹(X_σ, O) → H¹_∂̄(X_σ, O)` is
injective, then for every basis `c` of `H¹(X_σ, O)` that is L²-orthonormal after it,
`ν0 t = ‖coordinate of t in (1) ⊗ (c₁ ∧ … ∧ c_g)^∨‖`. -/
theorem faltingsLambdaNu0_eq_of_orthonormal
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (h : Function.Injective (faltingsLambdaH1Map C σ hSmooth P A H))
    (c : Basis (Fin (finrank ℂ (FaltingsLambdaUnitH C σ 1))) ℂ (FaltingsLambdaUnitH C σ 1))
    (hc : Orthonormal ℂ (faltingsLambdaH1Map C σ hSmooth P A H ∘ c))
    (t : pointLambda C σ (complexLine C σ (SheafOfModules.unit C.X.ringCatSheaf))) :
    faltingsLambdaNu0 C σ hSmooth P A H hGI t =
      ‖detLineCoordinate (faltingsLambdaH0Basis C σ hSmooth hGI) c t‖ := by
  change faltingsLambdaCoordNorm _ _ t = faltingsLambdaCoordNorm _ c t
  rw [faltingsLambdaCoordNorm_change (faltingsLambdaH0Basis C σ hSmooth hGI)
      (faltingsLambdaH0Basis C σ hSmooth hGI) (faltingsLambdaH1Basis C σ hSmooth P A H) c t,
    Basis.det_self, norm_one, one_mul,
    faltingsPullback_det_norm _ h _ _ (faltingsLambdaH1Basis_orthonormal C σ hSmooth P A H h) hc,
    one_mul]

/-- `ν0 (1 ⊗ (c₁ ∧ … ∧ c_g)^∨) = 1` for every L²-orthonormal `c` (on the GAGA locus). -/
theorem faltingsLambdaNu0_detLineVector
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (h : Function.Injective (faltingsLambdaH1Map C σ hSmooth P A H))
    (c : Basis (Fin (finrank ℂ (FaltingsLambdaUnitH C σ 1))) ℂ (FaltingsLambdaUnitH C σ 1))
    (hc : Orthonormal ℂ (faltingsLambdaH1Map C σ hSmooth P A H ∘ c)) :
    faltingsLambdaNu0 C σ hSmooth P A H hGI
        (detLineVector (faltingsLambdaH0Basis C σ hSmooth hGI) c) = 1 := by
  rw [faltingsLambdaNu0_eq_of_orthonormal C σ hSmooth P A H hGI h c hc,
    detLineCoordinate_detLineVector, norm_one]

end ArithCoh.Faltings.Lambda

/-! ### GAGA gives injectivity -/

namespace ArithCoh.Faltings.Lambda

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance faltingsLambdaPointTopologyLCI :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ

/-- **GAGA in degree one** (`ArakelovGagaH1Unit`, the named Prop of
rr/FaltingsArakelovAdmissibleOmegaGaga.lean) makes the comparison map of the normalization
injective, so `faltingsLambdaNu0` is the Hodge metric (`faltingsLambdaNu0_eq_of_orthonormal`). -/
theorem faltingsLambdaH1Map_injective_of_gaga (hG : ArakelovGagaH1Unit C σ hSmooth)
    (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (H : ComplexFibreSmoothLineCoefficientMetric C.toProjectiveFlatRelativeCurve σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) :
    Function.Injective (faltingsLambdaH1Map C.toProjectiveFlatRelativeCurve σ hSmooth P A H) := by
  intro x y hxy
  have h1 := (complexFibreLineDolbeaultH1LinearEquivSheafH1 C.toProjectiveFlatRelativeCurve σ
    hSmooth (SheafOfModules.unit C.X.ringCatSheaf)
    (complexFibreUnitLine_locallyRankOne C.toProjectiveFlatRelativeCurve)).symm.injective hxy
  exact (arakelovHRLinearEquiv C.toProjectiveFlatRelativeCurve σ
    (SheafOfModules.unit C.X.ringCatSheaf) 1).injective (hG.1 h1)

end ArithCoh.Faltings.Lambda
