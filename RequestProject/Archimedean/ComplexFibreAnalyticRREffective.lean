module

public import RequestProject.Archimedean.ComplexFibreAnalyticRROmega
public import RequestProject.Archimedean.ComplexFibreAnalyticRRConstructFunction

/-!
# Analytic Riemann–Roch on `X_σ` for effective divisors (theta T9, `D ≥ 0`)

`complexFibreAnalyticRiemannRochAt_of_nonneg`: on a compact connected `X_σ`, for every
effective divisor `D`, `L(D)` and `Ω(D)` are finite-dimensional and

  `h⁰(D) - h⁰(K - D) = deg D - g + 1`.

Counting: `ker Φ` is the constants (`dim 1`), `range Φ = M(ker Ob)` with `M` injective, so
`h⁰(D) = 1 + dim ker Ob = 1 + deg D - rank Ob`, and `rank Ob = g - dim Ω(D)` because
`Ω(D) ≅ (range Ob)`'s coannihilator in the `g`-dimensional space of holomorphic forms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical Module
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth

local instance analyticRREffectivePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

theorem complexFibreRRIndex_card {D : ComplexFibreAnalyticDivisor C σ} (hD : ∀ q, 0 ≤ D q) :
    (Fintype.card (ComplexFibreRRIndex D) : ℤ) = complexFibreAnalyticDivisorDeg D := by
  rw [Fintype.card_sigma, Nat.cast_sum]
  simp only [Fintype.card_fin, complexFibreRR_toNat_eq hD]
  rw [complexFibreAnalyticDivisorDeg, Finsupp.sum]
  exact Finset.sum_coe_sort D.support (fun q => D q)

/-- **Analytic Riemann–Roch for effective divisors.** -/
theorem complexFibreAnalyticRiemannRochAt_of_nonneg [ConnectedSpace (ComplexRationalPoint C σ)]
    (D : ComplexFibreAnalyticDivisor C σ) (hD : ∀ q, 0 ≤ D q) :
    ComplexFibreAnalyticRiemannRochAt C σ hSmooth D := by
  classical
  haveI : FiniteDimensional ℂ Forms :=
    complexFibreUnitCorrectedHolomorphicOneForms_finiteDimensional_ofTheta C σ hSmooth
  obtain ⟨dat⟩ := complexFibreRRPointCharts_nonempty C σ hSmooth D.support
  set Φ := complexFibreRRPrincipalMap dat
  set M := complexFibreRRTailMap dat
  set Ob := complexFibreRRObstruction dat
  -- the range of `Φ`
  have hrange : LinearMap.range Φ = (LinearMap.ker Ob).map M := by
    ext y
    constructor
    · rintro ⟨f, rfl⟩
      obtain ⟨c, hc, hfc⟩ := complexFibreRRPrincipalMap_mem dat hD f
      exact ⟨c, hc, hfc.symm⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨complexFibreRRMLFunction dat c hc hD, complexFibreRRPrincipalMap_mlFunction dat c hc hD⟩
  -- the kernel of `Φ`
  set one := complexFibreRROneOff hSmooth D hD
  have hker : LinearMap.ker Φ = ℂ ∙ one := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hf
      obtain ⟨c, hc⟩ := complexFibreRRPrincipalMap_ker dat hD f hf
      exact ⟨c, hc.symm⟩
    · rintro ⟨c, rfl⟩
      rw [map_smul, complexFibreRRPrincipalMap_oneOff dat hD, smul_zero]
  have hone : one ≠ 0 := complexFibreRROneOff_ne_zero hD
  have hkerdim : finrank ℂ (LinearMap.ker Φ) = 1 := by
    rw [hker]
    exact finrank_span_singleton hone
  -- finite-dimensionality of `L(D)`
  haveI hLfin : FiniteDimensional ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) := by
    have hfg := Submodule.fg_of_fg_map_of_fg_inf_ker Φ (s := ⊤)
      (by rw [Submodule.map_top]; exact Submodule.fg_of_fg_map_injective _ (Submodule.injective_subtype _)
        (IsNoetherian.noetherian _))
      (by rw [top_inf_eq, hker]; exact Submodule.fg_span_singleton one)
    exact Module.finite_def.mpr hfg
  -- the obstruction side
  have hMinj := complexFibreRRTailMap_injective dat hD
  have hmapdim : finrank ℂ ((LinearMap.ker Ob).map M) = finrank ℂ (LinearMap.ker Ob) :=
    (Submodule.equivMapOfInjective M hMinj (LinearMap.ker Ob)).finrank_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  have hrnOb := LinearMap.finrank_range_add_finrank_ker Ob
  have hcoann := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range Ob)
  have hOmega := (complexFibreRRObstructionCoannihilatorEquiv hD dat).finrank_eq
  have hT : (finrank ℂ (ComplexFibreRRIndex D → ℂ) : ℤ) = complexFibreAnalyticDivisorDeg D := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact complexFibreRRIndex_card C σ hD
  refine ⟨hLfin, LinearEquiv.finiteDimensional (complexFibreRRObstructionCoannihilatorEquiv hD dat), ?_⟩
  rw [hrange, hmapdim, hkerdim] at hrn
  rw [← hOmega, ← hT]
  change _ = _ - (finrank ℂ Forms : ℤ) + 1
  have h1 : (finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D) : ℤ) =
      finrank ℂ (LinearMap.ker Ob) + 1 := by exact_mod_cast hrn.symm
  have h2 : (finrank ℂ (LinearMap.range Ob) : ℤ) + finrank ℂ (LinearMap.ker Ob) =
      finrank ℂ (ComplexFibreRRIndex D → ℂ) := by exact_mod_cast hrnOb
  have h3 : (finrank ℂ (LinearMap.range Ob) : ℤ) +
      finrank ℂ (LinearMap.range Ob).dualCoannihilator = finrank ℂ Forms := by
    exact_mod_cast hcoann
  linarith

end ArithCoh.Archimedean
