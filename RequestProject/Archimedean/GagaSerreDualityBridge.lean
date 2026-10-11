module

public import RequestProject.Archimedean.GagaFiniteRankBridge
public import RequestProject.Archimedean.ComplexFibreAlgebraicAnalyticCohomologyScalars

/-!
# GAGA in degree one from degree-zero algebraization and Serre-duality naturality

A noncircular route to the missing H¹ GAGA equivalence. Instead of assuming
that the actual H¹ comparison map is injective, or assuming an equality of
H¹ dimensions, use two independently constructed *perfect* Serre pairings
and the compatibility of the actual comparison maps with these pairings.

**The algebraic and analytic Serre pairings and their compatibility are NOT
proved here.** They are named geometric obligations and not replacements
for the H¹ comparison map. The key benefit is that the H¹ comparison is
recovered from algebraization of H⁰ for the Serre dual coefficient, using
the already proved H⁰ comparison injectivity and analytic finite rank.

No chosen vector-space isomorphism or transported scalar structure is used:
both comparison maps are the original evaluation/Ext-induced ones.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

/-! ## Abstract perfect-pairing square, with an exact converse -/

/-- A commuting Serre-duality square transports surjectivity of the degree-zero
comparison to bijectivity of the degree-one comparison.

The two perfect pairings identify H¹ with the dual of H⁰. No independent
injectivity/surjectivity/rank premise on H¹ is needed. -/
theorem serrePairing_naturality_h1_bijective
    {A0 B0 A1 B1 : Type*}
    [AddCommGroup A0] [Module ℂ A0] [AddCommGroup B0] [Module ℂ B0]
    [AddCommGroup A1] [Module ℂ A1] [AddCommGroup B1] [Module ℂ B1]
    (f0 : A0 →ₗ[ℂ] B0) (f1 : A1 →ₗ[ℂ] B1)
    (algPair : A1 ≃ₗ[ℂ] Module.Dual ℂ A0)
    (anPair : B1 ≃ₗ[ℂ] Module.Dual ℂ B0)
    (hcomm : ∀ (x : A1) (a : A0),
      algPair x a = anPair (f1 x) (f0 a))
    (h0surj : Function.Surjective f0) :
    Function.Bijective f1 := by
  constructor
  · intro x y hxy
    apply algPair.injective
    apply LinearMap.ext
    intro a
    calc
      (algPair x) a = (anPair (f1 x)) (f0 a) := hcomm x a
      _ = (anPair (f1 y)) (f0 a) := by rw [hxy]
      _ = (algPair y) a := (hcomm y a).symm
  · intro y
    let φ : Module.Dual ℂ A0 := (anPair y).comp f0
    let x : A1 := algPair.symm φ
    refine ⟨x, ?_⟩
    apply anPair.injective
    apply LinearMap.ext
    intro b
    obtain ⟨a, rfl⟩ := h0surj b
    calc
      (anPair (f1 x)) (f0 a) = (algPair x) a := (hcomm x a).symm
      _ = φ a := by
        change (algPair (algPair.symm φ)) a = φ a
        rw [algPair.apply_symm_apply]
      _ = (anPair y) (f0 a) := rfl

/-! ## Instantiate on the actual comparison maps of the arithmetic curve -/

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (L Ldual : C.X.Modules)

local instance gagaSerrePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The precise missing Serre-compatibility data, with *actual* source and
target cohomology and the already constructed algebraic-to-holomorphic maps.
The intended `Ldual` is `ω ⊗ L⁻¹`; the construction of that sheaf and its
canonical trace pairings must supply the fields, rather than be assumed by a
claim that GAGA has already been proved. -/
structure SerreGagaPairingData where
  algebraic :
    (modAb (complexLine C σ L)).H' 1 ⊤ ≃ₗ[ℂ]
      Module.Dual ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤)
  analytic :
    (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ ≃ₗ[ℂ]
      Module.Dual ℂ
        ((complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth Ldual).H' 0 ⊤)
  naturality :
    ∀ (x : (modAb (complexLine C σ L)).H' 1 ⊤)
      (a : (modAb (complexLine C σ Ldual)).H' 0 ⊤),
      algebraic x a =
        analytic (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
          C σ L hSmooth 1 x)
          (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
            C σ Ldual hSmooth 0 a)

/-- Degree-one GAGA is derived, not assumed: the only cohomological
comparison required to be surjective is degree-zero for the dual sheaf.
The H⁰ surjectivity is itself obtained from equality of independently
defined algebraic/holomorphic H⁰ ranks and the proved evaluation
injectivity. -/
theorem gagaH1_bijective_of_serre
    (S : SerreGagaPairingData C σ hSmooth L Ldual)
    (hLdual : LocallyRankOne Ldual)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth Ldual)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth Ldual)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth Ldual)
    (hrank :
      Module.finrank ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth Ldual).H' 0 ⊤)) :
    Function.Bijective
      (complexFibreGlobalAlgebraicAnalyticCohomologyMap C σ hSmooth L 1) := by
  let f0 := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
    C σ Ldual hSmooth 0
  let f1 := complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
    C σ L hSmooth 1
  have h0surj : Function.Surjective f0 :=
    gagaH0_surjective_of_finrank C σ hSmooth Ldual hLdual P A H hrank
  have hf1 : Function.Bijective f1 :=
    serrePairing_naturality_h1_bijective f0 f1 S.algebraic S.analytic
      S.naturality h0surj
  exact hf1

/-- Construct the *actual* H¹ linear comparison equivalence from Serre
pairing naturality and H⁰ algebraization of the dual coefficient. -/
noncomputable def gagaH1LinearEquivOfSerre
    (S : SerreGagaPairingData C σ hSmooth L Ldual)
    (hLdual : LocallyRankOne Ldual)
    (P : ComplexFibreFiniteFramePartition C σ hSmooth Ldual)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth Ldual)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth Ldual)
    (hrank :
      Module.finrank ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth Ldual).H' 0 ⊤)) :
    (modAb (complexLine C σ L)).H' 1 ⊤ ≃ₗ[ℂ]
      (complexFibreHolomorphicLineAdditiveSheaf C σ hSmooth L).H' 1 ⊤ :=
  LinearEquiv.ofBijective
    (complexFibreGlobalAlgebraicAnalyticCohomologyLinearMap
      C σ L hSmooth 1)
    (gagaH1_bijective_of_serre C σ hSmooth L Ldual S hLdual P A H hrank)

/-- Both degrees of the original GAGA interface are now derived from
geometric H⁰ rank identities for `L` and `Ldual`, plus the explicit
Serre pairing naturality. In particular there is NO assumed H¹
injectivity and NO H¹ rank-equality assumption. -/
noncomputable def gagaComparisonDataOfSerre
    (hL : LocallyRankOne L)
    (P0 : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A0 : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H0 : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (hrank0 :
      Module.finrank ℂ ((modAb (complexLine C σ L)).H' 0 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth L).H' 0 ⊤))
    (S : SerreGagaPairingData C σ hSmooth L Ldual)
    (hLdual : LocallyRankOne Ldual)
    (Pdual : ComplexFibreFiniteFramePartition C σ hSmooth Ldual)
    (Adual : ComplexFibreSmoothAreaDensity C σ hSmooth Ldual)
    (Hdual : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth Ldual)
    (hrankDual :
      Module.finrank ℂ ((modAb (complexLine C σ Ldual)).H' 0 ⊤) =
      Module.finrank ℂ ((complexFibreHolomorphicLineAdditiveSheaf
        C σ hSmooth Ldual).H' 0 ⊤)) :
    GagaComparisonData C σ hSmooth L :=
  let h1 := gagaH1_bijective_of_serre C σ hSmooth L Ldual S
    hLdual Pdual Adual Hdual hrankDual
  { hL := hL
    surjH0 := gagaH0_surjective_of_finrank C σ hSmooth L
      hL P0 A0 H0 hrank0
    injH1 := h1.1
    surjH1 := h1.2 }

end ArithCoh.Archimedean
