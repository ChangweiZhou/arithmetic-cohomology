module

public import RequestProject.Jorgenson.ForwardDeligneSerreNormalization
public import RequestProject.Jorgenson.ForwardDeligneSerreDeterminant
public import RequestProject.Archimedean.ComplexFibreComplementaryFiniteDimensional

/-!
# The actual degree-one Serre pairing on X_σ is a Hermitian Serre pairing

`ComplementaryL2 = H⁰(X_σ, V')` (the branch's complementary holomorphic sections, `V' = K ⊗ V^∨`
realized by coefficient transitions `g_ij⁻¹ · (chart derivative)`) with its actual L² metric
`⟪t, t'⟫ = Σᵢ ∫ wᵢ conj(tᵢ) t'ᵢ / Hᵢ dx dy` (fibre metric `H⁻¹`;
`complementaryL2_inner_eq`). The analytic Serre pairing `S(u,t) = ∫ α_u ∧ t` on
`H¹(V) × H⁰(V')` (literal oriented integral on harmonic representatives), divided by the
oriented wedge factor `2i` (equivalently: Deligne's `(1/2πi)∫` times `π`, both metrics being
`1/π` times the branch's in Deligne's normalization, see `ForwardDeligneSerreNormalization`)
is a perfect pairing (`serreOneNormalized_isPerfPair`) and a Hermitian Serre pairing with
partner map `eC⁻¹` (`serreOneNormalized_isHermitian`). These are exactly the degree-one
hypotheses of the abstract Lemma 1.3 (`serreDetMapOfBases_norm`).

Not available: the degree-zero pairing `H⁰(V) × H¹(V') → ℂ`, since `H¹(X_σ, V')` (the
Dolbeault cohomology of `V'`) is not constructed on the branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.FiniteHermitian ArithCoh.Archimedean
open scoped InnerProductSpace ComplexConjugate

namespace ArithCoh.Jorgenson.DeligneSerre

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance deligneSerreActualPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "H1" => ComplexFibreIntegratedH1 C σ hSmooth L P A H
local notation "Comp" => ComplexFibreComplementaryHolomorphicSections C σ hSmooth L
local notation "eC" => complexFibreIntegratedH1EquivComplementaryHolomorphic C σ hSmooth L H P A

/-- `H⁰(X_σ, V')` carrying its L² metric (type synonym of the complementary sections). -/
@[nolint unusedArguments]
def ComplementaryL2 (_P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (_A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (_H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : Type :=
  ComplexFibreComplementaryHolomorphicSections C σ hSmooth L

local notation "W" => ComplementaryL2 C σ hSmooth L P A H

instance : AddCommGroup W := inferInstanceAs (AddCommGroup Comp)
instance : Module ℂ W := inferInstanceAs (Module ℂ Comp)

/-- The identity `W → Comp`. -/
def ComplementaryL2.toComp : W ≃ₗ[ℂ] Comp := LinearEquiv.refl ℂ Comp

/-- The Serre partner `H⁰(V') → H¹(V)` (conjugate-linear). -/
def complementaryPartner : W ≃ₗ⋆[ℂ] H1 := (eC).symm

local notation "φ" => complementaryPartner C σ hSmooth L P A H

/-- The transported Hermitian core: `⟪t, t'⟫ := ⟪φ t', φ t⟫`. -/
def complementaryL2Core : InnerProductSpace.Core ℂ W where
  inner t t' := @inner ℂ H1 _ (φ t') (φ t)
  conj_inner_symm t t' := by
    change conj ⟪φ t, φ t'⟫_ℂ = ⟪φ t', φ t⟫_ℂ
    exact inner_conj_symm _ _
  re_inner_nonneg t := inner_self_nonneg
  add_left t t' t'' := by
    change ⟪φ t'', φ (t + t')⟫_ℂ = ⟪φ t'', φ t⟫_ℂ + ⟪φ t'', φ t'⟫_ℂ
    rw [map_add, inner_add_right]
  smul_left t t' r := by
    change ⟪φ t', φ (r • t)⟫_ℂ = conj r * ⟪φ t', φ t⟫_ℂ
    rw [(φ).map_smulₛₗ, inner_smul_right]
  definite t ht := by
    change ⟪φ t, φ t⟫_ℂ = 0 at ht
    have h : φ t = 0 := inner_self_eq_zero.mp ht
    exact (φ).injective (h.trans (map_zero _).symm)

instance : NormedAddCommGroup W :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ W _ _ _ (complementaryL2Core C σ hSmooth L P A H)

instance : InnerProductSpace ℂ W :=
  InnerProductSpace.ofCore (complementaryL2Core C σ hSmooth L P A H).toCore

theorem complementaryL2_inner (t t' : W) : ⟪t, t'⟫_ℂ = ⟪φ t', φ t⟫_ℂ := rfl

local notation "Graph" => complexFibreIntegratedAdjointGraph C σ hSmooth L P A H
local notation "Dstar" => complexFibreIntegratedAdjointGraphDerivative C σ hSmooth L P A H

local instance deligneSerreActualGraphModule : Module ℂ Graph := Submodule.module Graph
local instance deligneSerreActualHarmonicModule :
    Module ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.module (LinearMap.ker (Dstar).toLinearMap)
local instance deligneSerreActualGraphInnerProductSpace : InnerProductSpace ℂ Graph :=
  Submodule.innerProductSpace Graph
local instance deligneSerreActualHarmonicInnerProductSpace :
    InnerProductSpace ℂ (LinearMap.ker (Dstar).toLinearMap) :=
  Submodule.innerProductSpace (LinearMap.ker (Dstar).toLinearMap)

/-- The metric of `W` is the actual L² metric of `H⁰(V')` with fibre metric `H⁻¹`. -/
theorem complementaryL2_inner_eq (t t' : W) :
    ⟪t, t'⟫_ℂ = complementaryL2Pairing C σ hSmooth L P H
      ((ComplementaryL2.toComp C σ hSmooth L P A H) t)
      ((ComplementaryL2.toComp C σ hSmooth L P A H) t') :=
  inner_complementaryEquiv_symm C σ hSmooth L P A H t t'

instance : FiniteDimensional ℂ W :=
  complexFibreComplementaryHolomorphic_finiteDimensional C σ hSmooth L P A H

/-- The degree-one Serre pairing normalized by the wedge factor: `(2i)⁻¹ ∫ α ∧ t`. -/
def serreOneNormalized : H1 →ₗ[ℂ] W →ₗ[ℂ] ℂ :=
  (2 * Complex.I)⁻¹ • complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H

theorem serreOneNormalized_apply (u : H1) (t : W) :
    serreOneNormalized C σ hSmooth L P A H u t = ⟪φ t, u⟫_ℂ := by
  change (2 * Complex.I)⁻¹ * complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t
    = _
  rw [complexFibreIntegratedAnalyticSerrePairing_apply, ← mul_assoc,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_mul]
  rfl

/-- In Deligne's normalization: `(1/2πi)·S = (1/π)·serreOneNormalized`. -/
theorem deligne_serre_eq_normalized (u : H1) (t : W) :
    (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        complexFibreIntegratedAnalyticSerrePairing C σ hSmooth L P A H u t =
      (1 / (Real.pi : ℂ)) * serreOneNormalized C σ hSmooth L P A H u t := by
  rw [serreOneNormalized_apply, deligne_serrePairing_eq_inner]
  rfl

/-- **Degree-one Hermitian Serre pairing (actual).** -/
theorem serreOneNormalized_isHermitian :
    IsHermitianSerrePairing (serreOneNormalized C σ hSmooth L P A H) (φ) where
  pairing u t := serreOneNormalized_apply C σ hSmooth L P A H u t
  isometry _ _ := rfl

/-- The normalized pairing is perfect (from the proved perfectness of the analytic pairing). -/
theorem serreOneNormalized_isPerfPair :
    (serreOneNormalized C σ hSmooth L P A H).IsPerfPair := by
  have hinj : Function.Injective (serreOneNormalized C σ hSmooth L P A H) := by
    intro u u' h
    apply ext_inner_left ℂ
    intro x
    obtain ⟨t, rfl⟩ := (φ).surjective x
    rw [← serreOneNormalized_apply, ← serreOneNormalized_apply, h]
  have hdim : Module.finrank ℂ H1 = Module.finrank ℂ (Module.Dual ℂ W) := by
    rw [Subspace.dual_finrank_eq]
    exact (complexFibreComplementaryHolomorphic_finrank_eq_h1 C σ hSmooth L P A H).symm
  exact LinearMap.IsPerfPair.of_bijective _
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

end ArithCoh.Jorgenson.DeligneSerre
