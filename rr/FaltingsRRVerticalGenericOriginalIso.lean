import FaltingsRRVerticalFiniteIndex
import FaltingsRRActualH0TorsionDirect
import RequestProject.Faltings.OriginalCohomologyMixedJacobian
import Mathlib.RingTheory.Localization.BaseChange

/-! The scalar extension of the ORIGINAL vertical cohomology arrow is bijective
because its actual kernel/cokernel are torsion. No complex comparison or
metric isometry is supplied. The finite row, including Q1, is retained. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean
open scoped Classical TensorProduct BigOperators Matrix nonZeroDivisors
local macro "verticalChiCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiMixed%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalActualMixedIndices
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalChiCoherent%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalCoherentCovolumes
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "S" => directVerticalOriginalRow C hregular hdim x v hx N hN


private abbrev verticalOriginalF (q : ℕ) :=
  (verticalChiIndex% verticalF) C hregular hdim x v hx N hN q

private abbrev verticalGenericF (q : ℕ) :=
  (verticalOriginalF C hregular hdim x v hx N hN q).baseChange K

private theorem verticalGenericF_surjective (q : ℕ) :
    Function.Surjective (verticalGenericF C hregular hdim x v hx N hN q) := by
  let f := verticalOriginalF C hregular hdim x v hx N hN q
  let g := (verticalChiIndex% verticalG) C hregular hdim x v hx N hN q
  let Q := (verticalChiIndex% verticalQ) C hregular hdim x v hx N hN q
  letI : Finite Q := (verticalChiIndex% vertical_Q_finite) C hregular hdim x v hx N hN q
  let n : 𝓞 K := Nat.card Q
  have hn : n ≠ 0 := by
    change (Nat.card Q : 𝓞 K) ≠ 0
    exact_mod_cast (Nat.card_pos.ne' : Nat.card Q ≠ 0)
  let ηA := TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) N q) 1
  let ηB := TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) M q) 1
  intro y
  obtain ⟨⟨b,s⟩, (hs : s • y = ηB b)⟩ := IsLocalizedModule.surj (𝓞 K)⁰ ηB y
  have hz : g (n • b) = 0 := by
    rw [map_smul]
    change (Nat.card Q : 𝓞 K) • g b = 0
    rw [Nat.cast_smul_eq_nsmul, card_nsmul_eq_zero']
  obtain ⟨a, ha⟩ := ((verticalChiIndex% vertical_fg_exact)
    C hregular hdim x v hx N hN q (n • b)).mp hz
  have hmul : f.baseChange K (ηA a) = (algebraMap (𝓞 K) K (n * (s : 𝓞 K))) • y := by
    change f.baseChange K ((1 : K) ⊗ₜ[𝓞 K] a) = _
    rw [LinearMap.baseChange_tmul]
    change ηB (f a) = _
    rw [ha, map_smul, ← hs]
    simp only [Submonoid.smul_def, ← mul_smul]
    rfl
  have hns : algebraMap (𝓞 K) K (n * (s : 𝓞 K)) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hn (nonZeroDivisors.coe_ne_zero s)))
  refine ⟨(algebraMap (𝓞 K) K (n * (s : 𝓞 K)))⁻¹ • ηA a, ?_⟩
  change f.baseChange K _ = y
  rw [map_smul, hmul, smul_smul, inv_mul_cancel₀ hns, one_smul]

private theorem verticalGenericF_injective (q : Fin 2) :
    Function.Injective (verticalGenericF C hregular hdim x v hx N hN q) := by
  let f := verticalOriginalF C hregular hdim x v hx N hN q
  let ηA := TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) N q) 1
  let ηB := TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) M q) 1
  apply IsLocalizedModule.injective_of_map_zero (𝓞 K)⁰ ηA
    (g := (f.baseChange K).restrictScalars (𝓞 K))
  intro a ha
  have hf : ηB (f a) = 0 := by
    simpa only [ηA, ηB, LinearMap.restrictScalars_apply, LinearMap.baseChange_tmul] using ha
  obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_zero_iff (𝓞 K)⁰ ηB).mp hf
  have htor : a ∈ Submodule.torsion (𝓞 K) (HR (baseHom C.f) N q) := by
    fin_cases q
    · apply (Submodule.mem_torsion_iff _).mpr
      refine ⟨r, ?_⟩
      apply (verticalChiIndex% vertical_f0_injective) C hregular hdim x v hx N hN
      change f ((r : 𝓞 K) • a) = f 0
      rw [map_smul, map_zero]
      exact hr
    · apply ((verticalChiIndex% vertical_torsion_preimage)
        C hregular hdim x v hx N hN a).mp
      exact (Submodule.mem_torsion_iff _).mpr ⟨r, hr⟩
  exact (IsLocalizedModule.eq_zero_iff (𝓞 K)⁰ ηA).mpr
    ((Submodule.mem_torsion_iff _).mp htor)

private def verticalOriginalGenericIso (q : Fin 2) :
    (K ⊗[𝓞 K] HR (baseHom C.f) N q) ≃ₗ[K]
      (K ⊗[𝓞 K] HR (baseHom C.f) M q) :=
  LinearEquiv.ofBijective (verticalGenericF C hregular hdim x v hx N hN q)
    ⟨verticalGenericF_injective C hregular hdim x v hx N hN q,
      verticalGenericF_surjective C hregular hdim x v hx N hN q⟩

private theorem verticalOriginalGenericRank (q : Fin 2) :
    originalHRRank C N q = originalHRRank C M q :=
  (verticalOriginalGenericIso C hregular hdim x v hx N hN q).finrank_eq

#print axioms verticalGenericF_surjective
#print axioms verticalGenericF_injective
#print axioms verticalOriginalGenericIso
#print axioms verticalOriginalGenericRank
end ArithCoh.Faltings.RiemannRochConstruction
