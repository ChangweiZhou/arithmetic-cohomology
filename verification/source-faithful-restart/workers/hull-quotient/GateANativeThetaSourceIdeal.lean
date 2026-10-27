import Iut.SourceFaithful.Algebra.ContractingIdealKernel
import GateANativeThetaSourceCoefficientMap

/-!
UNVERIFIED DRAFT. The ACTUAL source ideal after the derived coefficient map.
Its image is finitely generated in the nondiscrete valuation ring, hence
principal and contained in its maximal ideal. No false containment in a fixed
p-ideal and no adic completeness of the Cp maximal ideal is assumed.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaSourceIdeal
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualLocalFieldRealization
open GateASourceConstants GateANativeThetaCompletedIntegers
open GateANativeThetaSourceNormBall GateANativeThetaSourceIntegerMap
open GateANativeThetaSourceCoefficientMap
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]
local instance completionPadicAlgebra : Algebra ℚ_[prime] (Iut.completionAt D.Kt w) :=
  padicAlgebra (Fact.out : residueChar w = (prime : ℕ))
local instance completionFinite : FiniteDimensional ℚ_[prime] (Iut.completionAt D.Kt w) :=
  finite_padicAlgebra (Fact.out : residueChar w = (prime : ℕ))

/-- Fix the genuine valuation-integer local instance explicitly, avoiding recursive
search through the independent norm presentations of the completed field. -/
local instance completedLocal : IsLocalRing (CompletedIntegers prime) :=
  ValuationSubring.isLocalRing (A := (NormedField.valuation (K := ℂ_[prime])).valuationSubring)

/-- Strict contraction follows from UNIT BALL comparison applied to the inverse. -/
theorem nativeBase_norm_lt (x : Iut.completionAt D.Kt w) (hx : ‖x‖ < 1) :
    ‖completionEmbedding prime w x‖ < 1 := by
  by_cases hz : x = 0
  · simp [hz]
  by_contra! h
  have hi : ‖completionEmbedding prime w (x⁻¹)‖ ≤ 1 := by
    rw [map_inv₀, norm_inv]
    exact inv_le_one_of_one_le₀ h
  have his : PadicField.nrm prime (Iut.completionAt D.Kt w) (x⁻¹) ≤ 1 := by
    simpa only [completionEmbedding_norm, PadicField.nrm_apply] using hi
  have ho := (original_unitBall (Fact.out : residueChar w = (prime : ℕ)) (x⁻¹)).mpr his
  rw [norm_inv] at ho
  have hgt : 1 < ‖x‖⁻¹ := (one_lt_inv₀ (norm_pos_iff.mpr hz)).mpr hx
  linarith

/-- The concrete original integer map is local for the genuine valuations. -/
theorem originalMaximal_map_le :
    (maximalIdeal D w).map (originalIntegerMap D w prime) ≤
      IsLocalRing.maximalIdeal (CompletedIntegers prime) := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  have hv : (Valued.v : Valuation (Iut.completionAt D.Kt w)
      (WithZero (Multiplicative ℤ))) a < 1 :=
    (Valuation.mem_maximalIdeal_iff (K := Iut.completionAt D.Kt w)
      (v := (Valued.v : Valuation (Iut.completionAt D.Kt w)
        (WithZero (Multiplicative ℤ))))).mp ha
  have hn : ‖(a : Iut.completionAt D.Kt w)‖ < 1 :=
    (Valued.toNormedField.norm_lt_one_iff (Γ₀ := WithZero (Multiplicative ℤ))).mpr hv
  apply (Valuation.mem_maximalIdeal_iff (K := ℂ_[prime])
    (v := NormedField.valuation (K := ℂ_[prime]))).mpr
  change ‖(originalIntegerMap D w prime a : ℂ_[prime])‖₊ < 1
  apply NNReal.coe_lt_coe.mp
  rw [originalIntegerMap_val]
  change ‖((completionEmbedding prime w (a : Iut.completionAt D.Kt w)) : ℂ_[prime])‖ < 1
  rw [PadicComplex.norm_extends]
  exact nativeBase_norm_lt D w prime _ hn

variable (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

theorem coefficientMap_base (N : ℕ+) (a : Integers D w) :
    coefficientMap D w prime htwo hw N
        (algebraMap (Integers D w) (SourceIntegers D w htwo hw N) a) =
      originalIntegerMap D w prime a := by
  apply Subtype.ext
  rw [coefficientMap_val, val_algebraMap]
  exact congrArg (fun f : Integers D w →+* ℂ_[prime] => f a)
    (coefficient_base_square D w prime).symm

/-- This is exactly the image of actualTower.I N, with no ideal substituted. -/
def imageIdeal (N : ℕ+) : Ideal (CompletedIntegers prime) :=
  (radIdeal (maximalIdeal D w) (SourceField D w htwo hw N)).map
    (coefficientMap D w prime htwo hw N)

theorem imageIdeal_fg (N : ℕ+) : (imageIdeal D w prime htwo hw N).FG :=
  (radIdeal (maximalIdeal D w) (SourceField D w htwo hw N)).fg_of_isNoetherianRing.map _

theorem imageIdeal_principal (N : ℕ+) : (imageIdeal D w prime htwo hw N).IsPrincipal :=
  IsBezout.isPrincipal_of_FG _ (imageIdeal_fg D w prime htwo hw N)

/-- All image generators are strictly contracting; radicality is used honestly. -/
theorem imageIdeal_le_maximal (N : ℕ+) :
    imageIdeal D w prime htwo hw N ≤ IsLocalRing.maximalIdeal (CompletedIntegers prime) := by
  unfold imageIdeal radIdeal
  refine (Ideal.map_radical_le _).trans ?_
  apply (IsLocalRing.maximalIdeal.isMaximal (CompletedIntegers prime)).isPrime.radical_le_iff.mpr
  rw [Ideal.map_map]
  have hc : (coefficientMap D w prime htwo hw N).comp
      (algebraMap (Integers D w) (SourceIntegers D w htwo hw N)) =
      originalIntegerMap D w prime := RingHom.ext (coefficientMap_base D w prime htwo hw N)
  rw [hc]
  exact originalMaximal_map_le D w prime

/-- A genuine original uniformizer has nonzero image in the actual image ideal. -/
theorem imageIdeal_ne_bot (N : ℕ+) : imageIdeal D w prime htwo hw N ≠ ⊥ := by
  have hc : (coefficientMap D w prime htwo hw N).comp
      (algebraMap (Integers D w) (SourceIntegers D w htwo hw N)) =
      originalIntegerMap D w prime := RingHom.ext (coefficientMap_base D w prime htwo hw N)
  have hle : (maximalIdeal D w).map (originalIntegerMap D w prime) ≤
      imageIdeal D w prime htwo hw N := by
    unfold imageIdeal radIdeal
    calc
      _ = ((maximalIdeal D w).map
          (algebraMap (Integers D w) (SourceIntegers D w htwo hw N))).map
          (coefficientMap D w prime htwo hw N) := by rw [Ideal.map_map, hc]
      _ ≤ _ := Ideal.map_mono Ideal.le_radical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Integers D w)
  have hπm : π ∈ maximalIdeal D w := hπ.not_isUnit
  have hm := hle (Ideal.mem_map_of_mem (originalIntegerMap D w prime) hπm)
  intro hzero
  rw [hzero, Ideal.mem_bot] at hm
  have hv := congrArg (fun a : CompletedIntegers prime => (a : ℂ_[prime])) hm
  have hh : originalIntegerHom D w prime π = 0 := by
    simpa only [originalIntegerMap_val, ZeroMemClass.coe_zero] using hv
  have hinj : Function.Injective (originalIntegerHom D w prime) :=
    (algebraMap (PadicAlgCl prime) ℂ_[prime]).injective.comp
      ((completionEmbedding prime w).injective.comp
        (fun a b hab => Subtype.ext hab))
  exact hπ.ne_zero (hinj (hh.trans (map_zero _).symm))

/-- Only an ideal generator is selected; the coherent source roots are unchanged. -/
def imageGenerator (N : ℕ+) : CompletedIntegers prime :=
  letI := imageIdeal_principal D w prime htwo hw N
  Submodule.IsPrincipal.generator (imageIdeal D w prime htwo hw N)

theorem imageGenerator_span (N : ℕ+) :
    Ideal.span {imageGenerator D w prime htwo hw N} = imageIdeal D w prime htwo hw N := by
  letI := imageIdeal_principal D w prime htwo hw N
  exact Ideal.span_singleton_generator _

theorem imageGenerator_norm (N : ℕ+) :
    0 < ‖imageGenerator D w prime htwo hw N‖ ∧
      ‖imageGenerator D w prime htwo hw N‖ < 1 := by
  have hne : imageGenerator D w prime htwo hw N ≠ 0 := by
    intro hz
    apply imageIdeal_ne_bot D w prime htwo hw N
    rw [← imageGenerator_span, hz]
    simp
  have hm : imageGenerator D w prime htwo hw N ∈ imageIdeal D w prime htwo hw N := by
    rw [← imageGenerator_span]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hv := (Valuation.mem_maximalIdeal_iff (K := ℂ_[prime])
    (v := NormedField.valuation (K := ℂ_[prime]))).mp
      (imageIdeal_le_maximal D w prime htwo hw N hm)
  refine ⟨norm_pos_iff.mpr hne, ?_⟩
  exact NNReal.coe_lt_coe.mpr hv

/-- Actual target adic completeness, derived for the exact source image ideal. -/
theorem imageIdeal_adicComplete (N : ℕ+) :
    IsAdicComplete (imageIdeal D w prime htwo hw N) (CompletedIntegers prime) := by
  obtain ⟨hpos, hlt⟩ := imageGenerator_norm D w prime htwo hw N
  rw [← imageGenerator_span]
  exact GateAKernels.Task4.padic_isAdicComplete_span_singleton prime _
    (norm_pos_iff.mp hpos) hlt

end Iut.SourceFaithful.GateANativeThetaSourceIdeal
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.nativeBase_norm_lt
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.originalMaximal_map_le
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.coefficientMap_base
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageIdeal
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageIdeal_fg
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageIdeal_principal
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageIdeal_le_maximal

#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageIdeal_ne_bot
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageGenerator
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageGenerator_span
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageGenerator_norm
#print axioms Iut.SourceFaithful.GateANativeThetaSourceIdeal.imageIdeal_adicComplete
