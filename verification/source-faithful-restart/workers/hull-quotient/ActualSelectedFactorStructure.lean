import ActualTensorIntegralLattice
import Mathlib

/-!
# The selected holomorphic factor acts on the actual tensor packet

III Remark3.9.5(vii)(Ob2)-(Ob3) forms vector-bundle determinants relative to a
selected alpha (usually0) holomorphic field, not merely absolute Q_p determinants.
Here that field is the ACTUAL completion of the selected tensor factor. Its
embedding is the existing native inclusion, and the Q_p scalar tower is proved.
The native integral lattice is made a module over the actual integral closure
of Z_p in this selected field, with scalar stability proved by integrality.
This does not construct its global Frobenioid/localization bundle.
-/

universe u
namespace Iut.SourceFaithful.ActualSelectedFactorStructure

open NumberField Module
open Iut.LocalConstruct
open scoped Pointwise nonZeroDivisors

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable (p : Nat.Primes) (c : ι → Place K) (j0 : ι)

abbrev SelectedField := completionAt K (finPart K (c j0))
abbrev Packet := Tensor K (.finite p) c

/-- The actual selected completion embeds via its tensor-factor map. -/
noncomputable def selectedEmbedding : SelectedField c j0 →+* Packet p c :=
  (inclFactor p c j0).toRingHom.comp (factorMk p (c j0))

noncomputable def selectedAlgebra : Algebra (SelectedField c j0) (Packet p c) :=
  (selectedEmbedding p c j0).toAlgebra

variable [h0 : Fact (IsOver K p (c j0))]
include h0

noncomputable local instance selectedPadicAlgebra : Algebra ℚ_[p] (SelectedField c j0) :=
  padicAlgebra h0.out.residueChar_finPart

noncomputable local instance : Algebra (SelectedField c j0) (Packet p c) :=
  selectedAlgebra p c j0

/-- The chosen scalar structure respects the ORIGINAL Q_p scalar structure. -/
theorem selectedEmbedding_commutes (r : ℚ_[p]) :
    selectedEmbedding p c j0 (algebraMap ℚ_[p] (SelectedField c j0) r) =
      algebraMap ℚ_[p] (Packet p c) r := by
  change inclFactor p c j0 (factorMk p (c j0) (padicEmb h0.out.residueChar_finPart r)) = _
  rw [← algebraMap_factor_apply_of_isOver p (c j0) h0.out]
  exact (inclFactor p c j0).commutes r

local instance selectedScalarTower :
    IsScalarTower ℚ_[p] (SelectedField c j0) (Packet p c) :=
  IsScalarTower.of_algebraMap_eq (fun r => (selectedEmbedding_commutes p c j0 r).symm)

/-- Actual tensor packet finite-dimensionality over the selected holomorphic field. -/
theorem selected_finite : Module.Finite (SelectedField c j0) (Packet p c) :=
  Module.Finite.of_restrictScalars_finite ℚ_[p] (SelectedField c j0) (Packet p c)

/-- The selected-field multiplication determinant is now an actual defined norm. -/
noncomputable def relativeNorm (a : Packet p c) : SelectedField c j0 :=
  Algebra.norm (SelectedField c j0) a

theorem relativeNorm_eq_det (a : Packet p c) :
    relativeNorm p c j0 a =
      LinearMap.det (Algebra.lmul (SelectedField c j0) (Packet p c) a) := rfl

/-- Absolute determinant is obtained from the RELATIVE determinant by the native field norm. -/
theorem absoluteNorm_from_relative (a : Packet p c) :
    Algebra.norm ℚ_[p] (Algebra.norm (SelectedField c j0) a) = Algebra.norm ℚ_[p] a := by
  haveI := finite_padicAlgebra h0.out.residueChar_finPart
  haveI := selected_finite p c j0
  exact Algebra.norm_norm

noncomputable local instance selectedIntAlgebra : Algebra ℤ_[p] (SelectedField c j0) :=
  ((algebraMap ℚ_[p] (SelectedField c j0)).comp (algebraMap ℤ_[p] ℚ_[p])).toAlgebra

local instance selectedIntScalarTower :
    IsScalarTower ℤ_[p] ℚ_[p] (SelectedField c j0) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The actual integer ring of the selected local field. -/
noncomputable abbrev SelectedIntegers := integralClosure ℤ_[p] (SelectedField c j0)

/-- The selected embedding on the actual ring of integers lands in the packet maximal order. -/
noncomputable def selectedIntegerMap : SelectedIntegers p c j0 →+*
    integralClosure ℤ_[p] (Packet p c) where
  toFun r := ⟨selectedEmbedding p c j0 r.val,
    IsIntegral.map_of_comp_eq (RingHom.id ℤ_[p]) (selectedEmbedding p c j0)
      (RingHom.ext (fun s => by
        change algebraMap ℚ_[p] (Packet p c) (s : ℚ_[p]) =
          selectedEmbedding p c j0
            (algebraMap ℚ_[p] (SelectedField c j0) (s : ℚ_[p]))
        exact (selectedEmbedding_commutes p c j0 (s : ℚ_[p])).symm)) r.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' r s := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' r s := Subtype.ext (map_add _ _ _)


/-- Ring-of-integers scalars act through the SAME selected holomorphic embedding. -/
noncomputable def selectedIntegerEmbedding : SelectedIntegers p c j0 →+* Packet p c :=
  (integralClosure ℤ_[p] (Packet p c)).val.toRingHom.comp (selectedIntegerMap p c j0)

noncomputable def selectedIntegerAlgebra : Algebra (SelectedIntegers p c j0) (Packet p c) :=
  (selectedIntegerEmbedding p c j0).toAlgebra

noncomputable local instance : Algebra (SelectedIntegers p c j0) (Packet p c) :=
  selectedIntegerAlgebra p c j0

local instance nativeFieldTower :
    IsScalarTower (SelectedIntegers p c j0) (SelectedField c j0) (Packet p c) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- The selected-field maximal-order lattice carries its genuine integral scalar action. -/
noncomputable def nativeIntegralLattice : Submodule (SelectedIntegers p c j0) (Packet p c) where
  carrier := integral p c
  add_mem' := (integralClosure ℤ_[p] (Packet p c)).add_mem
  zero_mem' := (integralClosure ℤ_[p] (Packet p c)).zero_mem
  smul_mem' r x hx := by
    change selectedEmbedding p c j0 r.val * x ∈ integral p c
    exact mul_mem_integral p c (selectedIntegerMap p c j0 r).property hx

@[simp] theorem coe_nativeIntegralLattice :
    (nativeIntegralLattice p c j0 : Set (Packet p c)) = integral p c := rfl

/-- The same structure-sheaf ring is an algebra over the selected integer ring. -/
noncomputable def nativeOrderAlgebra :
    Algebra (SelectedIntegers p c j0) (integralClosure ℤ_[p] (Packet p c)) :=
  (selectedIntegerMap p c j0).toAlgebra

noncomputable local instance :
    Algebra (SelectedIntegers p c j0) (integralClosure ℤ_[p] (Packet p c)) :=
  nativeOrderAlgebra p c j0

local instance nativeOrderScalarTower :
    IsScalarTower ℤ_[p] (SelectedIntegers p c j0)
      (integralClosure ℤ_[p] (Packet p c)) :=
  IsScalarTower.of_algebraMap_eq (fun r => by
    apply Subtype.ext
    change algebraMap ℚ_[p] (Packet p c) (r : ℚ_[p]) =
      selectedEmbedding p c j0 (algebraMap ℚ_[p] (SelectedField c j0) (r : ℚ_[p]))
    exact (selectedEmbedding_commutes p c j0 (r : ℚ_[p])).symm)

/-- Finite generation over the selected local integer ring is DERIVED from the
actual finite Z_p maximal order, using the proved coherent scalar tower. -/
theorem nativeOrder_finite :
    Module.Finite (SelectedIntegers p c j0) (integralClosure ℤ_[p] (Packet p c)) := by
  haveI := finite_integralClosure p c
  exact Module.Finite.of_restrictScalars_finite ℤ_[p] (SelectedIntegers p c j0) _

/-- The genuine maximal-order ring and native integral lattice are the SAME module. -/
noncomputable def nativeOrderLinearEquiv :
    integralClosure ℤ_[p] (Packet p c) ≃ₗ[SelectedIntegers p c j0]
      nativeIntegralLattice p c j0 where
  toFun x := ⟨x.val, x.property⟩
  invFun x := ⟨x.val, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- No finite-generation field is assumed for the native integral lattice. -/
theorem nativeIntegralLattice_fg : (nativeIntegralLattice p c j0).FG := by
  haveI := nativeOrder_finite p c j0
  haveI : Module.Finite (SelectedIntegers p c j0) (nativeIntegralLattice p c j0) :=
    Module.Finite.of_surjective (nativeOrderLinearEquiv p c j0).toLinearMap
      (nativeOrderLinearEquiv p c j0).surjective
  have h := (Module.Finite.fg_top (R := SelectedIntegers p c j0)
    (M := nativeIntegralLattice p c j0)).map (nativeIntegralLattice p c j0).subtype
  simpa only [Submodule.map_subtype_top] using h

/-- The actual maximal order spans the packet over the selected holomorphic field. -/
theorem nativeIntegralLattice_spans :
    Submodule.span (SelectedField c j0)
      (nativeIntegralLattice p c j0 : Set (Packet p c)) = ⊤ := by
  apply Submodule.eq_top_iff'.2
  intro x
  obtain ⟨q, hq, hqx⟩ :=
    ActualTensorHullDeterminant.exists_nonzero_smul_mem_integral p c x
  have hm := (Submodule.span (SelectedField c j0)
      (nativeIntegralLattice p c j0 : Set (Packet p c))).smul_mem
    (algebraMap ℚ_[p] (SelectedField c j0) q⁻¹)
    (Submodule.subset_span (show q • x ∈ nativeIntegralLattice p c j0 from hqx))
  simpa only [IsScalarTower.algebraMap_smul, smul_smul, inv_mul_cancel₀ hq, one_smul] using hm

local instance nativeIntegralLattice_isLattice :
    Submodule.IsLattice (SelectedField c j0) (nativeIntegralLattice p c j0) :=
  ⟨nativeIntegralLattice_fg p c j0, nativeIntegralLattice_spans p c j0⟩

/-- Actual hull as a lattice over the selected holomorphic integer ring. -/
noncomputable def nativeHullLattice (a : Packet p c) :
    Submodule (SelectedIntegers p c j0) (Packet p c) :=
  (nativeIntegralLattice p c j0).map
    ((Algebra.lmul (SelectedField c j0) (Packet p c) a).restrictScalars
      (SelectedIntegers p c j0))

@[simp] theorem coe_nativeHullLattice (a : Packet p c) :
    (nativeHullLattice p c j0 a : Set (Packet p c)) = a • integral p c := by
  ext x
  change (∃ y ∈ nativeIntegralLattice p c j0, a * y = x) ↔ x ∈ a • integral p c
  rw [Set.mem_smul_set]
  rfl


/-- The selected field is the ACTUAL fraction field of its actual integer ring. -/
local instance selectedIntegers_fractionRing :
    IsFractionRing (SelectedIntegers p c j0) (SelectedField c j0) := by
  haveI := finite_padicAlgebra h0.out.residueChar_finPart
  exact integralClosure.isFractionRing_of_finite_extension ℚ_[p] (SelectedField c j0)

/-- The selected integer ring is a Dedekind domain; no invertibility assumption is added. -/
local instance selectedIntegers_dedekind : IsDedekindDomain (SelectedIntegers p c j0) := by
  haveI := finite_padicAlgebra h0.out.residueChar_finPart
  exact integralClosure.isDedekindDomain ℤ_[p] ℚ_[p] (SelectedField c j0)

/-- The actual hull is finite over the selected integer ring by its actual image construction. -/
theorem nativeHullLattice_fg (a : Packet p c) : (nativeHullLattice p c j0 a).FG :=
  (nativeIntegralLattice_fg p c j0).map _

section Determinant

variable {β : Type} [Fintype β] [DecidableEq β]
variable (b : Basis β (SelectedField c j0) (Packet p c))

/-- Determinants of ACTUAL tuples in the selected-field integral lattice. -/
noncomputable def nativeDeterminantValues
    (L : Submodule (SelectedIntegers p c j0) (Packet p c)) : Set (SelectedField c j0) :=
  Set.range (fun v : β → L => b.det (fun i => (v i).val))

/-- Genuine top determinant lattice over the selected local integer ring. -/
noncomputable def nativeDeterminantLattice
    (L : Submodule (SelectedIntegers p c j0) (Packet p c)) :
    Submodule (SelectedIntegers p c j0) (SelectedField c j0) :=
  Submodule.span (SelectedIntegers p c j0) (nativeDeterminantValues p c j0 b L)

noncomputable def nativeLineMul (x : SelectedField c j0) :
    SelectedField c j0 →ₗ[SelectedIntegers p c j0] SelectedField c j0 :=
  LinearMap.mul (SelectedIntegers p c j0) (SelectedField c j0) x

/-- This transformation law uses the SELECTED FIELD determinant, not its absolute norm. -/
theorem nativeDeterminantValues_map
    (L : Submodule (SelectedIntegers p c j0) (Packet p c))
    (f : Packet p c →ₗ[SelectedField c j0] Packet p c) :
    nativeDeterminantValues p c j0 b (L.map (f.restrictScalars (SelectedIntegers p c j0))) =
      (nativeLineMul p c j0 (LinearMap.det f)) '' nativeDeterminantValues p c j0 b L := by
  classical
  apply Set.Subset.antisymm
  · rintro d ⟨v, rfl⟩
    have hv : ∀ i, ∃ w ∈ L, f w = (v i).val := fun i => (v i).property
    choose w hw hfw using hv
    let v0 : β → L := fun i => ⟨w i, hw i⟩
    refine ⟨b.det (fun i => w i), ⟨v0, rfl⟩, ?_⟩
    have h := b.det_comp f (fun i => w i)
    have he : f ∘ (fun i => w i) = (fun i => (v i).val) := funext hfw
    rw [he] at h
    exact h.symm
  · rintro d ⟨_, ⟨v, rfl⟩, rfl⟩
    let v1 : β → L.map (f.restrictScalars (SelectedIntegers p c j0)) :=
      fun i => ⟨f (v i), ⟨v i, (v i).property, rfl⟩⟩
    refine ⟨v1, ?_⟩
    exact b.det_comp f (fun i => (v i).val)

/-- The determinant transformation law on actual local integer lattices. -/
theorem nativeDeterminantLattice_map
    (L : Submodule (SelectedIntegers p c j0) (Packet p c))
    (f : Packet p c →ₗ[SelectedField c j0] Packet p c) :
    nativeDeterminantLattice p c j0 b (L.map (f.restrictScalars (SelectedIntegers p c j0))) =
      (nativeDeterminantLattice p c j0 b L).map (nativeLineMul p c j0 (LinearMap.det f)) := by
  unfold nativeDeterminantLattice
  rw [nativeDeterminantValues_map, Submodule.map_span]

/-- Ob3's actual RELATIVE determinant formula, retaining the structure-sheaf line. -/
theorem relativeDeterminant_hull (a : Packet p c) :
    nativeDeterminantLattice p c j0 b (nativeHullLattice p c j0 a) =
      (nativeDeterminantLattice p c j0 b (nativeIntegralLattice p c j0)).map
        (nativeLineMul p c j0 (relativeNorm p c j0 a)) := by
  unfold nativeHullLattice relativeNorm
  rw [nativeDeterminantLattice_map, Algebra.norm_apply]

end Determinant


section FiniteDeterminant

variable {n : ℕ} (b : Basis (Fin n) (SelectedField c j0) (Packet p c))

/-- The alternating determinant on a REAL native lattice, viewed over its integer ring. -/
noncomputable def nativeAlternating
    (L : Submodule (SelectedIntegers p c j0) (Packet p c)) :
    AlternatingMap (SelectedIntegers p c j0) L (SelectedField c j0) (Fin n) :=
  ({ toMultilinearMap := b.det.toMultilinearMap.restrictScalars (SelectedIntegers p c j0)
     map_eq_zero_of_eq' := fun v i j hv hij => b.det.map_eq_zero_of_eq v hv hij } :
    AlternatingMap (SelectedIntegers p c j0) (Packet p c) (SelectedField c j0) (Fin n)).compLinearMap
      L.subtype

/-- Universal-property realization of the determinant lattice via the top exterior module. -/
noncomputable def nativeExteriorDeterminant
    (L : Submodule (SelectedIntegers p c j0) (Packet p c)) :
    (⋀[SelectedIntegers p c j0]^n L) →ₗ[SelectedIntegers p c j0] SelectedField c j0 :=
  exteriorPower.alternatingMapLinearEquiv (nativeAlternating p c j0 b L)

/-- The tuple-generated lattice is precisely the image of the ACTUAL exterior determinant. -/
theorem nativeDeterminantLattice_eq_range
    (L : Submodule (SelectedIntegers p c j0) (Packet p c)) :
    nativeDeterminantLattice p c j0 b L =
      LinearMap.range (nativeExteriorDeterminant p c j0 b L) := by
  rw [LinearMap.range_eq_map, ← exteriorPower.ιMulti_span (SelectedIntegers p c j0) n L,
    Submodule.map_span, ← Set.range_comp]
  unfold nativeDeterminantLattice nativeDeterminantValues nativeExteriorDeterminant
  simp only [Function.comp_def, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

/-- The determinant line is finite over the native integer ring because the actual
exterior power of a finite module is finite; this is not an assumed bound. -/
theorem nativeDeterminantLattice_fg
    (L : Submodule (SelectedIntegers p c j0) (Packet p c)) (hfg : L.FG) :
    (nativeDeterminantLattice p c j0 b L).FG := by
  haveI : Module.Finite (SelectedIntegers p c j0) L := Module.Finite.iff_fg.mpr hfg
  rw [nativeDeterminantLattice_eq_range, LinearMap.range_eq_map]
  exact Module.Finite.fg_top.map _

/-- The local determinant is a genuine fractional ideal in the selected field. -/
noncomputable def nativeDeterminantFractionalIdeal
    (L : Submodule (SelectedIntegers p c j0) (Packet p c)) (hfg : L.FG) :
    FractionalIdeal (SelectedIntegers p c j0)⁰ (SelectedField c j0) :=
  ⟨nativeDeterminantLattice p c j0 b L,
    FractionalIdeal.isFractional_of_fg (nativeDeterminantLattice_fg p c j0 b L hfg)⟩

/-- The actual structure-sheaf determinant line is nonzero. -/
theorem nativeIntegralDeterminant_ne_bot :
    nativeDeterminantLattice p c j0 b (nativeIntegralLattice p c j0) ≠ ⊥ := by
  classical
  have hex : ∀ i : Fin n, ∃ q : ℚ_[p], q ≠ 0 ∧ q • b i ∈ integral p c :=
    fun i => ActualTensorHullDeterminant.exists_nonzero_smul_mem_integral p c (b i)
  choose q hq hqb using hex
  let v : Fin n → nativeIntegralLattice p c j0 := fun i => ⟨q i • b i, hqb i⟩
  have hdet : b.det (fun i => (v i).val) = ∏ i, algebraMap ℚ_[p] (SelectedField c j0) (q i) := by
    have he : (fun i => (v i).val) =
        fun i => algebraMap ℚ_[p] (SelectedField c j0) (q i) • b i := by
      funext i
      exact (IsScalarTower.algebraMap_smul (SelectedField c j0) (q i) (b i)).symm
    rw [he, AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
  have hdet0 : b.det (fun i => (v i).val) ≠ 0 := by
    rw [hdet]
    exact Finset.prod_ne_zero_iff.2 (fun i _ => (map_ne_zero (algebraMap ℚ_[p] (SelectedField c j0))).2 (hq i))
  intro hbot
  have hm : b.det (fun i => (v i).val) ∈
      nativeDeterminantLattice p c j0 b (nativeIntegralLattice p c j0) :=
    Submodule.subset_span ⟨v, rfl⟩
  rw [hbot, Submodule.mem_bot] at hm
  exact hdet0 hm

/-- Actual local determinant fractional ideal of a holomorphic hull. -/
noncomputable def hullDeterminantIdeal (a : Packet p c) :
    FractionalIdeal (SelectedIntegers p c j0)⁰ (SelectedField c j0) :=
  nativeDeterminantFractionalIdeal p c j0 b (nativeHullLattice p c j0 a)
    (nativeHullLattice_fg p c j0 a)

/-- Actual local structure-sheaf determinant; it is not replaced by a chosen trivial generator. -/
noncomputable def structureDeterminantIdeal :
    FractionalIdeal (SelectedIntegers p c j0)⁰ (SelectedField c j0) :=
  nativeDeterminantFractionalIdeal p c j0 b (nativeIntegralLattice p c j0)
    (nativeIntegralLattice_fg p c j0)

/-- The native determinant relation as an equality of genuine fractional ideals. -/
theorem hullDeterminantIdeal_eq (a : Packet p c) :
    hullDeterminantIdeal p c j0 b a =
      FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ (relativeNorm p c j0 a) *
        structureDeterminantIdeal p c j0 b := by
  apply Subtype.ext
  change nativeDeterminantLattice p c j0 b (nativeHullLattice p c j0 a) =
    (FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ (relativeNorm p c j0 a) *
      structureDeterminantIdeal p c j0 b).val
  calc
    nativeDeterminantLattice p c j0 b (nativeHullLattice p c j0 a) =
        (nativeDeterminantLattice p c j0 b (nativeIntegralLattice p c j0)).map
          (nativeLineMul p c j0 (relativeNorm p c j0 a)) :=
      relativeDeterminant_hull p c j0 b a
    _ = Submodule.span (SelectedIntegers p c j0) {relativeNorm p c j0 a} *
        nativeDeterminantLattice p c j0 b (nativeIntegralLattice p c j0) := by
      ext x
      exact Submodule.mem_span_singleton_mul.symm
    _ = (FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ (relativeNorm p c j0 a) :
          Submodule (SelectedIntegers p c j0) (SelectedField c j0)) *
        (structureDeterminantIdeal p c j0 b :
          Submodule (SelectedIntegers p c j0) (SelectedField c j0)) := by
      rw [FractionalIdeal.coe_spanSingleton]
      rfl
    _ = (FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ (relativeNorm p c j0 a) *
        structureDeterminantIdeal p c j0 b).val :=
      (FractionalIdeal.coe_mul _ _).symm

/-- Nonzero structure determinant follows from actual full-span lattice data. -/
theorem structureDeterminantIdeal_ne_zero : structureDeterminantIdeal p c j0 b ≠ 0 := by
  apply FractionalIdeal.coeToSubmodule_ne_bot.mp
  exact nativeIntegralDeterminant_ne_bot p c j0 b

/-- The source-prescribed normalization is actual division by the structure-sheaf determinant. -/
noncomputable def normalizedDeterminantIdeal (a : Packet p c) :
    FractionalIdeal (SelectedIntegers p c j0)⁰ (SelectedField c j0) :=
  hullDeterminantIdeal p c j0 b a / structureDeterminantIdeal p c j0 b

/-- Ob3-1-2's local normalization is now proved on the ACTUAL relative determinant lines. -/
theorem normalizedDeterminantIdeal_eq (a : Packet p c) :
    normalizedDeterminantIdeal p c j0 b a =
      FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ (relativeNorm p c j0 a) := by
  unfold normalizedDeterminantIdeal
  rw [hullDeterminantIdeal_eq,
    mul_div_cancel_right₀ _ (structureDeterminantIdeal_ne_zero p c j0 b)]

end FiniteDeterminant


/-- A genuine M-th root-of-unity is a UNIT of the actual selected integer ring.
This constructs the unit automorphism that a power-root twist contributes. -/
noncomputable def torsionIntegerUnit (M : ℕ) (hM : 0 < M)
    (ζ : SelectedField c j0) (hζ : ζ ^ M = 1) : (SelectedIntegers p c j0)ˣ := by
  have hζ0 : ζ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (Nat.ne_of_gt hM)] at hζ
    exact zero_ne_one hζ
  have hi : IsIntegral ℤ_[p] ζ :=
    IsIntegral.of_pow hM (by rw [hζ]; exact isIntegral_one)
  have hi' : IsIntegral ℤ_[p] ζ⁻¹ :=
    IsIntegral.of_pow hM (by rw [inv_pow, hζ, inv_one]; exact isIntegral_one)
  exact ⟨⟨ζ, hi⟩, ⟨ζ⁻¹, hi'⟩,
    Subtype.ext (mul_inv_cancel₀ hζ0), Subtype.ext (inv_mul_cancel₀ hζ0)⟩

@[simp] theorem torsionIntegerUnit_val (M : ℕ) (hM : 0 < M)
    (ζ : SelectedField c j0) (hζ : ζ ^ M = 1) :
    ((torsionIntegerUnit p c j0 M hM ζ hζ).val : SelectedField c j0) = ζ := by
  unfold torsionIntegerUnit
  rfl

/-- Root-of-unity twists do not change the underlying fractional ideal.
Their constructed unit automorphisms remain present in cQ3's orbit category. -/
theorem principalIdeal_torsion_twist (M : ℕ) (hM : 0 < M)
    (ζ : SelectedField c j0) (hζ : ζ ^ M = 1) (x : SelectedField c j0) :
    FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ (ζ * x) =
      FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ x := by
  let u := torsionIntegerUnit p c j0 M hM ζ hζ
  have hu : (u.val : SelectedField c j0) = ζ := torsionIntegerUnit_val p c j0 M hM ζ hζ
  have hζideal : FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ ζ = 1 := by
    rw [← FractionalIdeal.spanSingleton_one]
    apply FractionalIdeal.spanSingleton_eq_spanSingleton.2
    refine ⟨u⁻¹, ?_⟩
    change (u.inv : SelectedField c j0) * ζ = 1
    rw [← hu]
    exact congrArg (fun z : SelectedIntegers p c j0 => (z : SelectedField c j0)) u.inv_val
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, hζideal, one_mul]

/-- Positive tensor powers of the ACTUAL normalized determinant retain the exponent exactly. -/
theorem normalizedDeterminantIdeal_tensorPower {n : ℕ}
    (b : Basis (Fin n) (SelectedField c j0) (Packet p c)) (a : Packet p c) (M : ℕ) :
    normalizedDeterminantIdeal p c j0 b a ^ M =
      FractionalIdeal.spanSingleton (SelectedIntegers p c j0)⁰ (relativeNorm p c j0 a ^ M) := by
  rw [normalizedDeterminantIdeal_eq, FractionalIdeal.spanSingleton_pow]

end Iut.SourceFaithful.ActualSelectedFactorStructure
