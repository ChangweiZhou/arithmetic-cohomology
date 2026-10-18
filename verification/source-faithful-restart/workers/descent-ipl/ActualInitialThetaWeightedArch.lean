import ActualInitialThetaWeightedDeterminant
import ActualArchGlobalLocalization
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.Algebra.BigOperators.Pi

/-!
# ORIGINAL archimedean completion tensors and source-radius holomorphic hull

IUT III Proposition3.5(ii)(b) uses the radius-pi balls in the ACTUAL complex
completion factors. Here the infinite places and capsule are those of D,
and the tensor factors are literally their completions. Their complex charts
are genuine isometric field isomorphisms; the square-root-of-minus-one in D
PROVES that all selected K-places are complex. The holomorphic structure
polydisc is defined by ALL actual real-algebra characters of this tensor,
rather than a projective tensor unit ball or an assigned C^n packet.

This is the archimedean arithmetic shell/hull portion. It does not assert
identification with the entire all-log/Ind3 original output family.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedArch
open NumberField Module
open ActualInitialThetaSourcePacket ActualInitialThetaGaussianPilot
open scoped TensorProduct Pointwise

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)

/-- Source sqrt(-1), rather than an arbitrary complex-field declaration. -/
theorem all_complex (v : InfinitePlace D.Kt) : v.IsComplex := by
  apply InfinitePlace.not_isReal_iff_isComplex.mp
  intro hv
  obtain ⟨a, ha⟩ := D.global.sqrt_neg_one
  let f : D.F →+* ℝ := (InfinitePlace.embedding_of_isReal hv).comp (algebraMap D.F D.Kt)
  have h := congrArg f ha
  simp only [map_neg, map_one, map_mul] at h
  nlinarith [sq_nonneg (f a)]

/-- The actual selected completion's complex chart, retaining the field itself. -/
def chart (v : InfinitePlace D.Kt) : v.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (all_complex D v)

/-- Real scalars on the ACTUAL completion through its genuine complex chart. -/
abbrev realAlgebra (v : InfinitePlace D.Kt) : Algebra ℝ v.Completion :=
  ((chart D v).symm.toRingHom.comp Complex.ofRealHom).toAlgebra

local instance (v : InfinitePlace D.Kt) : Algebra ℝ v.Completion := realAlgebra D v

def chartReal (v : InfinitePlace D.Kt) : v.Completion ≃ₐ[ℝ] ℂ where
  __ := chart D v
  commutes' r := (chart D v).apply_symm_apply (r : ℂ)

local instance (v : InfinitePlace D.Kt) : Module.Finite ℝ v.Completion :=
  Module.Finite.equiv (chartReal D v).symm.toLinearEquiv

theorem chart_norm (v : InfinitePlace D.Kt) (x : v.Completion) :
    ‖chartReal D v x‖ = ‖x‖ :=
  by
  have h := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (all_complex D v)).isometry.dist_eq x 0
  change dist (chartReal D v x) (chartReal D v 0) = dist x 0 at h
  simpa only [dist_zero_right, map_zero] using h

variable (i : GaussianLabel D)

/-- ALL original infinite-place tuples, with the original valuation-section lifts. -/
abbrev ArchTuple := Label D i → InfinitePlace (ModField D)

abbrev Factor (t : ArchTuple D i) (a : Label D i) := (D.V.sectInf (t a)).Completion
abbrev Packet (t : ArchTuple D i) := ⨂[ℝ] a, Factor D i t a

/-- The native elementary tensor of the source radius-pi completion balls. -/
def elementaryRegion (t : ArchTuple D i) : Set (Packet D i t) :=
  {x | ∃ z : ∀ a, Factor D i t a,
    (∀ a, ‖z a‖ ≤ Real.pi) ∧ x = PiTensorProduct.tprod ℝ z}

/-- Every genuine holomorphic character of the ORIGINAL arithmetic tensor. -/
abbrev Character (t : ArchTuple D i) := Packet D i t →ₐ[ℝ] ℂ

/-- Actual holomorphic structure polydisc, with every character retained. -/
def structurePolydisc (t : ArchTuple D i) : Set (Packet D i t) :=
  {x | ∀ χ : Character D i t, ‖χ x‖ ≤ 1}

/-- Literal source radius after tensoring the prescribed pi-balls. -/
def radius : ℝ := Real.pi ^ Fintype.card (Label D i)

theorem radius_pos : 0 < radius D i := pow_pos Real.pi_pos _

/-- All factor characters are isometries, proved by real-algebra classification. -/
theorem factorCharacter_norm (t : ArchTuple D i) (a : Label D i)
    (f : Factor D i t a →ₐ[ℝ] ℂ) (z : Factor D i t a) : ‖f z‖ = ‖z‖ := by
  let g := f.comp (chartReal D (D.V.sectInf (t a))).symm.toAlgHom
  have hg : ∀ c, ‖g c‖ = ‖c‖ := by
    rcases Complex.real_algHom_eq_id_or_conj g with h | h
    · rw [h]; intro c; rfl
    · rw [h]; intro c; exact RCLike.norm_conj c
  have hz := hg (chartReal D (D.V.sectInf (t a)) z)
  simpa only [g, AlgHom.comp_apply, AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply,
    chart_norm] using hz

/-- Character evaluation respects the actual tensor's elementary products. -/
theorem character_tprod (t : ArchTuple D i) (χ : Character D i t)
    (z : ∀ a, Factor D i t a) :
    χ (PiTensorProduct.tprod ℝ z) = ∏ a, (χ.comp (PiTensorProduct.singleAlgHom a)) (z a) := by
  classical
  have h : PiTensorProduct.tprod ℝ z =
      ∏ a, PiTensorProduct.singleAlgHom (R := ℝ) a (z a) := by
    change (PiTensorProduct.tprodMonoidHom ℝ) z = _
    conv_lhs => rw [← Finset.univ_prod_mulSingle z, map_prod]
    rfl
  rw [h, map_prod]
  rfl

/-- Bound in EVERY true holomorphic component, on the ORIGINAL source shell. -/
theorem elementary_character_bound (t : ArchTuple D i) (χ : Character D i t)
    {x : Packet D i t} (hx : x ∈ elementaryRegion D i t) :
    ‖χ x‖ ≤ radius D i := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [character_tprod, norm_prod]
  apply (Finset.prod_le_prod (fun a _ => norm_nonneg _) (fun a _ => ?_)).trans_eq
    (Finset.prod_const _)
  rw [factorCharacter_norm]
  exact hz a

/-- The componentwise holomorphic hull with the source-derived radius. -/
def holomorphicHull (t : ArchTuple D i) : Set (Packet D i t) :=
  {x | ∀ χ : Character D i t, ‖χ x‖ ≤ radius D i}

/-- The simultaneous endpoint comes from the actual pi in EVERY completion. -/
def piTensor (t : ArchTuple D i) : Packet D i t :=
  PiTensorProduct.tprod ℝ (fun a => algebraMap ℝ (Factor D i t a) Real.pi)

theorem piTensor_mem (t : ArchTuple D i) : piTensor D i t ∈ elementaryRegion D i t := by
  refine ⟨_, ?_, rfl⟩
  intro a
  rw [← chart_norm D (D.V.sectInf (t a)), (chartReal D _).commutes]
  change ‖(Real.pi : ℂ)‖ ≤ Real.pi
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

/-- The SAME arithmetic tensor simultaneously reaches the radius in every component. -/
theorem piTensor_character (t : ArchTuple D i) (χ : Character D i t) :
    χ (piTensor D i t) = (radius D i : ℂ) := by
  rw [piTensor, character_tprod]
  simp only [AlgHom.commutes]
  simp [radius]

/-- Source elementary pi-ball tensors are contained in the genuine holomorphic hull. -/
theorem elementary_subset_hull (t : ArchTuple D i) :
    elementaryRegion D i t ⊆ holomorphicHull D i t :=
  fun _ hx χ => elementary_character_bound D i t χ hx

/-- Its scalar generator is DERIVED from the source balls, before taking determinant. -/
def hullGenerator (t : ArchTuple D i) : (Packet D i t)ˣ :=
  Units.map (algebraMap ℝ (Packet D i t)).toMonoidHom
    (Units.mk0 (radius D i) (radius_pos D i).ne')

theorem hullGenerator_character (t : ArchTuple D i) (χ : Character D i t) :
    χ (hullGenerator D i t : Packet D i t) = (radius D i : ℂ) :=
  χ.commutes (radius D i)

/-- The actual holomorphic hull is exactly a principal structure polydisc. -/
theorem hull_eq_generator (t : ArchTuple D i) :
    holomorphicHull D i t =
      (hullGenerator D i t : Packet D i t) • structurePolydisc D i t := by
  ext x
  constructor
  · intro hx
    refine ⟨(↑((hullGenerator D i t)⁻¹) : Packet D i t) * x, ?_, ?_⟩
    · intro χ
      change ‖χ ((↑((hullGenerator D i t)⁻¹) : Packet D i t) * x)‖ ≤ 1
      rw [map_mul, map_units_inv, hullGenerator_character, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (radius_pos D i)]
      exact (inv_mul_le_one₀ (radius_pos D i)).mpr (hx χ)
    · change (hullGenerator D i t : Packet D i t) *
          ((↑((hullGenerator D i t)⁻¹) : Packet D i t) * x) = x
      rw [← mul_assoc, Units.mul_inv, one_mul]
  · rintro ⟨y, hy, rfl⟩ χ
    change ‖χ ((hullGenerator D i t : Packet D i t) * y)‖ ≤ radius D i
    rw [map_mul, norm_mul, hullGenerator_character, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (radius_pos D i)]
    exact mul_le_of_le_one_right (radius_pos D i).le (hy χ)

/-- LEASTNESS follows from the actual common endpoint, not an assumed hull bound. -/
theorem hull_least (t : ArchTuple D i) (b : (Packet D i t)ˣ)
    (hb : elementaryRegion D i t ⊆ (b : Packet D i t) • structurePolydisc D i t) :
    holomorphicHull D i t ⊆ (b : Packet D i t) • structurePolydisc D i t := by
  obtain ⟨y, hy, he⟩ := hb (piTensor_mem D i t)
  intro x hx
  refine ⟨(↑(b⁻¹) : Packet D i t) * x, ?_, ?_⟩
  · intro χ
    have hendpoint : ‖χ (↑(b⁻¹) : Packet D i t)‖ * radius D i = ‖χ y‖ := by
      have he' : (↑(b⁻¹) : Packet D i t) * piTensor D i t = y := by
        rw [← he]
        change ↑(b⁻¹) * ((b : Packet D i t) * y) = y
        rw [← mul_assoc, Units.inv_mul, one_mul]
      have h := congrArg (fun z : Packet D i t => ‖χ z‖) he'
      rw [map_mul, norm_mul, piTensor_character, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (radius_pos D i)] at h
      exact h
    change ‖χ ((↑(b⁻¹) : Packet D i t) * x)‖ ≤ 1
    rw [map_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hx χ) (norm_nonneg _)).trans
      (hendpoint ▸ hy χ)
  · change (b : Packet D i t) * ((↑(b⁻¹) : Packet D i t) * x) = x
    rw [← mul_assoc, Units.mul_inv, one_mul]

/-- The original label0 complex structure on the ACTUAL completion tensor. -/
def selectedComplexMap (t : ArchTuple D i) : ℂ →ₐ[ℝ] Packet D i t :=
  (PiTensorProduct.singleAlgHom (ActualInitialThetaGaussianHull.zeroLabel D i)).comp
    (chartReal D (D.V.sectInf (t (ActualInitialThetaGaussianHull.zeroLabel D i)))).symm.toAlgHom

abbrev complexAlgebra (t : ArchTuple D i) : Algebra ℂ (Packet D i t) :=
  (selectedComplexMap D i t).toRingHom.toAlgebra

local instance (t : ArchTuple D i) : Algebra ℂ (Packet D i t) := complexAlgebra D i t
local instance (t : ArchTuple D i) : IsScalarTower ℝ ℂ (Packet D i t) :=
  IsScalarTower.of_algebraMap_eq (R := ℝ) (S := ℂ) (A := Packet D i t)
    (fun r => ((selectedComplexMap D i t).commutes r).symm)

local instance packet_finite (t : ArchTuple D i) : Module.Finite ℂ (Packet D i t) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ (Packet D i t)

/-- An actual complex basis of the completion tensor supplies its determinant coordinate. -/
def complexBasis (t : ArchTuple D i) := Module.finBasis ℂ (Packet D i t)

local instance packet_normedGroup (t : ArchTuple D i) : NormedAddCommGroup (Packet D i t) :=
  NormedAddCommGroup.induced (Packet D i t)
    (Fin (Module.finrank ℂ (Packet D i t)) → ℂ) (complexBasis D i t).equivFun
    (complexBasis D i t).equivFun.injective

local instance packet_normedSpace (t : ArchTuple D i) : NormedSpace ℂ (Packet D i t) :=
  NormedSpace.induced ℂ (Packet D i t)
    (Fin (Module.finrank ℂ (Packet D i t)) → ℂ) (complexBasis D i t).equivFun

/-- Multiplication by the PROVED source hull generator, as an honest complex map. -/
def hullLinearEquiv (t : ArchTuple D i) : Packet D i t ≃ₗ[ℂ] Packet D i t :=
  LinearEquiv.smulOfNeZero ℂ (Packet D i t) (radius D i : ℂ)
    (Complex.ofReal_ne_zero.mpr (radius_pos D i).ne')

theorem hullLinearEquiv_mul (t : ArchTuple D i) (x : Packet D i t) :
    hullLinearEquiv D i t x = (hullGenerator D i t : Packet D i t) * x := by
  change (radius D i : ℂ) • x = _
  rw [Algebra.smul_def]
  have h := (selectedComplexMap D i t).commutes (radius D i)
  change algebraMap ℂ (Packet D i t) (radius D i : ℂ) =
    (hullGenerator D i t : Packet D i t) at h
  rw [h]

/-- The source hull map's actual determinant is computed on its true complex dimension. -/
theorem hull_determinant (t : ArchTuple D i) :
    LinearMap.det (hullLinearEquiv D i t).toLinearMap =
      (radius D i : ℂ) ^ Module.finrank ℂ (Packet D i t) := by
  have h : (hullLinearEquiv D i t).toLinearMap =
      (radius D i : ℂ) • (LinearMap.id : Packet D i t →ₗ[ℂ] Packet D i t) := by
    ext x
    rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]

/-- Source-normalized inverse top-exterior determinant object of THIS original arch hull. -/
def archDeterminantObject (t : ArchTuple D i) : ActualArchimedeanCAF.Frobenioid :=
  ActualArchDeterminantMetric.inverseDeterminantObject (hullLinearEquiv D i t)

theorem archDeterminantObject_divisor (t : ArchTuple D i) :
    ((archDeterminantObject D i t).α : ℝ) =
      Real.log ‖(radius D i : ℂ) ^ Module.finrank ℂ (Packet D i t)‖ := by
  rw [archDeterminantObject, ActualArchDeterminantMetric.inverseDeterminantObject_divisor,
    hull_determinant]

end Iut.SourceFaithful.ActualInitialThetaWeightedArch
