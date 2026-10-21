import RequestProject.Faltings.OriginalSupportedQuotientDeterminantCoordinates
import RequestProject.DRR.InsertionMaps.ExactRowDeterminantCore
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.EquationalCriterion

/-! The actual coordinate flag of the SAME original supported H0 lattice.
Only one literal adjacent row and its projective splitting are constructed
here. No all-rank covolume induction, norm-line degree, or metric comparison
is asserted by this file.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps
open ArithCoh.SerreLambda
open scoped TensorProduct Classical
local macro "quotientFlagActual%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalInsertionMiddleMixedImage
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N)

private abbrev originalQuotientCoordinateIndex :=
  Fin (originalSupportedQDetData C E N hN).rank

/-- A coordinate of the literal integral-to-generic map, in retained bQ. -/
def originalQuotientCoordinate (i : originalQuotientCoordinateIndex C E N hN) :
    HR (baseHom C.f) (restrictQuot E.ι N) 0 →ₗ[𝓞 K] K :=
  ((((Finsupp.lapply i).comp
      (originalSupportedQDetData C E N hN).basis.repr.toLinearMap).restrictScalars (𝓞 K))).comp
    (TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) (restrictQuot E.ι N) 0) 1)

/-- Integral sections whose retained generic coordinates vanish at and above n. -/
def originalQuotientCoordinateFlag (n : ℕ) :
    Submodule (𝓞 K) (HR (baseHom C.f) (restrictQuot E.ι N) 0) where
  carrier := {x | ∀ i : originalQuotientCoordinateIndex C E N hN,
    n ≤ i.val → originalQuotientCoordinate C E N hN i x = 0}
  zero_mem' := by intro i _; exact (originalQuotientCoordinate C E N hN i).map_zero
  add_mem' := by
    intro x y hx hy i hi
    rw [(originalQuotientCoordinate C E N hN i).map_add, hx i hi, hy i hi, zero_add]
  smul_mem' := by
    intro r x hx i hi
    rw [(originalQuotientCoordinate C E N hN i).map_smul, hx i hi, smul_zero]

private theorem originalQuotientCoordinateFlag_le (n : ℕ) :
    originalQuotientCoordinateFlag C E N hN n ≤
      originalQuotientCoordinateFlag C E N hN (n + 1) := by
  intro x hx i hi
  exact hx i (by omega)

private def originalQuotientFlagCoordinate
    (i : originalQuotientCoordinateIndex C E N hN) :
    originalQuotientCoordinateFlag C E N hN (i.val + 1) →ₗ[𝓞 K] K :=
  (originalQuotientCoordinate C E N hN i).comp
    (originalQuotientCoordinateFlag C E N hN (i.val + 1)).subtype

/-- The actual last-coordinate image, not a principal ideal chosen in its class. -/
def originalQuotientFlagIdeal (i : originalQuotientCoordinateIndex C E N hN) :
    Submodule (𝓞 K) K := LinearMap.range (originalQuotientFlagCoordinate C E N hN i)

/-- The exact adjacent coordinate-flag row on the original Q carrier. -/
def originalQuotientFlagRow (i : originalQuotientCoordinateIndex C E N hN) :
    ExactRow (𝓞 K) (originalQuotientCoordinateFlag C E N hN i.val)
      (originalQuotientCoordinateFlag C E N hN (i.val + 1))
      (originalQuotientFlagIdeal C E N hN i) where
  i := Submodule.inclusion (originalQuotientCoordinateFlag_le C E N hN i.val)
  q := (originalQuotientFlagCoordinate C E N hN i).rangeRestrict
  injective := Submodule.inclusion_injective
    (originalQuotientCoordinateFlag_le C E N hN i.val)
  surjective := (originalQuotientFlagCoordinate C E N hN i).surjective_rangeRestrict
  exact := by
    intro x
    constructor
    · intro hx
      have hxi : originalQuotientCoordinate C E N hN i x.val = 0 :=
        congrArg Subtype.val hx
      refine ⟨⟨x.val, ?_⟩, Subtype.ext rfl⟩
      intro j hj
      by_cases hji : j = i
      · subst j; exact hxi
      · exact x.property j (by
          have hv : j.val ≠ i.val := fun h => hji (Fin.ext h)
          omega)
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      exact y.property i (le_refl _)

/-- Its section comes from the existing finite-presentation/projectivity
construction on this actual fractional-ideal image. No split is supplied. -/
def originalQuotientFlagSection (i : originalQuotientCoordinateIndex C E N hN) :
    (originalQuotientFlagRow C E N hN i).Section := by
  letI := (quotientFlagActual% actualMiddleQ_finite) C E N hN
  letI : Module.Finite (𝓞 K) (originalQuotientFlagIdeal C E N hN i) :=
    Module.Finite.range (originalQuotientFlagCoordinate C E N hN i)
  letI : Module.FinitePresentation (𝓞 K) (originalQuotientFlagIdeal C E N hN i) :=
    Module.finitePresentation_of_finite (𝓞 K) _
  letI : Module.Projective (𝓞 K) (originalQuotientFlagIdeal C E N hN i) :=
    Module.Flat.projective_of_finitePresentation
  exact (originalQuotientFlagRow C E N hN i).chooseSection

#print axioms originalQuotientFlagRow
#print axioms originalQuotientFlagSection
end ArithCoh.Faltings.RiemannRochConstruction
