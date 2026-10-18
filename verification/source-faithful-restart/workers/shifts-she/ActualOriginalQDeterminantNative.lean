import ActualOriginalQDeterminantStructure
import ActualNativeLocalization

/-!
# The ORIGINAL root mark and normalized determinant in every native prequotient group

The input is the original rootFiber at D.V.sectFin, not an arbitrary scalar.
Its original2ell root equation, fixed prequotient native functions and source
q-generator remain distinct from the computed determinant section q^k. The
own-stage mu quotient and unchanged native rho are applied afterwards.
No source all-log reconstruction or Theta-family membership is asserted.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalQDeterminantNative
open NumberField CategoryTheory Iut.Frobenioid Iut.LocalConstruct
open ActualInitialThetaGaussianPilot ActualInitialThetaSourcePacket
open ActualInitialThetaWeightedDeterminant (NativeField localField)
open ActualLocalFieldRealization ActualOriginalQDeterminantStructure
open ActualQFrobenioidMarking ActualQMarkingDiagram ActualLocalEmbeddingSystem
open ActualGaloisMuFrobenioid ActualLocalMuRealification ActualNativeLocalization
open ActualLocalRealification
open ActualSourceCommonRootNormalization

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D)

local instance nativePrime (w : ModFiber D p) :
    Fact (residueChar (D.V.sectFin w.val) = p) :=
  ⟨(Iut.residueChar_eq_of_liesOver (D.V.sectFin_liesOver w.val)).trans w.property⟩

abbrev Base (w : ModFiber D p) := OrbitObj (PAdicGalois.GK p (localField D p w))
abbrev Functions (w : ModFiber D p) :=
  ActualQFrobenioidMarking.NativeB (p := p) (K := localField D p w)
abbrev Divisor (w : ModFiber D p) :=
  ActualQFrobenioidMarking.NativeDiv (p := p) (K := localField D p w)

/-- Original2ell root, in its SAME actual completion-image field. -/
def qField (w : ModFiber D p) (z : rootFiber D htwo (D.V.sectFin w.val)) :
    (localField D p w)ˣ :=
  Units.map (completionImageEquiv p (D.V.sectFin w.val)).toMonoidHom z.val

/-- The original unrooted parameter, defined independently of the root choice. -/
def originalParameter (w : ModFiber D p) : (localField D p w)ˣ :=
  Units.map (completionImageEquiv p (D.V.sectFin w.val)).toMonoidHom
    (qrootUnit D htwo (D.V.sectFin w.val) ^ (2 * D.ℓ))

theorem qField_original_root (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    qField D p htwo w z ^ (2 * D.ℓ) = originalParameter D p htwo w := by
  let f : (NativeField D p w)ˣ →* (localField D p w)ˣ :=
    Units.map (completionImageEquiv p (D.V.sectFin w.val)).toMonoidHom
  change f z.val ^ (2 * D.ℓ) = f (qrootUnit D htwo (D.V.sectFin w.val) ^ (2 * D.ℓ))
  exact (map_pow f z.val _).symm.trans (congrArg f z.property)

/-- The ORIGINAL root exists already in the actual base field; no new1/d root. -/
def originalRootStage (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    NormalizedRootStage (p := p) (2 * D.ℓ) (originalParameter D p htwo w) where
  extension := ⟨⟨⊥, inferInstance⟩⟩
  root := baseUnit ⟨⟨⊥, inferInstance⟩⟩ (qField D p htwo w z)
  root_pow := by
    change (Units.map (algebraMap (localField D p w) _).toMonoidHom
      (qField D p htwo w z)) ^ (2 * D.ℓ) = _
    rw [← map_pow,qField_original_root]
    rfl

/-- The selected original q mark is a function in EACH fixed PREQUOTIENT group. -/
def qSection (w : ModFiber D p) (z : rootFiber D htwo (D.V.sectFin w.val))
    (A : Base D p w) : (Functions D p w).obj A :=
  baseFunction A (qField D p htwo w z)

theorem qSection_pullback (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val))
    {A B : Base D p w} (f : A ⟶ B) :
    (Functions D p w).pb f (qSection D p htwo w z B) = qSection D p htwo w z A :=
  baseFunction_pullback f _

/-- Exact identification with the earlier source q-monoid's ACTUAL chosen generator. -/
theorem qSection_rootFunction (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    qSection D p htwo w z (rootOrbit (originalRootStage D p htwo w z)) =
      rootFunction (originalRootStage D p htwo w z) := by
  apply Subtype.ext
  change Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom
      (qField D p htwo w z) = _
  apply Units.ext
  exact (IsScalarTower.algebraMap_apply (localField D p w)
    (originalRootStage D p htwo w z).extension.field.1 (PadicAlgCl p)
      (qField D p htwo w z : localField D p w)).symm

/-- Original q-mark still has exponent1 in the source q-monoid. -/
theorem qSection_generator (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    (ActualFixedStageQMonoid.stageQGenerator (originalRootStage D p htwo w z)).val =
      qSection D p htwo w z (rootOrbit (originalRootStage D p htwo w z)) :=
  (qSection_rootFunction D p htwo w z).symm

/-- Computed normalized determinant coefficient, in the SAME actual native field. -/
def determinantField (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) : (localField D p w)ˣ :=
  Units.map (completionImageEquiv p (D.V.sectFin w.val)).toMonoidHom
    (coefficient D p htwo i w z)

theorem determinantField_eq (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) :
    determinantField D p htwo i w z = qField D p htwo w z ^ exponent D p i w := by
  rw [determinantField,coefficient_eq,map_pow]
  rfl

/-- Actual inverse determinant section, fixed before its OWN-stage mu quotient. -/
def inverseSection (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    (Functions D p w).obj A := baseFunction A (determinantField D p htwo i w z)⁻¹

theorem inverseSection_qMark (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    inverseSection D p htwo i w z A =
      -(exponent D p i w • qSection D p htwo w z A) := by
  apply Subtype.ext
  change Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom
      ((determinantField D p htwo i w z)⁻¹) =
    ((Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom
      (qField D p htwo w z)) ^ exponent D p i w)⁻¹
  rw [determinantField_eq,map_inv,map_pow]

theorem inverseSection_pullback (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) {A B : Base D p w} (f : A ⟶ B) :
    (Functions D p w).pb f (inverseSection D p htwo i w z B) =
      inverseSection D p htwo i w z A := baseFunction_pullback f _

/-- SAME marked q coefficient survives own-fixed-prequotient mu; no quotient invariants used. -/
theorem mu_inverseSection_qMark (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    muMap (Functions D p w) A (inverseSection D p htwo i w z A) =
      -(exponent D p i w • muMap (Functions D p w) A (qSection D p htwo w z A)) := by
  rw [inverseSection_qMark,map_neg,map_nsmul]

/-- The original mark's principal divisor, computed from its actual field element. -/
def qDivisor (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) : PAdicGalois.gammaQ :=
  (Divisor D p w).app OrbitObj.top (qSection D p htwo w z OrbitObj.top)

@[simp] theorem qSection_divisor (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    (Divisor D p w).app A (qSection D p htwo w z A) = qDivisor D p htwo w z := rfl

/-- Source inverse-section sign, DERIVED before realification. -/
def determinantDivisor (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) : PAdicGalois.gammaQ :=
  -(exponent D p i w • qDivisor D p htwo w z)

theorem inverseSection_divisor (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    (Divisor D p w).app A (inverseSection D p htwo i w z A) =
      determinantDivisor D p htwo i w z := by
  rw [inverseSection_qMark,map_neg,map_nsmul,qSection_divisor]
  rfl

/-- Actual determinant object above EVERY original native Galois covering. -/
def determinantCover (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    PAdicGalois.FrobPf p (localField D p w) :=
  ⟨A,determinantDivisor D p htwo i w z⟩

/-- Its rational section is an actual arrow, not a decorative root label. -/
def determinantTrivialization (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    determinantCover D p htwo i w z A ⟶
      (⟨A,0⟩ : PAdicGalois.FrobPf p (localField D p w)) :=
  Model.mk1 (𝟙 A) 0 (by change 0 ≤ (0 : ℝ); exact le_rfl)
    (inverseSection D p htwo i w z A) (by
      change determinantDivisor D p htwo i w z + 0 =
        0 + (Divisor D p w).app A (inverseSection D p htwo i w z A)
      rw [add_zero,zero_add,inverseSection_divisor])

/-- Own-fixed-group torsion quotient and native realification of THIS same object. -/
def realifiedDeterminant (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :=
  (actualRealify p (localField D p w) PAdicGalois.gammaQ).obj
    (determinantCover D p htwo i w z A)

@[simp] theorem realifiedDeterminant_divisor (w : ModFiber D p)
    (z : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    ((realifiedDeterminant D p htwo i w z A).α : ℝ) =
      -(exponent D p i w : ℝ) * (qDivisor D p htwo w z : ℝ) := by
  change ((-(exponent D p i w • qDivisor D p htwo w z) : PAdicGalois.gammaQ) : ℝ) = _
  simp only [AddSubgroup.coe_neg,AddSubgroup.coe_nsmul,nsmul_eq_mul,neg_mul]

/-- All genuine original root choices have the same native marked OWN-stage mu class. -/
theorem qMu_root_independent (w : ModFiber D p)
    (z z' : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    muMap (Functions D p w) A (qSection D p htwo w z A) =
      muMap (Functions D p w) A (qSection D p htwo w z' A) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
  refine ⟨2 * D.ℓ, Nat.mul_pos (by decide) D.prime.ℓ_prime.pos, ?_⟩
  apply Subtype.ext
  change (Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom
    (qField D p htwo w z) /
    Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom
    (qField D p htwo w z')) ^ (2 * D.ℓ) = 1
  rw [div_pow,← map_pow,← map_pow,qField_original_root,qField_original_root,div_self']

/-- Determinant sections retain the original root ambiguity until the proper mu quotient. -/
theorem determinantMu_root_independent (w : ModFiber D p)
    (z z' : rootFiber D htwo (D.V.sectFin w.val)) (A : Base D p w) :
    muMap (Functions D p w) A (inverseSection D p htwo i w z A) =
      muMap (Functions D p w) A (inverseSection D p htwo i w z' A) := by
  rw [mu_inverseSection_qMark,mu_inverseSection_qMark,qMu_root_independent D p htwo w z z']

end Iut.SourceFaithful.ActualOriginalQDeterminantNative
