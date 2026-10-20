import ActualInitialThetaWeightedDeterminant
import SourceFrobenioidStructurePoly

/-!
# ORIGINAL weighted determinant: full cover category and marked section

This applies the actual original weighted coefficient to EVERY open Galois
cover, retaining its actual inverse determinant rational section before mu.
The section, own-stage mu quotient and realification remain connected; no
q/Theta marking equality or original whole-output membership is asserted.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedLocal

open CategoryTheory NumberField Iut.Frobenioid Iut.LocalConstruct
open ActualTautologicalLogFrobenioid ActualInitialThetaGaussianPilot
open ActualInitialThetaSourcePacket ActualInitialThetaWeightedDeterminant
open SourceFrobenioidStructurePoly ActualGaloisMuFrobenioid ActualLocalMuRealification

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (p : Nat.Primes) (L : NativeLogarithm p)
variable (htwo : Iut.TwoTorsionRational D) (i : GaussianLabel D) (w : ModFiber D p)

abbrev Base := OrbitObj (PAdicGalois.GK p (localField D p w))
abbrev Frob := PAdicGalois.FrobPf p (localField D p w)
abbrev Functions := bGal (PAdicGalois.GK p (localField D p w)) (PAdicGalois.ord p)
  (PAdicGalois.ord_smul p (localField D p w)) PAdicGalois.gammaQ
abbrev Divisor := divGal (PAdicGalois.GK p (localField D p w)) (PAdicGalois.ord p)
  (PAdicGalois.ord_smul p (localField D p w)) PAdicGalois.gammaQ
abbrev Presentation := Model.toElem
  (constPhi (Base D p w) PAdicGalois.gammaQ) (Functions D p w) (Divisor D p w)

/-- Native weighted inverse coefficient in EACH actual fixed prequotient group. -/
def inverseSection (A : Base D p w) : (Functions D p w).obj A := by
  let q := (fieldCoefficient D p L htwo i w)⁻¹
  let u := Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom q
  refine ⟨Additive.ofMul u, ActualLocalFieldRealization.ord_mem_gammaQ p u, ?_⟩
  intro σ _
  change σ • u = u
  apply Units.ext
  exact σ.commutes (q : localField D p w)

/-- EVERY base arrow retains the SAME original weighted native coefficient. -/
theorem inverseSection_pullback {A B : Base D p w} (f : A ⟶ B) :
    (Functions D p w).pb f (inverseSection D p L htwo i w B) =
      inverseSection D p L htwo i w A := by
  apply Subtype.ext
  let Q := (fieldCoefficient D p L htwo i w)⁻¹
  change (OrbitHom.rep f) •
      Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom Q =
    Units.map (algebraMap (localField D p w) (PadicAlgCl p)).toMonoidHom Q
  apply Units.ext
  exact (OrbitHom.rep f).commutes (Q : localField D p w)

/-- Actual divisor of the original marked inverse determinant section. -/
theorem inverseSection_divisor (A : Base D p w) :
    (Divisor D p w).app A (inverseSection D p L htwo i w A) = divisor D p L htwo i w := by
  apply Subtype.ext
  change PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D p L htwo i w)⁻¹) = _
  exact map_neg (PAdicGalois.ord p) (Additive.ofMul (ambientCoefficient D p L htwo i w))

def cover (A : Base D p w) : Frob D p w := ⟨A, divisor D p L htwo i w⟩
def trivialCover (A : Base D p w) : Frob D p w := ⟨A, 0⟩

def coverArrow {A B : Base D p w} (f : A ⟶ B) :
    cover D p L htwo i w A ⟶ cover D p L htwo i w B :=
  Model.mk1 f 0 (by change 0 ≤ (0 : ℝ); exact le_rfl) 0
    (by simp only [add_zero, map_zero]; rfl)

def coverFunctor : Base D p w ⥤ Frob D p w where
  obj := cover D p L htwo i w
  map f := coverArrow D p L htwo i w f
  map_id A := by apply Model.hom_ext <;> simp [coverArrow, cover] <;> first | rfl | exact map_zero _
  map_comp f g := by apply Model.hom_ext <;> simp [coverArrow, cover] <;> first | rfl | exact map_zero _

instance coverFunctor_faithful : (coverFunctor D p L htwo i w).Faithful where
  map_injective := by intro A B f g h; exact congrArg Model.Hom.base h

/-- Source lc1 linear structure arrow to the ACTUAL original weighted B_w. -/
def structureArrow (A : Base D p w) :
    cover D p L htwo i w A ⟶ determinantObject D p L htwo i w :=
  coverArrow D p L htwo i w (OrbitObj.toTop A)

def cQ3Cover (A : Base D p w) : Object (Presentation D p w) (determinantObject D p L htwo i w) :=
  Object.ofLinear (structureArrow D p L htwo i w A) rfl

/-- The marked rational section is actually a trivialization, not a stored label. -/
def trivialization (A : Base D p w) : cover D p L htwo i w A ⟶ trivialCover D p w A :=
  Model.mk1 (𝟙 A) 0 (by change 0 ≤ (0 : ℝ); exact le_rfl)
    (inverseSection D p L htwo i w A) (by
      change divisor D p L htwo i w + 0 = 0 +
        (Divisor D p w).app A (inverseSection D p L htwo i w A)
      rw [add_zero, zero_add, inverseSection_divisor])

/-- The original determinant object after its correct own-fixed-group mu quotient. -/
def muObject := (actualQuotientFunctor p (localField D p w) PAdicGalois.gammaQ).obj
  (determinantObject D p L htwo i w)

@[simp] theorem muObject_divisor :
    ((muObject D p L htwo i w).α : ℝ) = ((determinantObject D p L htwo i w).α : ℝ) := rfl

/-- Arithmetic realification of the SAME original weighted object. -/
def realifiedObject := (muRealify p (localField D p w) PAdicGalois.gammaQ).obj
  (muObject D p L htwo i w)

@[simp] theorem realifiedObject_divisor :
    ((realifiedObject D p L htwo i w).α : ℝ) =
      -PAdicGalois.ord p (Additive.ofMul (ambientCoefficient D p L htwo i w)) := rfl

end Iut.SourceFaithful.ActualInitialThetaWeightedLocal
