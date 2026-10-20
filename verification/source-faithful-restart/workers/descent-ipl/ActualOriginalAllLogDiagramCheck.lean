import SourceThetaDataCarrier
import ActualThetaDeckAction
import ActualTautologicalLogFrobenioid
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.GroupWithZero.Action.End

/-!
# Genuine one-step unit/log diagram on the ORIGINAL tempered-cover base

III Definition1.1(i), pp23-24; Proposition3.5(ii), pp104-106;
Theorem3.11(ii), pp155-156; II4.9(i). The base is the ACTUAL original
PiX, not GK substituted for that cover category. Its arithmetic action is
the pinned restriction to constants of ActualThetaKummerSourceTypes.

At EVERY actual open cover retain fixed PREQUOTIENT closure units, then
quotient that actual fixed group by its OWN full torsion. The actual native
log embeds this quotient as its image in the genuine LogField carrier.
Pullbacks retain every original orbit arrow. No postquotient fixed-group
substitution, all-log integer copies, whole R_LGP, or gateE comparison input.
-/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramUnits
open NumberField CategoryTheory Iut.Frobenioid Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualGaloisUnits ActualTautologicalLogFrobenioid

variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D) (A : ArithmeticProjection h27 D w)
local notation "p" => ActualNonarchPrimeStrip.prime D w
local notation "K" => ActualNonarchPrimeStrip.localField D w

/-- The SAME actual constant-field restriction, with its native field action exposed. -/
def nativeArithmetic : PiX h27 D w →* ActualGaloisUnits.GK p K where
  toFun g := galoisAction h27 D w (arithmetic h27 D w A g)
  map_one' := by change arithmetic h27 D w A 1 = 1; exact map_one _
  map_mul' g h := by
    change arithmetic h27 D w A (g*h) = arithmetic h27 D w A g * arithmetic h27 D w A h
    exact map_mul _ _ _

theorem nativeArithmetic_surjective : Function.Surjective (nativeArithmetic h27 D w A) :=
  arithmetic_surjective h27 D w A

/-- The actual unit action, explicitly parameterized by the pinned restriction. -/
def unitAct (g : PiX h27 D w) (x : UnitsBar p) : UnitsBar p :=
  nativeArithmetic h27 D w A g • x

theorem unitAct_mul (g h : PiX h27 D w) (x : UnitsBar p) :
    unitAct h27 D w A (g*h) x = unitAct h27 D w A g (unitAct h27 D w A h x) := by
  unfold unitAct
  rw [map_mul,mul_smul]

theorem unitAct_mul_units (g : PiX h27 D w) (x y : UnitsBar p) :
    unitAct h27 D w A g (x*y) = unitAct h27 D w A g x * unitAct h27 D w A g y :=
  smul_mul' _ _ _

theorem unitAct_inv (g : PiX h27 D w) (x : UnitsBar p) :
    unitAct h27 D w A g x⁻¹ = (unitAct h27 D w A g x)⁻¹ := by
  change (MulDistribMulAction.toMonoidHom (UnitsBar p) (nativeArithmetic h27 D w A g)) _ = _
  exact map_inv _ _

/-- Every actual original open tempered cover, including the original graph cover. -/
abbrev Base := OrbitObj (PiX h27 D w)

/-- Fixed units BEFORE taking any roots-of-unity quotient. -/
def rawUnits (B : Base h27 D w) : Subgroup (UnitsBar p) where
  carrier := {x | ∀ g ∈ B.H, unitAct h27 D w A g x = x}
  one_mem' := fun _ _ => smul_one _
  mul_mem' hx hy g hg := by rw [unitAct_mul_units,hx g hg,hy g hg]
  inv_mem' hx g hg := by rw [unitAct_inv,hx g hg]

/-- The actual conjugation/pullback along an original tempered orbit arrow. -/
def rawPullback {B C : Base h27 D w} (f : B ⟶ C) :
    rawUnits h27 D w A C →* rawUnits h27 D w A B where
  toFun x := ⟨unitAct h27 D w A (OrbitHom.rep f) x.val,by
    intro g hg
    have hc := OrbitHom.conj_mem f hg
    have he : g * OrbitHom.rep f =
        OrbitHom.rep f * ((OrbitHom.rep f)⁻¹ * (g * OrbitHom.rep f)) := by group
    calc unitAct h27 D w A g (unitAct h27 D w A (OrbitHom.rep f) x.val) =
        unitAct h27 D w A (g * OrbitHom.rep f) x.val := (unitAct_mul _ _ _ _ _ _ _).symm
      _ = unitAct h27 D w A
          (OrbitHom.rep f * ((OrbitHom.rep f)⁻¹ * (g * OrbitHom.rep f))) x.val :=
        congrArg (fun r => unitAct h27 D w A r x.val) he
      _ = unitAct h27 D w A (OrbitHom.rep f)
          (unitAct h27 D w A ((OrbitHom.rep f)⁻¹ * (g * OrbitHom.rep f)) x.val) :=
        unitAct_mul _ _ _ _ _ _ _
      _ = unitAct h27 D w A (OrbitHom.rep f) x.val := by rw [x.property _ hc]⟩
  map_one' := Subtype.ext (smul_one _)
  map_mul' x y := Subtype.ext (unitAct_mul_units _ _ _ _ _ _ _)

theorem rawPullback_id (B : Base h27 D w) (x : rawUnits h27 D w A B) :
    rawPullback h27 D w A (𝟙 B) x = x := by
  apply Subtype.ext
  exact x.property _ (OrbitHom.rep_id_mem B)

theorem rawPullback_comp {B C E : Base h27 D w} (f : B ⟶ C) (g : C ⟶ E)
    (x : rawUnits h27 D w A E) :
    rawPullback h27 D w A (f ≫ g) x =
      rawPullback h27 D w A f (rawPullback h27 D w A g x) := by
  apply Subtype.ext
  change unitAct h27 D w A (OrbitHom.rep (f ≫ g)) x.val =
    unitAct h27 D w A (OrbitHom.rep f) (unitAct h27 D w A (OrbitHom.rep g) x.val)
  have he : OrbitHom.rep (f ≫ g) = (OrbitHom.rep f * OrbitHom.rep g) *
      ((OrbitHom.rep f * OrbitHom.rep g)⁻¹ * OrbitHom.rep (f ≫ g)) := by group
  calc unitAct h27 D w A (OrbitHom.rep (f ≫ g)) x.val =
      unitAct h27 D w A ((OrbitHom.rep f * OrbitHom.rep g) *
        ((OrbitHom.rep f * OrbitHom.rep g)⁻¹ * OrbitHom.rep (f ≫ g))) x.val :=
      congrArg (fun r => unitAct h27 D w A r x.val) he
    _ = unitAct h27 D w A (OrbitHom.rep f * OrbitHom.rep g)
        (unitAct h27 D w A
          ((OrbitHom.rep f * OrbitHom.rep g)⁻¹ * OrbitHom.rep (f ≫ g)) x.val) :=
      unitAct_mul _ _ _ _ _ _ _
    _ = unitAct h27 D w A (OrbitHom.rep f * OrbitHom.rep g) x.val := by
      rw [x.property _ (OrbitHom.rep_comp_mem f g)]
    _ = unitAct h27 D w A (OrbitHom.rep f) (unitAct h27 D w A (OrbitHom.rep g) x.val) :=
      unitAct_mul _ _ _ _ _ _ _

theorem rawPullback_injective {B C : Base h27 D w} (f : B ⟶ C) :
    Function.Injective (rawPullback h27 D w A f) := by
  intro x y h
  apply Subtype.ext
  exact MulAction.injective (nativeArithmetic h27 D w A (OrbitHom.rep f))
    (congrArg Subtype.val h)

/-- Genuine contravariant raw-unit functor on the ENTIRE actual PiX cover category. -/
def rawUnitFunctor : (Base h27 D w)ᵒᵖ ⥤ CommGrpCat.{0} where
  obj B := CommGrpCat.of (rawUnits h27 D w A B.unop)
  map f := CommGrpCat.ofHom (rawPullback h27 D w A f.unop)
  map_id B := CommGrpCat.ext (rawPullback_id h27 D w A B.unop)
  map_comp f g := CommGrpCat.ext (rawPullback_comp h27 D w A g.unop f.unop)

/-- EACH actual fixed prequotient group modulo ITS OWN full torsion. -/
abbrev MuUnits (B : Base h27 D w) :=
  rawUnits h27 D w A B ⧸ CommGroup.torsion (rawUnits h27 D w A B)

def muMap (B : Base h27 D w) : rawUnits h27 D w A B →* MuUnits h27 D w A B :=
  QuotientGroup.mk' _

def muPullback {B C : Base h27 D w} (f : B ⟶ C) :
    MuUnits h27 D w A C →* MuUnits h27 D w A B :=
  QuotientGroup.map _ _ (rawPullback h27 D w A f) (CommGroup.le_comap_torsion _)

@[simp] theorem muPullback_mk {B C : Base h27 D w} (f : B ⟶ C)
    (x : rawUnits h27 D w A C) :
    muPullback h27 D w A f (muMap h27 D w A C x) =
      muMap h27 D w A B (rawPullback h27 D w A f x) := rfl

/-- Actual own-stage mu quotient embeds into the ambient unit perfection.
It is NOT the group of invariants of that ambient quotient. -/
def ambientMu (B : Base h27 D w) : MuUnits h27 D w A B →* UnitsModTorsion p :=
  QuotientGroup.map _ _ (rawUnits h27 D w A B).subtype (CommGroup.le_comap_torsion _)

theorem ambientMu_injective (B : Base h27 D w) :
    Function.Injective (ambientMu h27 D w A B) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [ambientMu,QuotientGroup.ker_map,
    CommGroup.comap_torsion_of_injective (Subgroup.subtype_injective _)]
  exact QuotientGroup.map_mk'_self _

variable (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w))

/-- Source native log of the actual own-stage unit quotient. -/
def muLog (B : Base h27 D w) : Additive (MuUnits h27 D w A B) →+ LogField L :=
  (logFieldEquiv L).symm.toAddMonoidHom.comp
    (L.log.toAddMonoidHom.comp (ambientMu h27 D w A B).toAdditive)


#check h27
#check D
#check w
#check rawUnits
#check ambientMu
#check L
#check muLog
end Iut.SourceFaithful.ActualOriginalAllLogDiagramUnits
