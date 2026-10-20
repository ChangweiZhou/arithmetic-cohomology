import ActualOriginalAllLogDiagramVerticesGlobalKummer
import ActualThetaKummerSourceTypes
import ActualOriginalBadPlaceCompatibility
import Iut.Anabelian.Genuine.Homs
import Pi1.Orbicurve.Embed

/-!
# Original C_K and its genuine labeled local core function-field endpoints

IUT I Remark3.1.7(i), Example5.1(i),(v); II4.7(i),(iii),4.8. The exact
EARLIER affine base-change theorem is an explicit input on the SAME descended
core and the ORIGINAL C_K and its actual selected completions. It is not a
new theorem about q comparison. All coordinate/function-field/closure maps
below are derived from those base changes and original covering maps.

These maps go into LOCAL FUNCTION-FIELD closures, not into Omega_p by a
fictitious total evaluation at an algebraic point. No assertion about local
coric divisors being number-field-defined or about the original Lambda,
all-log/Ind3 diagram, upper bounds or q approximation is made.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLocalizationFields
open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoreCovers
open scoped TensorProduct

section Coordinates
variable {k : Type u} [Field k] [CharZero k]

/-- True inclusion of a genuine coarse coordinate ring in its function closure. -/
def realizeValue (X : Orbicurve k) :
    (Genuine.realize X.E X.level X.M X.pm).A →+* Genuine.Ω X.E := by
  cases X with | @mk E hE n M pm =>
  cases pm
  · exact AffOrbicurve.coordRingVal (Genuine.xG E)
  · exact AffOrbicurve.coordRingVal (Genuine.xG E)

theorem realizeValue_injective (X : Orbicurve k) : Function.Injective (realizeValue X) := by
  cases X with | @mk E hE n M pm =>
  cases pm
  · exact AffOrbicurve.coordRingVal_injective (Genuine.xG E)
  · exact AffOrbicurve.coordRingVal_injective (Genuine.xG E)

@[simp] theorem realizeValue_constants (X : Orbicurve k) (a : k) :
    realizeValue X (algebraMap k (Genuine.realize X.E X.level X.M X.pm).A a) =
      algebraMap k (Genuine.Ω X.E) a := by
  cases X with | @mk E hE n M pm =>
  cases pm <;> rfl

/-- The genuine coordinate inclusion lands in the ACTUAL coarse function field. -/
theorem realizeValue_mem (X : Orbicurve k)
    (x : (Genuine.realize X.E X.level X.M X.pm).A) :
    realizeValue X x ∈ Genuine.coarseField X.E X.level X.M X.pm := by
  cases X with | @mk E hE n M pm =>
  cases pm <;> exact x.val.property

/-- A genuine cover retains the SAME elliptic function-closure carrier. -/
def coverClosure (X Y : Orbicurve k) (c : Orbicurve.Cover X Y) :
    Genuine.Ω Y.E ≃ₐ[k] Genuine.Ω X.E := by
  have h := c.E_eq
  cases X with | @mk E hE n M pm =>
  cases Y with | @mk E' hE' n' M' pm' =>
  dsimp at h ⊢
  subst E'
  exact AlgEquiv.refl

/-- Actual target-core coordinate values inside the original covering curve's closure. -/
def coverValue (X Y : Orbicurve k) (c : Orbicurve.Cover X Y) :
    (Genuine.realize Y.E Y.level Y.M Y.pm).A →+* Genuine.Ω X.E :=
  (coverClosure X Y c).toRingHom.comp (realizeValue Y)

theorem coverValue_injective (X Y : Orbicurve k) (c : Orbicurve.Cover X Y) :
    Function.Injective (coverValue X Y c) :=
  (coverClosure X Y c).injective.comp (realizeValue_injective Y)

@[simp] theorem coverValue_constants (X Y : Orbicurve k) (c : Orbicurve.Cover X Y) (a : k) :
    coverValue X Y c (algebraMap k (Genuine.realize Y.E Y.level Y.M Y.pm).A a) =
      algebraMap k (Genuine.Ω X.E) a := by
  rw [coverValue,RingHom.comp_apply,realizeValue_constants]
  exact (coverClosure X Y c).commutes a
/-- Every actual coarse coordinate is fixed by its true prequotient curve group. -/
theorem realizeValue_fixed (X : Orbicurve k)
    (sigma : Genuine.Hgp X.E X.level X.M X.pm)
    (x : (Genuine.realize X.E X.level X.M X.pm).A) :
    sigma.val (realizeValue X x) = realizeValue X x := by
  have hs : Genuine.galEquiv X.E sigma.val ∈
      Genuine.fullSub X.E X.level X.M X.pm := by
    change Genuine.galHom X.E (Genuine.galEquiv X.E sigma.val) ∈
      Genuine.Hgp X.E X.level X.M X.pm
    simpa only [Genuine.galHom_galEquiv] using sigma.property
  have he := (IntermediateField.mem_fixedField_iff
    (Genuine.fullSub X.E X.level X.M X.pm) _).mp (realizeValue_mem X x)
      (Genuine.galEquiv X.E sigma.val) hs
  simpa only [Genuine.galEquiv_apply] using he

/-- A genuine original covering group fixes its target-core coordinate values. -/
theorem coverValue_fixed (X Y : Orbicurve k) (c : Orbicurve.Cover X Y)
    (sigma : Genuine.Hgp X.E X.level X.M X.pm)
    (x : (Genuine.realize Y.E Y.level Y.M Y.pm).A) :
    sigma.val (coverValue X Y c x) = coverValue X Y c x := by
  cases X with | @mk E hE n M pm =>
  cases Y with | @mk E' hE' n' M' pm' =>
  rcases c with ⟨he,m,hm,hlevel,hM,hpm⟩
  dsimp at he
  subst E'
  have hs : sigma.val ∈ Genuine.Hgp E n' M' pm' :=
    Genuine.Hgp_le E (Genuine.compatible_divSys_of_charZero E) hm hlevel hM hpm sigma.property
  exact realizeValue_fixed (Orbicurve.mk E n' M' pm') ⟨sigma.val,hs⟩ x
end Coordinates

section TensorCoordinate
variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
variable [Algebra R A] [Algebra R B]
/-- Literal 1-tensor inclusion, packaged before specializing the subfield scalar instances. -/
def tensorRight : B →+* A ⊗[R] B := Algebra.TensorProduct.includeRight.toRingHom
@[simp] theorem tensorRight_apply (x : B) :
    tensorRight (R := R) (A := A) x = 1 ⊗ₜ[R] x := rfl

theorem tensorRight_injective [Module.Flat R B]
    (h : Function.Injective (algebraMap R A)) :
    Function.Injective (tensorRight (R := R) (A := A) (B := B)) :=
  Algebra.TensorProduct.includeRight_injective h
end TensorCoordinate

variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.InitialThetaData (genuineAG h27) (genuineTG h27))
variable (S : CoreDescent h27 D)
local instance modKtAlgebra : Algebra (WholeField D) D.Kt :=
  D.algebraModK
local instance modKtSMul : SMul (WholeField D) D.Kt := D.algebraModK.toSMul
local instance modKtModule : Module (WholeField D) D.Kt := D.algebraModK.toModule

/-- The original C_K, not C-underlined_K or its once-punctured cover. -/
def coreK : Orbicurve D.Kt :=
  Iut.OrbicurveDataSection.CK (genuineAG h27) D.F D.E D.Fbar D.VBad D.prime

abbrev affineCoreK := Genuine.realize (coreK h27 D).E (coreK h27 D).level
  (coreK h27 D).M (coreK h27 D).pm

/-- ALL actual selected localizations of that same C_K. -/
def coreAt (w : Index h27 D) : Orbicurve (Iut.localCompletion (D.V.sectFin w)) :=
  Iut.localize (AG := genuineAG h27) (D.V.sectFin w) (coreK h27 D)

abbrev affineCoreAt (w : Index h27 D) := Genuine.realize (coreAt h27 D w).E
  (coreAt h27 D w).level (coreAt h27 D w).M (coreAt h27 D w).pm

/-- The original source cover, including its actual isogeny/level/subgroup data. -/
def originalCoreCover : Orbicurve.Cover D.orb.XKu (coreK h27 D) :=
  D.orb.XKu_to_CKu.comp D.orb.CKu_to_CK

/-- Its genuine base change at every original selected place. -/
def originalLocalCoreCover (w : Index h27 D) :
    Orbicurve.Cover (localCurve h27 D w) (coreAt h27 D w) :=
  (genuineAG h27).coverBaseChange (FinitePlace.embedding (D.V.sectFin w).maximalIdeal)
    (originalCoreCover h27 D)

/-- Exact earlier source core base-change input, with all stabilizers retained. -/
structure TorsionCoreDescent where
  scalarCompatibility : ActualOriginalBadPlaceCompatibility.ScalarMapCompatibility D
  nativeBaseChange : D.Kt ⊗[D.F] (nativeCore h27 D).A ≃ₐ[D.Kt] (affineCoreK h27 D).A
  baseChange : D.Kt ⊗[WholeField D] S.core.A ≃ₐ[D.Kt] (affineCoreK h27 D).A
  originalDescent : ∀ x : S.core.A,
    baseChange (1 ⊗ₜ[WholeField D] x) =
      nativeBaseChange (1 ⊗ₜ[D.F] coordinate h27 D S x)
  multiplicities : ∀ q : Ideal (affineCoreK h27 D).A, q.IsMaximal →
    (affineCoreK h27 D).mult q = S.core.mult
      (q.comap (baseChange.toRingHom.comp
        (tensorRight (R := WholeField D) (A := D.Kt) (B := S.core.A))))

/-- Exact earlier affine localization theorem, on the actual original core. -/
structure LocalCoreBaseChange (w : Index h27 D) where
  baseChange : (Iut.localCompletion (D.V.sectFin w)) ⊗[D.Kt] (affineCoreK h27 D).A
    ≃ₐ[Iut.localCompletion (D.V.sectFin w)] (affineCoreAt h27 D w).A
  multiplicities : ∀ q : Ideal (affineCoreAt h27 D w).A, q.IsMaximal →
    (affineCoreAt h27 D w).mult q = (affineCoreK h27 D).mult
      (q.comap (baseChange.toRingHom.comp
        (tensorRight (R := D.Kt) (A := Iut.localCompletion (D.V.sectFin w))
          (B := (affineCoreK h27 D).A))))

variable (T : TorsionCoreDescent h27 D S)
variable (J : ∀ w : Index h27 D, LocalCoreBaseChange h27 D w)

/-- Derived actual global core coordinate map into C_K. -/
def torsionCoordinate : S.core.A →+* (affineCoreK h27 D).A :=
  T.baseChange.toRingHom.comp (tensorRight (R := WholeField D) (A := D.Kt))

@[simp] theorem torsionCoordinate_original (x : S.core.A) :
    torsionCoordinate h27 D S T x =
      T.nativeBaseChange (1 ⊗ₜ[D.F] coordinate h27 D S x) :=
  T.originalDescent x

theorem torsionCoordinate_injective : Function.Injective (torsionCoordinate h27 D S T) := by
  letI : Module.Free (WholeField D) S.core.A := Module.Free.of_divisionRing _ _
  letI : Module.Flat (WholeField D) S.core.A := Module.Flat.of_free
  exact T.baseChange.injective.comp (tensorRight_injective
    (algebraMap (WholeField D) D.Kt).injective)

/-- Derived localization of actual C_K coordinate values. -/
def localCoordinate (w : Index h27 D) :
    (affineCoreK h27 D).A →+* (affineCoreAt h27 D w).A :=
  (J w).baseChange.toRingHom.comp
    (tensorRight (R := D.Kt) (A := Iut.localCompletion (D.V.sectFin w)))

theorem localCoordinate_injective (w : Index h27 D) :
    Function.Injective (localCoordinate h27 D J w) := by
  letI : Module.Free D.Kt (affineCoreK h27 D).A := Module.Free.of_divisionRing _ _
  letI : Module.Flat D.Kt (affineCoreK h27 D).A := Module.Flat.of_free
  exact (J w).baseChange.injective.comp (tensorRight_injective
    (algebraMap D.Kt (Iut.localCompletion (D.V.sectFin w))).injective)

/-- The actual SAME-core coordinate map into the original local X-underlined closure. -/
def localCoreValue (w : Index h27 D) : S.core.A →+* FunctionClosure h27 D w :=
  (coverValue (localCurve h27 D w) (coreAt h27 D w)
    (originalLocalCoreCover h27 D w)).comp
      ((localCoordinate h27 D J w).comp (torsionCoordinate h27 D S T))

theorem localCoreValue_injective (w : Index h27 D) :
    Function.Injective (localCoreValue h27 D S T J w) :=
  (coverValue_injective _ _ _).comp
    ((localCoordinate_injective h27 D J w).comp (torsionCoordinate_injective h27 D S T))

/-- Actual global coordinate values are fixed by EVERY true local covering automorphism. -/
theorem localCoreValue_fixed (w : Index h27 D) (sigma : CurveGalois h27 D w)
    (x : S.core.A) :
    curveAction h27 D w sigma (localCoreValue h27 D S T J w x) =
      localCoreValue h27 D S T J w x :=
  coverValue_fixed _ _ _ sigma
    (localCoordinate h27 D J w (torsionCoordinate h27 D S T x))

/-- Actual global rational functions map into local FUNCTION fields, never by point evaluation. -/
def localFunctionValue (w : Index h27 D) :
    CoreFunctions h27 D S →+* FunctionClosure h27 D w :=
  IsFractionRing.lift (localCoreValue_injective h27 D S T J w)

@[simp] theorem localFunctionValue_coordinates (w : Index h27 D) (x : S.core.A) :
    localFunctionValue h27 D S T J w (algebraMap S.core.A (CoreFunctions h27 D S) x) =
      localCoreValue h27 D S T J w x :=
  IsFractionRing.lift_algebraMap _ x

/-- The whole actual global function field is fixed; this is not a point-evaluation assertion. -/
theorem localFunctionValue_fixed (w : Index h27 D) (sigma : CurveGalois h27 D w)
    (f : CoreFunctions h27 D S) :
    curveAction h27 D w sigma (localFunctionValue h27 D S T J w f) =
      localFunctionValue h27 D S T J w f := by
  have h : sigma.val.toRingHom.comp (localFunctionValue h27 D S T J w) =
      localFunctionValue h27 D S T J w := by
    apply IsFractionRing.ringHom_ext (A := S.core.A)
    intro x
    simp only [RingHom.comp_apply,localFunctionValue_coordinates]
    exact localCoreValue_fixed h27 D S T J w sigma x
  exact DFunLike.congr_fun h f

/-- Extension to actual global algebraic-function roots in the SAME local function closure. -/
def localClosureValue (w : Index h27 D) : Closure h27 D S →+* FunctionClosure h27 D w := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra
  letI : Module.IsTorsionFree (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (localFunctionValue h27 D S T J w).injective
  exact (IsAlgClosed.lift : Closure h27 D S →ₐ[CoreFunctions h27 D S]
    FunctionClosure h27 D w).toRingHom

@[simp] theorem localClosureValue_base (w : Index h27 D) (x : CoreFunctions h27 D S) :
    localClosureValue h27 D S T J w
      (algebraMap (CoreFunctions h27 D S) (Closure h27 D S) x) =
        localFunctionValue h27 D S T J w x := by
  letI : Algebra (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    (localFunctionValue h27 D S T J w).toAlgebra
  letI : Module.IsTorsionFree (CoreFunctions h27 D S) (FunctionClosure h27 D w) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (localFunctionValue h27 D S T J w).injective
  exact (IsAlgClosed.lift : Closure h27 D S →ₐ[CoreFunctions h27 D S]
    FunctionClosure h27 D w).commutes x

theorem localClosureValue_injective (w : Index h27 D) :
    Function.Injective (localClosureValue h27 D S T J w) :=
  (localClosureValue h27 D S T J w).injective

/-- Every root choice retains its actual equation BEFORE Kummer/torsion quotients. -/
theorem localClosureValue_root (w : Index h27 D) (n : ℕ)
    (x : Closure h27 D S) (f : CoreFunctions h27 D S)
    (hx : x ^ n = algebraMap (CoreFunctions h27 D S) (Closure h27 D S) f) :
    localClosureValue h27 D S T J w x ^ n = localFunctionValue h27 D S T J w f := by
  rw [← map_pow,hx,localClosureValue_base]

end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesLocalizationFields
