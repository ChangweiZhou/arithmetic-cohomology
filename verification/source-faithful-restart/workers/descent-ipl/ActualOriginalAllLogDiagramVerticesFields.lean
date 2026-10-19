import ActualThetaDeckAction
import ActualTautologicalLogFrobenioid
import ActualInitialThetaWeightedArch

/-!
# Whole original field and its genuine local multiplicative/log realizations

III3.7(i)-(ii),3.10(i)-(ii),3.11(i)(c). All places and the SAME original
valuation section are retained. The logarithmic realization uses the ACTUAL
unit-perfection LogField and its defining field isomorphism; this is NOT a
pointwise application of the partial logarithm to a nonunit number.
The local perfected group retains ALL actual roots of WHOLE native global
units, including their full torsion and Galois action. Source canonical
Kummer reconstruction is a separate binding, not asserted by naming these maps.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesFields
open NumberField Iut.Frobenioid Iut.LocalConstruct
open ActualLocalFieldRealization ActualTautologicalLogFrobenioid
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)

abbrev WholeField := ↥(Iut.fieldOfModuli D.F D.E)

/-- The whole field in the ACTUAL selected completion at EVERY original finite place. -/
def finiteValue (w : FinitePlace (WholeField D)) :
    WholeField D →+* Iut.completionAt D.Kt (D.V.sectFin w) :=
  (algebraMap D.Kt (Iut.completionAt D.Kt (D.V.sectFin w))).comp (algebraMap (WholeField D) D.Kt)

/-- The whole field in the actual selected ARCHIMEDEAN completion, retaining metrics. -/
def archValue (w : InfinitePlace (WholeField D)) :
    WholeField D →+* (D.V.sectInf w).Completion :=
  (algebraMap D.Kt (D.V.sectInf w).Completion).comp (algebraMap (WholeField D) D.Kt)

local notation "prime" => ActualNonarchPrimeStrip.prime D
local notation "field" => ActualNonarchPrimeStrip.localField D
local instance nativePadicAlgebra (w : FinitePlace (WholeField D)) :
    Algebra ℚ_[ActualNonarchPrimeStrip.prime D w] (Iut.completionAt D.Kt (D.V.sectFin w)) :=
  Iut.LocalConstruct.padicAlgebra (ActualNonarchPrimeStrip.primeFact D w).out

/-- Native closure value at the SAME actual valuation-section lift. -/
def closureValue (w : FinitePlace (WholeField D)) :
    WholeField D →+* PadicAlgCl (prime w) :=
  (completionEmbedding (prime w) (D.V.sectFin w)).toRingHom.comp (finiteValue D w)

theorem closureValue_mem (w : FinitePlace (WholeField D)) (x : WholeField D) :
    closureValue D w x ∈ field w := ⟨finiteValue D w x,rfl⟩

/-- This is the actual restriction-to-constants action, not a new trivial action. -/
theorem closureValue_fixed (w : FinitePlace (WholeField D))
    (σ : ActualGaloisUnits.GK (prime w) (field w)) (x : WholeField D) :
    σ (closureValue D w x) = closureValue D w x :=
  σ.commutes ⟨closureValue D w x,closureValue_mem D w x⟩

/-- The native WHOLE field rational-function group, BEFORE any torsion quotient. -/
def nativeUnits (w : FinitePlace (WholeField D)) :
    (WholeField D)ˣ →* (PadicAlgCl (prime w))ˣ := Units.map (closureValue D w)

/-- Literal perfection of that actual global unit image; all root choices remain. -/
def perfectedUnits (w : FinitePlace (WholeField D)) : Subgroup (PadicAlgCl (prime w))ˣ where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ ∃ a : (WholeField D)ˣ, x^n = nativeUnits D w a}
  one_mem' := ⟨1,by omega,1,by simp [nativeUnits]⟩
  mul_mem' := by
    rintro x y ⟨n,hn,a,ha⟩ ⟨m,hm,b,hb⟩
    refine ⟨n*m,Nat.mul_pos hn hm,a^m*b^n,?_⟩
    calc (x*y)^(n*m) = x^(n*m)*y^(m*n) := by rw [mul_pow,Nat.mul_comm m n]
      _ = (x^n)^m*(y^m)^n := by rw [pow_mul,pow_mul]
      _ = nativeUnits D w (a^m*b^n) := by rw [ha,hb,map_mul,map_pow,map_pow]
  inv_mem' := by
    rintro x ⟨n,hn,a,ha⟩
    exact ⟨n,hn,a⁻¹,by rw [inv_pow,ha,map_inv]⟩

/-- Every genuine finite-order root survives in the WHOLE local perfection. -/
theorem torsion_le_perfected (w : FinitePlace (WholeField D)) :
    CommGroup.torsion (PadicAlgCl (prime w))ˣ ≤ perfectedUnits D w := by
  intro x hx
  obtain ⟨n,hn,hx⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion x).mp hx)
  exact ⟨n,hn,1,hx.trans (map_one _).symm⟩

/-- Actual Galois action on native rational functions, with no imposed triviality. -/
def nativeUnitAction (w : FinitePlace (WholeField D))
    (σ : ActualGaloisUnits.GK (prime w) (field w)) :
    (PadicAlgCl (prime w))ˣ →* (PadicAlgCl (prime w))ˣ := Units.map σ.toMonoidHom

@[simp] theorem nativeUnitAction_global (w : FinitePlace (WholeField D))
    (σ : ActualGaloisUnits.GK (prime w) (field w)) (a : (WholeField D)ˣ) :
    nativeUnitAction D w σ (nativeUnits D w a) = nativeUnits D w a := by
  apply Units.ext
  exact closureValue_fixed D w σ (a : WholeField D)

/-- The WHOLE perfected global group retains the true local Galois action. -/
def perfectedAction (w : FinitePlace (WholeField D))
    (σ : ActualGaloisUnits.GK (prime w) (field w)) :
    perfectedUnits D w →* perfectedUnits D w where
  toFun x := ⟨nativeUnitAction D w σ x.val,by
    obtain ⟨n,hn,a,ha⟩ := x.property
    refine ⟨n,hn,a,?_⟩
    rw [←map_pow,ha,nativeUnitAction_global]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

@[simp] theorem perfectedAction_one (w : FinitePlace (WholeField D))
    (x : perfectedUnits D w) : perfectedAction D w 1 x = x := by
  apply Subtype.ext
  apply Units.ext
  rfl

@[simp] theorem perfectedAction_mul (w : FinitePlace (WholeField D))
    (σ τ : ActualGaloisUnits.GK (prime w) (field w)) (x : perfectedUnits D w) :
    perfectedAction D w (σ*τ) x = perfectedAction D w σ (perfectedAction D w τ x) := by
  apply Subtype.ext
  apply Units.ext
  rfl

/-- Source logarithmic WHOLE-field realization in the true unit-perfection carrier. -/
def logValue (w : FinitePlace (WholeField D))
    (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w)) :
    WholeField D →+* LogField L :=
  (logFieldEquiv L).symm.toRingHom.comp (closureValue D w)

@[simp] theorem logValue_native (w : FinitePlace (WholeField D))
    (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w)) (x : WholeField D) :
    logFieldEquiv L (logValue D w L x) = closureValue D w x :=
  (logFieldEquiv L).apply_symm_apply _

/-- The embedded WHOLE field is not replaced by a bounded subset or value group. -/
theorem logValue_injective (w : FinitePlace (WholeField D))
    (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w)) :
    Function.Injective (logValue D w L) := (logValue D w L).injective

/-- True Galois equivariance on the native logarithmic WHOLE-field realization. -/
theorem logValue_fixed (w : FinitePlace (WholeField D))
    (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w))
    (σ : ActualGaloisUnits.GK (prime w) (field w)) (x : WholeField D) :
    logarithmicGalois L σ (logValue D w L x) = logValue D w L x := by
  apply (logFieldEquiv L).injective
  unfold logarithmicGalois
  change logFieldEquiv L ((logFieldEquiv L).symm
    (σ (logFieldEquiv L (logValue D w L x)))) = logFieldEquiv L (logValue D w L x)
  rw [(logFieldEquiv L).apply_symm_apply,logValue_native,closureValue_fixed]
end Iut.SourceFaithful.ActualOriginalAllLogDiagramVerticesFields
