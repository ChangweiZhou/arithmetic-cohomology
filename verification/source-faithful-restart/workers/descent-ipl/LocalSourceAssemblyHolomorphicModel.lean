import ActualOriginalAllLogDiagramUnits
import ActualGaloisMuFrobenioid
import LocalSourceAssemblyWideGaloisModel

/-!
# Native rational-function model over the ORIGINAL holomorphic cover base

The base is the actual PiX tempered-cover group, not its arithmetic quotient.
All rational functions are actual algebraic-closure units, with the action of
the original pinned constants restriction. The divisor kernel at EACH cover
is identified with precisely the already-constructed fixed RAW-unit group.
This binds that component of the source Frobenioid to the original unit/log
system before any own-stage torsion quotient.

It is a native constant-rational-function model, not a declaration that all
meromorphic/splitting/Psi structures of a full source prime-strip have been
constructed. Original full Lambda, coric/localization and global-family
binding remain separate. No source postarrow or reconstruction is assumed.
UNVERIFIED draft; no compiler process has run for this module.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyHolomorphicModel

open NumberField CategoryTheory Iut.Frobenioid
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualGaloisUnits
open ActualOriginalAllLogDiagramUnits ActualGaloisMuFrobenioid

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D) (A : ArithmeticProjection h27 D w)

abbrev rationalAction : DistribMulAction (PiX h27 D w)
    (PAdicGalois.Mul (ActualNonarchPrimeStrip.prime D w)) :=
  DistribMulAction.compHom _ (nativeArithmetic h27 D w A)

def nativeAct (g : PiX h27 D w)
    (x : PAdicGalois.Mul (ActualNonarchPrimeStrip.prime D w)) :=
  nativeArithmetic h27 D w A g • x

/-- Original actual valuation is invariant under the genuine PiX action. -/
theorem ord_pi_smul (g : PiX h27 D w)
    (x : PAdicGalois.Mul (ActualNonarchPrimeStrip.prime D w)) :
    PAdicGalois.ord (ActualNonarchPrimeStrip.prime D w) (nativeAct h27 D w A g x) =
      PAdicGalois.ord (ActualNonarchPrimeStrip.prime D w) x :=
  PAdicGalois.ord_smul _ _ (nativeArithmetic h27 D w A g) x

variable (Γ : AddSubgroup ℝ)

/-- Every original holomorphic cover, all fixed PREQUOTIENT actual rational
functions, actual ord and Frobenius degrees. The cover group stays PiX. -/
def model : Type u := by
  letI := rationalAction h27 D w A
  exact LocalSourceAssemblyWideGaloisModel.model (PiX h27 D w)
    (PAdicGalois.ord (ActualNonarchPrimeStrip.prime D w))
    (ord_pi_smul h27 D w A) Γ

def functions : GrpOn.{0} (Base h27 D w) := by
  letI := rationalAction h27 D w A
  exact LocalSourceAssemblyWideGaloisModel.functions (PiX h27 D w)
    (PAdicGalois.ord (ActualNonarchPrimeStrip.prime D w))
    (ord_pi_smul h27 D w A) Γ

def divisor : DivHom (functions h27 D w A Γ)
    (constPhi (Base h27 D w) Γ).toGrpOn := by
  letI := rationalAction h27 D w A
  exact LocalSourceAssemblyWideGaloisModel.divisor (PiX h27 D w)
    (PAdicGalois.ord (ActualNonarchPrimeStrip.prime D w))
    (ord_pi_smul h27 D w A) Γ

abbrev fixedUnits (B : Base h27 D w) :=
  ((divisor h27 D w A Γ).app B).ker

/-- Forget only fixedness/norm proofs, retaining the actual original unit. -/
def rawRational (B : Base h27 D w) : Additive (rawUnits h27 D w A B) →+
    PAdicGalois.Mul (ActualNonarchPrimeStrip.prime D w) where
  toFun x := Additive.ofMul x.toMul.val.val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rawRational_ord (B : Base h27 D w) (x : Additive (rawUnits h27 D w A B)) :
    PAdicGalois.ord (ActualNonarchPrimeStrip.prime D w) (rawRational h27 D w A B x) = 0 := by
  change -Real.logb (ActualNonarchPrimeStrip.prime D w)
    ‖(x.toMul.val.val : PadicAlgCl (ActualNonarchPrimeStrip.prime D w))‖ = 0
  rw [x.toMul.val.property, Real.logb_one, neg_zero]

theorem rawRational_fixed (B : Base h27 D w) (x : Additive (rawUnits h27 D w A B))
    (g : PiX h27 D w) (hg : g ∈ B.H) :
    nativeAct h27 D w A g (rawRational h27 D w A B x) = rawRational h27 D w A B x :=
  congrArg (fun a : UnitsBar (ActualNonarchPrimeStrip.prime D w) =>
    Additive.ofMul a.val) (x.toMul.property g hg)

/-- Exact map into the divisor kernel BEFORE any quotient. -/
def rawToKernel (B : Base h27 D w) : Additive (rawUnits h27 D w A B) →+
    fixedUnits h27 D w A Γ B where
  toFun x := ⟨⟨rawRational h27 D w A B x,
    by
      change PAdicGalois.ord _ (rawRational h27 D w A B x) ∈ Γ
      rw [rawRational_ord]
      exact Γ.zero_mem,
    rawRational_fixed h27 D w A B x⟩, by
      apply Subtype.ext
      exact rawRational_ord h27 D w A B x⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Kernel membership forces the genuine norm-one condition. -/
theorem kernel_norm (B : Base h27 D w) (x : fixedUnits h27 D w A Γ B) :
    ‖(x.val.val.toMul : PadicAlgCl (ActualNonarchPrimeStrip.prime D w))‖ = 1 := by
  have hx : PAdicGalois.ord (ActualNonarchPrimeStrip.prime D w) x.val.val = 0 :=
    congrArg (fun r : Γ => (r : ℝ)) x.property
  change -Real.logb (ActualNonarchPrimeStrip.prime D w)
    ‖(x.val.val.toMul : PadicAlgCl (ActualNonarchPrimeStrip.prime D w))‖ = 0 at hx
  exact Real.eq_one_of_pos_of_logb_eq_zero
    (by exact_mod_cast (ActualNonarchPrimeStrip.prime D w).property.one_lt)
    (norm_pos_iff.mpr x.val.val.toMul.ne_zero) (neg_eq_zero.mp hx)

/-- Recover the original raw unit, with the SAME cover fixedness. -/
def kernelRaw (B : Base h27 D w) (x : fixedUnits h27 D w A Γ B) :
    rawUnits h27 D w A B :=
  ⟨⟨x.val.val.toMul, kernel_norm h27 D w A Γ B x⟩, by
    intro g hg
    apply Subtype.ext
    exact congrArg Additive.toMul (x.val.property.2 g hg)⟩

theorem rawToKernel_injective (B : Base h27 D w) :
    Function.Injective (rawToKernel h27 D w A Γ B) := by
  intro x y h
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun z : fixedUnits h27 D w A Γ B => z.val.val.toMul) h

theorem rawToKernel_surjective (B : Base h27 D w) :
    Function.Surjective (rawToKernel h27 D w A Γ B) := by
  intro x
  refine ⟨Additive.ofMul (kernelRaw h27 D w A Γ B x), ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rfl

/-- The actual source Frobenioid unit kernel is exactly the original fixed
RAW units at each original cover, not invariants after a mu quotient. -/
def rawKernelEquiv (B : Base h27 D w) :
    Additive (rawUnits h27 D w A B) ≃+ fixedUnits h27 D w A Γ B :=
  AddEquiv.ofBijective (rawToKernel h27 D w A Γ B)
    ⟨rawToKernel_injective h27 D w A Γ B, rawToKernel_surjective h27 D w A Γ B⟩

/-- Native rational functions and original raw-unit pullback are the SAME
action of the SAME original orbit representative. -/
theorem rawRational_pullback {B C : Base h27 D w} (f : B ⟶ C)
    (x : rawUnits h27 D w A C) :
    rawRational h27 D w A B (Additive.ofMul (rawPullback h27 D w A f x)) =
      nativeAct h27 D w A (OrbitHom.rep f)
        (rawRational h27 D w A C (Additive.ofMul x)) := rfl

end Iut.SourceFaithful.LocalSourceAssemblyHolomorphicModel

#print axioms Iut.SourceFaithful.LocalSourceAssemblyHolomorphicModel.model
#print axioms Iut.SourceFaithful.LocalSourceAssemblyHolomorphicModel.rawKernelEquiv
#print axioms Iut.SourceFaithful.LocalSourceAssemblyHolomorphicModel.rawRational_pullback
