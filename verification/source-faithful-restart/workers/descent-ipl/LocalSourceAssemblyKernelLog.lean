import LocalSourceAssemblyHolomorphicModel

/-!
# The native holomorphic Frobenioid unit kernel and its actual logarithm

At every ORIGINAL PiX cover, use the actual divisor kernel of the native
constant-rational-function model. Its original pullback, OWN full torsion,
native log image and top pre-log-shell are identified, without taking
invariants after an ambient torsion quotient. No source postarrow, ring
reconstruction, full meromorphic/splitting/Psi strip, or whole Lambda is
assumed or claimed. UNVERIFIED draft, awaiting a serialized normal CLI check.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyKernelLog

open NumberField CategoryTheory Iut.Frobenioid
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualGaloisUnits ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramUnits LocalSourceAssemblyHolomorphicModel

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D) (A : ArithmeticProjection h27 D w) (Γ : AddSubgroup ℝ)

/-- Restrict the ORIGINAL rational-function pullback to its actual divisor
kernel; this is not a newly chosen action on the unit group. -/
def kernelPullback {B C : Base h27 D w} (f : B ⟶ C) :
    fixedUnits h27 D w A Γ C →+ fixedUnits h27 D w A Γ B where
  toFun x := ⟨(functions h27 D w A Γ).pb f x.val, by
    change (divisor h27 D w A Γ).app B ((functions h27 D w A Γ).pb f x.val) = 0
    rw [(divisor h27 D w A Γ).natural f x.val, x.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

/-- The actual divisor-kernel identification respects EVERY original cover
arrow, before either native torsion quotient or logarithm. -/
theorem rawKernelEquiv_natural {B C : Base h27 D w} (f : B ⟶ C)
    (x : Additive (rawUnits h27 D w A C)) :
    kernelPullback h27 D w A Γ f (rawKernelEquiv h27 D w A Γ C x) =
      rawKernelEquiv h27 D w A Γ B
        ((rawPullback h27 D w A f).toAdditive x) := by
  apply Subtype.ext
  apply Subtype.ext
  exact (rawRational_pullback h27 D w A f x.toMul).symm

theorem rawKernelEquiv_symm_natural {B C : Base h27 D w} (f : B ⟶ C)
    (x : fixedUnits h27 D w A Γ C) :
    (rawKernelEquiv h27 D w A Γ B).symm (kernelPullback h27 D w A Γ f x) =
      (rawPullback h27 D w A f).toAdditive
        ((rawKernelEquiv h27 D w A Γ C).symm x) := by
  apply (rawKernelEquiv h27 D w A Γ B).injective
  rw [(rawKernelEquiv h27 D w A Γ B).apply_symm_apply,
    ← rawKernelEquiv_natural,
    (rawKernelEquiv h27 D w A Γ C).apply_symm_apply]

variable (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w))

/-- The actual native logarithm on the original divisor kernel. -/
def kernelLog (B : Base h27 D w) : fixedUnits h27 D w A Γ B →+ LogField L :=
  (muLog h27 D w A L B).comp
    ((muMap h27 D w A B).toAdditive.comp
      (rawKernelEquiv h27 D w A Γ B).symm.toAddMonoidHom)

@[simp] theorem kernelLog_raw (B : Base h27 D w)
    (x : Additive (rawUnits h27 D w A B)) :
    kernelLog h27 D w A Γ L B (rawKernelEquiv h27 D w A Γ B x) =
      tautologicalLog L x.toMul.val := by
  change muLog h27 D w A L B
      ((muMap h27 D w A B).toAdditive
        ((rawKernelEquiv h27 D w A Γ B).symm
          (rawKernelEquiv h27 D w A Γ B x))) = _
  rw [(rawKernelEquiv h27 D w A Γ B).symm_apply_apply]
  exact muLog_mk h27 D w A L B x.toMul

/-- Full original cover naturality, with the SAME native Galois action on
the SAME LogField, not an independently supplied comparison map. -/
theorem kernelLog_pullback {B C : Base h27 D w} (f : B ⟶ C)
    (x : fixedUnits h27 D w A Γ C) :
    kernelLog h27 D w A Γ L B (kernelPullback h27 D w A Γ f x) =
      logarithmicGalois L (nativeArithmetic h27 D w A (OrbitHom.rep f))
        (kernelLog h27 D w A Γ L C x) := by
  obtain ⟨y, rfl⟩ := (rawKernelEquiv h27 D w A Γ C).surjective x
  rw [rawKernelEquiv_natural, kernelLog_raw, kernelLog_raw]
  exact rawLog_pullback h27 D w A L f y.toMul

/-- The logarithm kills exactly the unit kernel's OWN full additive torsion. -/
theorem kernelLog_eq_zero_iff (B : Base h27 D w)
    (x : fixedUnits h27 D w A Γ B) :
    kernelLog h27 D w A Γ L B x = 0 ↔
      x ∈ AddCommGroup.torsion (fixedUnits h27 D w A Γ B) := by
  obtain ⟨y, rfl⟩ := (rawKernelEquiv h27 D w A Γ B).surjective x
  rw [kernelLog_raw]
  have hz : tautologicalLog L y.toMul.val = 0 ↔
      muMap h27 D w A B y.toMul = 1 := by
    rw [← muLog_mk h27 D w A L B y.toMul]
    constructor
    · intro h
      have he := (muLog_injective h27 D w A L B)
        (h.trans (map_zero (muLog h27 D w A L B)).symm)
      exact congrArg Additive.toMul he
    · intro h
      change muLog h27 D w A L B (Additive.ofMul _) = 0
      rw [h]
      exact map_zero _
  rw [hz]
  change (y.toMul : MuUnits h27 D w A B) = 1 ↔
    rawKernelEquiv h27 D w A Γ B y ∈
      AddCommGroup.torsion (fixedUnits h27 D w A Γ B)
  apply (QuotientGroup.eq_one_iff y.toMul).trans
  change IsOfFinOrder y.toMul ↔ IsOfFinAddOrder (rawKernelEquiv h27 D w A Γ B y)
  exact (isOfFinAddOrder_ofMul_iff).symm.trans
    (((rawKernelEquiv h27 D w A Γ B).injective.isOfFinAddOrder_iff).symm)

theorem kernelLog_ker (B : Base h27 D w) :
    (kernelLog h27 D w A Γ L B).ker =
      AddCommGroup.torsion (fixedUnits h27 D w A Γ B) := by
  ext x
  exact kernelLog_eq_zero_iff h27 D w A Γ L B x

/-- The kernel log's range is literally the original fixed-raw-unit native
log image, not an invariant group taken after the ambient quotient. -/
theorem kernelLog_range (B : Base h27 D w) :
    (kernelLog h27 D w A Γ L B).range = logImage h27 D w A L B := by
  ext z
  rw [mem_logImage]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (rawKernelEquiv h27 D w A Γ B).surjective x
    exact ⟨y.toMul, (kernelLog_raw h27 D w A Γ L B y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨rawKernelEquiv h27 D w A Γ B (Additive.ofMul y),
      kernelLog_raw h27 D w A Γ L B (Additive.ofMul y)⟩

/-- The unit kernel modulo its OWN torsion realizes exactly the actual
native logarithmic image, at EVERY original cover. -/
def kernelMuLogEquiv (B : Base h27 D w) :
    (fixedUnits h27 D w A Γ B ⧸
      AddCommGroup.torsion (fixedUnits h27 D w A Γ B)) ≃+
        logImage h27 D w A L B :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (kernelLog_ker h27 D w A Γ L B).symm).trans
      ((QuotientAddGroup.quotientKerEquivRange (kernelLog h27 D w A Γ L B)).trans
        (AddEquiv.addSubgroupCongr (kernelLog_range h27 D w A Γ L B)))

/-- At the original top cover this is the SAME native pre-log-shell already
used by the local all-log consumer. -/
theorem kernelLog_top :
    (kernelLog h27 D w A Γ L (OrbitObj.top : Base h27 D w)).range =
      logPreShell L (ActualNonarchPrimeStrip.localField D w) ⊤ :=
  (kernelLog_range h27 D w A Γ L _).trans (logImage_top h27 D w A L)

end Iut.SourceFaithful.LocalSourceAssemblyKernelLog

#print axioms Iut.SourceFaithful.LocalSourceAssemblyKernelLog.rawKernelEquiv_natural
#print axioms Iut.SourceFaithful.LocalSourceAssemblyKernelLog.kernelLog_pullback
#print axioms Iut.SourceFaithful.LocalSourceAssemblyKernelLog.kernelLog_ker
#print axioms Iut.SourceFaithful.LocalSourceAssemblyKernelLog.kernelMuLogEquiv
#print axioms Iut.SourceFaithful.LocalSourceAssemblyKernelLog.kernelLog_top
