import ActualOriginalArchInd1
import Mathlib.Topology.Algebra.Group.Units

/-!
# Full source TM automorphisms on the ORIGINAL infinite completions

IUT I Example3.4(ii), Definition4.1(iii)-(iv); AbsTopIII5.8(iv)-(v).
The actual completion is retained. The genuine isometric field chart merely
identifies its integer monoid with the standard CAF coordinate, and conjugation
is a bijection on the FULL topological-monoid automorphism family. Its native
additive action uses both copies of the SAME compact-circle universal cover.
The sign/norm/pi-ball conclusions are derived; none is a structure field.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalArchInd1Native
open NumberField Module
open ActualOriginalArchInd1
open ActualInitialThetaWeightedArch

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (v : InfinitePlace D.Kt)

local instance : Algebra ℝ v.Completion := realAlgebra D v

/-- Literal nonzero integers in the ORIGINAL completion, not a replacement field. -/
def integers : Submonoid v.Completionˣ where
  carrier := {z | ‖(z : v.Completion)‖ ≤ 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ‖(a : v.Completion) * (b : v.Completion)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb

/-- The true isometric completion chart as a topological multiplicative equivalence. -/
def fieldChart : v.Completion ≃ₜ* ℂ where
  __ := (chart D v).toMulEquiv
  continuous_toFun := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (all_complex D v)).continuous
  continuous_invFun := (InfinitePlace.Completion.isometryEquivComplexOfIsComplex
    (all_complex D v)).symm.continuous

/-- Chart equivalence on the actual integer monoids, INCLUDING their topologies. -/
def integerChartMul : integers D v ≃* Integers where
  toFun z := ⟨Units.map (chart D v).toMonoidHom z.val,by
    change ‖chartReal D v z.val.val‖ ≤ 1
    rw [chart_norm]; exact z.property⟩
  invFun z := ⟨Units.map (chart D v).symm.toMonoidHom z.val,by
    change ‖(chart D v).symm z.val.val‖ ≤ 1
    rw [← chart_norm D v]
    change ‖(chart D v) ((chart D v).symm z.val.val)‖ ≤ 1
    rw [(chart D v).apply_symm_apply]
    exact z.property⟩
  left_inv z := by
    apply Subtype.ext; apply Units.ext
    exact (chart D v).symm_apply_apply _
  right_inv z := by
    apply Subtype.ext; apply Units.ext
    exact (chart D v).apply_symm_apply _
  map_mul' z w := by apply Subtype.ext; exact map_mul _ _ _

/-- Genuine induced topology, with both directions supplied by the isometric chart. -/
def integerChart : integers D v ≃ₜ* Integers where
  __ := integerChartMul D v
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((fieldChart D v).continuous.units_map (chart D v).toMonoidHom).comp
      continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((fieldChart D v).symm.continuous.units_map (chart D v).symm.toMonoidHom).comp
      continuous_subtype_val

/-- The source positive radial submonoid in the original completion. -/
def radialAt : Submonoid (integers D v) :=
  radial.comap (integerChart D v).toMonoidHom

/-- ENTIRE actual source TM automorphism family at the original selected place. -/
structure Automorphism where
  equiv : integers D v ≃ₜ* integers D v
  radial_iff : ∀ z, equiv z ∈ radialAt D v ↔ z ∈ radialAt D v

/-- Source coordinate change by CONJUGATION, retaining every full automorphism. -/
def toCoordinate (e : Automorphism D v) : SplitAutomorphism where
  equiv := (integerChart D v).symm.trans (e.equiv.trans (integerChart D v))
  radial_iff z := by
    have h := e.radial_iff ((integerChart D v).symm z)
    change (integerChart D v) (e.equiv ((integerChart D v).symm z)) ∈ radial ↔
      (integerChart D v) ((integerChart D v).symm z) ∈ radial at h
    simpa only [ContinuousMulEquiv.trans_apply,
      (integerChart D v).apply_symm_apply] using h

/-- Converse conjugation: no actual native TM automorphism class is omitted. -/
def fromCoordinate (e : SplitAutomorphism) : Automorphism D v where
  equiv := (integerChart D v).trans (e.equiv.trans (integerChart D v).symm)
  radial_iff z := by
    change (integerChart D v) ((integerChart D v).symm
      (e.equiv ((integerChart D v) z))) ∈ radial ↔ (integerChart D v) z ∈ radial
    rw [(integerChart D v).apply_symm_apply]
    exact e.radial_iff _

theorem split_ext {e f : SplitAutomorphism} (h : e.equiv = f.equiv) : e = f := by
  cases e; cases f; cases h; rfl

theorem native_ext {e f : Automorphism D v} (h : e.equiv = f.equiv) : e = f := by
  cases e; cases f; cases h; rfl

theorem toCoordinate_fromCoordinate (e : SplitAutomorphism) :
    toCoordinate D v (fromCoordinate D v e) = e := by
  apply split_ext
  ext z
  simp [toCoordinate,fromCoordinate]

theorem fromCoordinate_toCoordinate (e : Automorphism D v) :
    fromCoordinate D v (toCoordinate D v e) = e := by
  apply native_ext
  ext z
  simp [toCoordinate,fromCoordinate]

/-- A full actual native TM choice and its exact pointed-cover reconstruction. -/
abbrev Choice := Σ e : Automorphism D v, NativeLift (toCoordinate D v e)

theorem all_classes_present (R : NativeReconstruction) (e : Automorphism D v) :
    ∃ E : Choice D v, E.1 = e := ⟨⟨e,(R (toCoordinate D v e)).some⟩,rfl⟩

/-- The identity full TM choice has the literal identity cover lift. -/
def identity : Choice D v :=
  ⟨⟨ContinuousMulEquiv.refl _,fun _ => Iff.rfl⟩,
    ⟨LinearEquiv.refl ℝ ℝ,by
      intro t
      apply Circle.ext
      simp [circleEquiv,ActualOriginalArchInd1.circleMap,circleInclusion,toCoordinate]⟩⟩

theorem lift_one_ne_zero (E : Choice D v) : E.2.linear 1 ≠ 0 := by
  intro h
  have h' : E.2.linear 1 = E.2.linear 0 := by simp only [map_zero]; exact h
  exact one_ne_zero (E.2.linear.injective h')

/-- BOTH native cover copies receive the SAME lifted real action. This real-linear
completion map may be negation; it is not assumed to be a ring automorphism. -/
def action (E : Choice D v) : v.Completion ≃ₗ[ℝ] v.Completion :=
  LinearEquiv.smulOfNeZero ℝ v.Completion (E.2.linear 1) (lift_one_ne_zero D v E)

theorem action_apply (E : Choice D v) (x : v.Completion) :
    action D v E x = E.2.linear 1 • x := rfl

/-- Exact source two-cover square on the genuine complex chart. -/
theorem action_chart (E : Choice D v) (x : v.Completion) :
    ((chartReal D v (action D v E x)).re = E.2.linear (chartReal D v x).re) ∧
    ((chartReal D v (action D v E x)).im = E.2.linear (chartReal D v x).im) := by
  rw [action_apply,map_smul]
  constructor
  · simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    rw [lift_linear_formula E.2 ((chartReal D v x).re)]
    exact mul_comm _ _
  · simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,add_zero]
    rw [lift_linear_formula E.2 ((chartReal D v x).im)]
    exact mul_comm _ _

/-- Native rigidity is proved on the original field, not included in Choice. -/
theorem action_sign (E : Choice D v) :
    (∀ x, action D v E x = x) ∨ (∀ x, action D v E x = -x) := by
  rcases lift_sign E.2 with h | h
  · left; intro x; rw [action_apply,h,one_smul]
  · right; intro x; rw [action_apply,h,neg_smul,one_smul]

theorem action_norm (E : Choice D v) (x : v.Completion) :
    ‖action D v E x‖ = ‖x‖ := by
  rcases action_sign D v E with h | h
  · rw [h]
  · rw [h,norm_neg]

theorem action_pi_ball (E : Choice D v) (x : v.Completion) :
    ‖action D v E x‖ ≤ Real.pi ↔ ‖x‖ ≤ Real.pi := by rw [action_norm]

theorem action_identity : action D v (identity D v) = LinearEquiv.refl ℝ v.Completion := by
  apply LinearEquiv.ext
  intro x
  change (1 : ℝ) • x = x
  exact one_smul ℝ x

end Iut.SourceFaithful.ActualOriginalArchInd1Native
