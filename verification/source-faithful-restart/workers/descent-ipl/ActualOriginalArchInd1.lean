import ActualInitialThetaWeightedArch
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Group.Int.Units

/-!
# FULL archimedean monoanalytic Ind1 and its native universal-cover action

Source IUT I Example3.4(ii), Definition4.1(iii)-(iv), Definition4.10,
Proposition6.9(ii); III3.11(i)(Ind1); AbsTopIII5.6(i),5.8(iv)-(v).

The input is the ENTIRE topological-monoid automorphism of actual complex
nonzero integers, preserving its actual positive radial submonoid. There
is no ring-automorphism restriction and no radial-dilation restriction.
AbsTopIII5.8 reconstructs the log module using TWO copies of the pointed
universal cover of the COMPACT unit-circle factor, not the radial factor.

The exact earlier universal-cover reconstruction may be supplied as input:
a real-linear lift of the actual induced unit-circle automorphism commuting
with the ACTUAL exponential cover. No norm, shell, determinant or target
comparison invariance is a structure field. The lift's sign rigidity is
PROVED from the actual2pi deck subgroup and invertibility of the circle map.
Later applications transport this action to each ORIGINAL infinite
completion and its actual tensor factors; no C^n packet is substituted.
-/
noncomputable section
namespace Iut.SourceFaithful.ActualOriginalArchInd1
open NumberField Module Iut.Frobenioid
open ActualArchimedeanCAF

/-- The actual source nonzero-integer monoid inside the actual CAF. -/
abbrev Integers := ActualArchimedeanCAF.nonzeroIntegers

/-- The source's positive-real radial submonoid, with its actual induced topology. -/
def radial : Submonoid Integers where
  carrier := {u | (u.val.val).im = 0 ∧ 0 < (u.val.val).re}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ((a.val.val) * (b.val.val)).im = 0 ∧ 0 < ((a.val.val) * (b.val.val)).re
    simp only [Complex.mul_im,Complex.mul_re,ha.1,hb.1,mul_zero,zero_mul,add_zero,sub_zero]
    exact ⟨trivial,mul_pos ha.2 hb.2⟩

/-- EXACT full TM^> automorphism at the actual CAF object; radial rescalings
are retained in the input, even though the native cover construction forgets them. -/
structure SplitAutomorphism where
  equiv : Integers ≃ₜ* Integers
  radial_iff : ∀ u, equiv u ∈ radial ↔ u ∈ radial

def SplitAutomorphism.symm (e : SplitAutomorphism) : SplitAutomorphism where
  equiv := e.equiv.symm
  radial_iff u := by
    have h := e.radial_iff (e.equiv.symm u)
    simpa only [e.equiv.apply_symm_apply] using h.symm

def SplitAutomorphism.identity : SplitAutomorphism where
  equiv := ContinuousMulEquiv.refl Integers
  radial_iff _ := Iff.rfl

/-- The circle is included in the ACTUAL nonzero-integer monoid. -/
def circleInclusion : Circle →* Integers where
  toFun z := ⟨z.toUnits,by change ‖(z : ℂ)‖ ≤ 1; exact (Circle.norm_coe z).le⟩
  map_one' := by apply Subtype.ext; exact map_one Circle.toUnits
  map_mul' z w := by apply Subtype.ext; exact map_mul Circle.toUnits z w

theorem circleInclusion_continuous : Continuous circleInclusion := by
  apply Continuous.subtype_mk
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun z : Circle => (Circle.toUnits z : ℂ))
    change Continuous (Subtype.val : Submonoid.unitSphere ℂ → ℂ)
    exact continuous_subtype_val
  · change Continuous (fun z : Submonoid.unitSphere ℂ => (z.val)⁻¹)
    exact continuous_subtype_val.inv₀ (fun z => Circle.coe_ne_zero z)

/-- A monoid equivalence carries intrinsic invertible elements to intrinsic
invertible elements; their native complex norm1 follows, rather than being assumed. -/
theorem image_circle_norm (e : SplitAutomorphism) (z : Circle) :
    ‖(e.equiv (circleInclusion z)).val.val‖ = 1 := by
  let a := e.equiv (circleInclusion z)
  let b := e.equiv (circleInclusion z⁻¹)
  have hprod : a * b = 1 := by
    dsimp [a,b]
    rw [← map_mul,← map_mul, mul_inv_cancel, map_one,map_one]
  have hn : ‖a.val.val‖ * ‖b.val.val‖ = 1 := by
    have h := congrArg (fun u : Integers => ‖u.val.val‖) hprod
    simpa only [Submonoid.coe_mul,Units.val_mul,norm_mul,
      Submonoid.coe_one,Units.val_one,norm_one] using h
  have hle : ‖a.val.val‖ * ‖b.val.val‖ ≤ ‖a.val.val‖ :=
    mul_le_of_le_one_right (norm_nonneg _) b.property
  rw [hn] at hle
  exact le_antisymm a.property hle

/-- The actual induced action on the COMPACT factor used by AbsTopIII5.8(iv). -/
def circleMap (e : SplitAutomorphism) : Circle →* Circle where
  toFun z := ⟨(e.equiv (circleInclusion z)).val.val,
    mem_sphere_zero_iff_norm.mpr (image_circle_norm e z)⟩
  map_one' := by apply Circle.ext; simp [circleInclusion]
  map_mul' z w := by
    apply Circle.ext
    change (e.equiv (circleInclusion (z * w))).val.val = _
    rw [map_mul,map_mul]
    rfl

@[simp] theorem inclusion_circleMap (e : SplitAutomorphism) (z : Circle) :
    circleInclusion (circleMap e z) = e.equiv (circleInclusion z) := by
  apply Subtype.ext
  apply Units.ext
  simp [circleInclusion,circleMap]

theorem circleMap_continuous (e : SplitAutomorphism) : Continuous (circleMap e) := by
  apply Continuous.subtype_mk
  exact Units.continuous_val.comp
    (continuous_subtype_val.comp (e.equiv.continuous.comp circleInclusion_continuous))

/-- All circle automorphisms induced by FULL source TM^> choices are retained. -/
def circleEquiv (e : SplitAutomorphism) : Circle ≃ₜ* Circle where
  toFun := circleMap e
  invFun := circleMap e.symm
  left_inv z := by
    apply Circle.ext
    have h := congrArg (fun u : Integers => u.val.val)
      (congrArg e.equiv.symm (inclusion_circleMap e z))
    simpa only [circleMap,MonoidHom.coe_mk,OneHom.coe_mk,
      SplitAutomorphism.symm,e.equiv.symm_apply_apply,circleInclusion,Circle.toUnits_apply,
      Units.val_mk0] using h
  right_inv z := by
    apply Circle.ext
    have h := congrArg (fun u : Integers => u.val.val)
      (congrArg e.equiv (inclusion_circleMap e.symm z))
    simpa only [circleMap,MonoidHom.coe_mk,OneHom.coe_mk,
      SplitAutomorphism.symm,e.equiv.apply_symm_apply,circleInclusion,Circle.toUnits_apply,
      Units.val_mk0] using h
  map_mul' := (circleMap e).map_mul
  continuous_toFun := circleMap_continuous e
  continuous_invFun := circleMap_continuous e.symm

/-- Exact native pointed-universal-cover lift. Its real-linearity supplies
continuity; no metric/shell invariance or comparison conclusion is assumed. -/
structure NativeLift (e : SplitAutomorphism) where
  linear : ℝ ≃ₗ[ℝ] ℝ
  exponential : ∀ t, Circle.exp (linear t) = circleEquiv e (Circle.exp t)

/-- EXACT accepted earlier input: functorial pointed universal-cover
reconstruction of AbsTopIII5.8(iv)-(v), on the actual full source monoid choices.
It is not the desired Theta/q comparison or a boundedness hypothesis. -/
abbrev NativeReconstruction := ∀ e : SplitAutomorphism, Nonempty (NativeLift e)

theorem lift_linear_formula {e : SplitAutomorphism} (l : NativeLift e) (t : ℝ) :
    l.linear t = t * l.linear 1 := by
  simpa only [smul_eq_mul,mul_one] using l.linear.map_smul t (1 : ℝ)

/-- Source metric rigidity is a THEOREM: deck-preserving circle automorphisms
give only the simultaneous sign on its two native universal-cover copies. -/
theorem lift_sign {e : SplitAutomorphism} (l : NativeLift e) :
    (∀ t, l.linear t = t) ∨ (∀ t, l.linear t = -t) := by
  have hperiod : Circle.exp (l.linear (2 * Real.pi)) = 1 := by
    rw [l.exponential,Circle.exp_two_pi,map_one]
  obtain ⟨n,hn⟩ := Circle.exp_eq_one.mp hperiod
  have hinv : Circle.exp (l.linear.symm (2 * Real.pi)) = 1 := by
    apply (circleEquiv e).injective
    rw [← l.exponential,l.linear.apply_symm_apply,Circle.exp_two_pi,map_one]
  obtain ⟨m,hm⟩ := Circle.exp_eq_one.mp hinv
  have hp : 2 * Real.pi ≠ 0 := ne_of_gt (mul_pos (by norm_num) Real.pi_pos)
  have hn1 : l.linear 1 = (n : ℝ) := by
    apply mul_left_cancel₀ hp
    rw [← lift_linear_formula l,hn,mul_comm]
  have hm1 : l.linear.symm 1 = (m : ℝ) := by
    apply mul_left_cancel₀ hp
    have h := l.linear.symm.map_smul (2 * Real.pi) (1 : ℝ)
    simp only [smul_eq_mul,mul_one] at h
    rw [hm] at h
    simpa only [mul_comm] using h.symm
  have hnm : n * m = 1 := by
    have h := l.linear.apply_symm_apply (1 : ℝ)
    rw [lift_linear_formula l,hn1,hm1] at h
    exact_mod_cast (show (n : ℝ) * (m : ℝ) = 1 by nlinarith [h])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm with hn' | hn'
  · left
    intro t
    rw [lift_linear_formula l,hn1,hn',Int.cast_one,mul_one]
  · right
    intro t
    rw [lift_linear_formula l,hn1,hn']
    simp

end Iut.SourceFaithful.ActualOriginalArchInd1
