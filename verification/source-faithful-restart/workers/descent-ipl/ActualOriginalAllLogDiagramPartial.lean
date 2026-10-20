import ActualOriginalAllLogDiagramUnits
import ActualOriginalArchInd1Native
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Actual unit-domain log graphs and the arch pi-ball surjection

III Remark1.1.1, Remark1.2.2(i)-(iv), and Proposition3.5(ii)(a)-(b).
These are genuine LOCAL analytic pieces needed by gateB. The nonarch
codomain is the ACTUAL unit-perfection LogField. The arch correspondence
is the ACTUAL exponential cover on an original completion; all its fibers
are retained. No global complex-log branch or invertible Ind3 is installed.
These one-step results are not an integer-indexed Hodge-theater lattice.
-/
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualOriginalAllLogDiagramPartial
open NumberField CategoryTheory Iut.Frobenioid Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualGaloisUnits ActualTautologicalLogFrobenioid ActualOriginalAllLogDiagramUnits

section Nonarch
variable (h27 : AffOrbicurve.CanLift27.{u})
variable (D : Iut.InitialThetaData (genuineAG h27) (genuineTG h27))
variable (w : Index h27 D) (A : ArithmeticProjection h27 D w)
local notation "p" => ActualNonarchPrimeStrip.prime D w
variable (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w))

/-- Literal field-element graph, only on fixed RAW UNITS of this actual cover. -/
def graph (B : Base h27 D w) (x : PadicAlgCl p) (y : LogField L) : Prop :=
  ∃ v : rawUnits h27 D w A B,
    (((v.val : UnitsBar p).val : (PadicAlgCl p)ˣ) : PadicAlgCl p) = x ∧
      tautologicalLog L v.val = y

theorem graph_norm {B : Base h27 D w} {x : PadicAlgCl p} {y : LogField L}
    (h : graph h27 D w A L B x y) : ‖x‖ = 1 := by
  obtain ⟨v,rfl,_⟩ := h
  exact v.val.property

theorem graph_source_ne_zero {B : Base h27 D w} {x : PadicAlgCl p} {y : LogField L}
    (h : graph h27 D w A L B x y) : x ≠ 0 := by
  have hn := graph_norm h27 D w A L h
  intro hx
  rw [hx,norm_zero] at hn
  exact zero_ne_one hn

/-- The actual log graph is single-valued where defined, not a total field isomorphism. -/
theorem graph_single_valued {B : Base h27 D w} {x : PadicAlgCl p} {y z : LogField L}
    (h : graph h27 D w A L B x y) (h' : graph h27 D w A L B x z) : y = z := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  have he : a = b := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact ha.trans hb.symm
  exact congrArg (fun v : rawUnits h27 D w A B => tautologicalLog L v.val) he

/-- EXACT roots-of-unity kernel, computed on each actual prequotient group. -/
theorem raw_log_zero_iff (B : Base h27 D w) (v : rawUnits h27 D w A B) :
    tautologicalLog L v.val = 0 ↔ v ∈ CommGroup.torsion (rawUnits h27 D w A B) := by
  constructor
  · intro hv
    have h : muLog h27 D w A L B (Additive.ofMul (muMap h27 D w A B v)) =
        muLog h27 D w A L B 0 := by rw [muLog_mk,hv,map_zero]
    have he := muLog_injective h27 D w A L B h
    exact (QuotientGroup.eq_one_iff v).mp he
  · intro hv
    have he : muMap h27 D w A B v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
    rw [←muLog_mk h27 D w A L B v,he]
    exact (muLog h27 D w A L B).map_zero

/-- Every such source graph sends its genuine unit1 to additive zero. -/
theorem graph_one_zero (B : Base h27 D w) : graph h27 D w A L B 1 0 := by
  refine ⟨1,rfl,?_⟩
  exact (tautologicalLogHom L).map_zero

/-- An actual NEXT logarithm has a unit-domain condition on the constructed
codomain field. No nonunit/zero is silently extended into that domain. -/
def successorDomain (B : Base h27 D w) (x : PadicAlgCl p) : Prop :=
  ∃ y : LogField L, graph h27 D w A L B x y ∧ ‖y‖ = 1

theorem one_not_successorDomain (B : Base h27 D w) :
    ¬ successorDomain h27 D w A L B 1 := by
  rintro ⟨y,hy,hn⟩
  have he := graph_single_valued h27 D w A L hy (graph_one_zero h27 D w A L B)
  rw [he,norm_zero] at hn
  exact zero_ne_one hn
end Nonarch

section Arch
variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (v : InfinitePlace D.Kt)
open ActualInitialThetaWeightedArch
local instance : Algebra ℝ v.Completion := realAlgebra D v

/-- Actual norm-one prequotient units of the ORIGINAL complex completion. -/
def archUnits : Subgroup v.Completionˣ where
  carrier := {z | ‖(z : v.Completion)‖ = 1}
  one_mem' := by simp
  mul_mem' hx hy := by change ‖(_ : v.Completion) * _‖ = 1; rw [norm_mul,hx,hy,one_mul]
  inv_mem' hx := by
    simp only [Set.mem_setOf_eq,Units.val_inv_eq_inv_val,norm_inv] at hx ⊢
    rw [hx,inv_one]

/-- All genuine logarithmic lifts, expressed via the actual exponential cover.
This relation is not a chosen complex logarithm branch. -/
def archGraph (z : archUnits D v) (x : v.Completion) : Prop :=
  Complex.exp (chartReal D v x) = chartReal D v (z.val : v.Completion)

/-- A source-prescribed subset of the actual pi-ball, with the full exp relation. -/
def archUnitLifts : Set v.Completion :=
  {x | ‖x‖ ≤ Real.pi ∧ (chartReal D v x).re = 0}

/-- Genuine one-step source SURJECTION. All units have an actual lift in the
pi-ball; no group-action inverse or common representative is postulated. -/
theorem arch_surjects (z : archUnits D v) :
    ∃ x ∈ archUnitLifts D v, archGraph D v z x := by
  let c := chartReal D v (z.val : v.Completion)
  have hc : ‖c‖ = 1 := by rw [chart_norm]; exact z.property
  let x := (chartReal D v).symm ((c.arg : ℂ) * Complex.I)
  refine ⟨x,⟨?_,?_⟩,?_⟩
  · rw [←chart_norm D v]
    change ‖(chartReal D v) ((chartReal D v).symm _)‖ ≤ Real.pi
    rw [(chartReal D v).apply_symm_apply,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs]
    exact Complex.abs_arg_le_pi c
  · change ((chartReal D v) ((chartReal D v).symm _)).re = 0
    rw [(chartReal D v).apply_symm_apply]
    simp
  · change Complex.exp ((chartReal D v) ((chartReal D v).symm _)) = c
    rw [(chartReal D v).apply_symm_apply]
    simpa only [hc,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I c

/-- The arch arrow really retains a covering fiber: zero and a full2pi deck
translate exponentiate to the same genuine unit, rather than being identified. -/
theorem arch_graph_deck :
    archGraph D v 1 0 ∧
      archGraph D v 1 ((chartReal D v).symm ((2 * Real.pi : ℝ) * Complex.I)) := by
  constructor
  · simp [archGraph]
  · simp only [archGraph,AlgEquiv.apply_symm_apply,OneMemClass.coe_one,Units.val_one,map_one]
    simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
/-- These are genuinely distinct points in the actual exponential covering. -/
theorem arch_deck_ne_zero :
    (chartReal D v).symm ((2 * Real.pi : ℝ) * Complex.I) ≠ 0 := by
  intro h
  have he := congrArg (chartReal D v) h
  rw [(chartReal D v).apply_symm_apply,map_zero] at he
  have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)
  exact (mul_ne_zero hp Complex.I_ne_zero) he
end Arch
end Iut.SourceFaithful.ActualOriginalAllLogDiagramPartial
