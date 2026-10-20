import ActualInitialThetaWeightedArch
import Mathlib.NumberTheory.NumberField.Completion.Ramification

/-!
# ORIGINAL arch source weights and tensor products of ACTUAL determinant lines

The multiplicities are the source products of actual completion extension
degrees, with the same denominator-clearing formula as the nonarch family.
The weighted line literally tensors the original completion tensors' top
exterior determinant lines, once for each integer multiplicity. The native
complex determinant coefficient is retained before the arch mu quotient.
-/
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaWeightedArchLines
open NumberField Module
open ActualInitialThetaSourcePacket ActualInitialThetaGaussianPilot
open ActualInitialThetaWeightedArch
open scoped TensorProduct NumberField.LiesOver

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG) (i : GaussianLabel D)

local instance (v : InfinitePlace D.Kt) : Algebra ℝ v.Completion := realAlgebra D v
local instance (t : ArchTuple D i) : Algebra ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  complexAlgebra D i t
local instance (t : ArchTuple D i) : Module.Finite ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  packet_finite D i t
local instance (t : ArchTuple D i) : NormedAddCommGroup (ActualInitialThetaWeightedArch.Packet D i t) :=
  packet_normedGroup D i t
local instance (t : ArchTuple D i) : NormedSpace ℂ (ActualInitialThetaWeightedArch.Packet D i t) :=
  packet_normedSpace D i t

/-- ACTUAL selected completion extension degree, not an assigned arch weight. -/
def sourceDegree (w : InfinitePlace (ModField D)) : ℕ := w.inertiaDeg (D.V.sectInf w)

theorem sourceDegree_eq (w : InfinitePlace (ModField D)) :
    sourceDegree D w = ActualArchGlobalLocalization.archDegree w := by
  letI : (D.V.sectInf w).1.LiesOver w.1 := D.V.sectInf_liesOver w
  have hc := InfinitePlace.LiesOver.comap_eq (D.V.sectInf w) w
  rw [sourceDegree, InfinitePlace.inertiaDeg_eq_finrank, ActualArchGlobalLocalization.archDegree_eq]
  by_cases hw : w.IsReal
  · rw [if_pos hw, Complex.finrank_real_complex]
    apply InfinitePlace.Completion.finrank_eq_two_of_isRamified
    apply InfinitePlace.isRamified_iff.mpr
    exact ⟨all_complex D _, by simpa only [hc] using hw⟩
  · rw [if_neg hw, Module.finrank_self]
    apply InfinitePlace.Completion.finrank_eq_one_of_isUnramified
    apply InfinitePlace.isUnramified_iff.mpr
    exact Or.inr (by rw [hc]; exact InfinitePlace.not_isReal_iff_isComplex.mp hw)

theorem sourceDegree_pos (w : InfinitePlace (ModField D)) : 0 < sourceDegree D w := by
  rw [sourceDegree_eq]
  exact ActualArchGlobalLocalization.archDegree_pos w

def sourceNv (t : ArchTuple D i) : ℕ := ∏ a, sourceDegree D (t a)
def sourceDenominator : ℕ := ∏ t : ArchTuple D i, sourceNv D i t
noncomputable def sourceWeight (t : ArchTuple D i) : ℕ := by
  classical
  exact ∏ s ∈ Finset.univ.erase t, sourceNv D i s

theorem sourceNv_pos (t : ArchTuple D i) : 0 < sourceNv D i t :=
  Finset.prod_pos (fun a _ => sourceDegree_pos D (t a))

theorem sourceWeight_pos (t : ArchTuple D i) : 0 < sourceWeight D i t := by
  classical
  exact Finset.prod_pos (fun s _ => sourceNv_pos D i s)

theorem normalization_clears (t : ArchTuple D i) :
    sourceNv D i t * sourceWeight D i t = sourceDenominator D i := by
  classical
  exact Finset.mul_prod_erase Finset.univ (sourceNv D i) (Finset.mem_univ t)

abbrev Tail := Fin (i.val + 1) → InfinitePlace (ModField D)
def tuple (w : InfinitePlace (ModField D)) (s : Tail D i) : ArchTuple D i := Fin.cases w s

/-- Every source tuple occurs in exactly its original label0 group. -/
theorem tuple_reconstruct (t : ArchTuple D i) :
    tuple D i (t (ActualInitialThetaGaussianHull.zeroLabel D i)) (fun a => t a.succ) = t := by
  funext a
  refine Fin.cases ?_ (fun a => ?_) a <;> rfl

abbrev Line (t : ArchTuple D i) :=
  ActualArchDeterminantMetric.DetLine (E := ActualInitialThetaWeightedArch.Packet D i t)

def lineCoordinate (t : ArchTuple D i) : Line D i t ≃ₗ[ℂ] ℂ :=
  ActualArchDeterminantMetric.determinantLineEquiv (complexBasis D i t)

/-- Actual exterior action, in the retained genuine determinant coordinate. -/
def lineAction (t : ArchTuple D i) : Line D i t ≃ₗ[ℂ] Line D i t :=
  (lineCoordinate D i t).trans
    ((LinearEquiv.smulOfNeZero ℂ ℂ (LinearMap.det (hullLinearEquiv D i t).toLinearMap)
      (hullLinearEquiv D i t).isUnit_det'.ne_zero).trans (lineCoordinate D i t).symm)

theorem lineAction_coordinate (t : ArchTuple D i) (x : Line D i t) :
    lineCoordinate D i t (lineAction D i t x) =
      LinearMap.det (hullLinearEquiv D i t).toLinearMap * lineCoordinate D i t x := by
  change lineCoordinate D i t ((lineCoordinate D i t).symm
    (LinearMap.det (hullLinearEquiv D i t).toLinearMap * lineCoordinate D i t x)) = _
  exact (lineCoordinate D i t).apply_symm_apply _

/-- This coordinate construction is PROVED to be the actual top-exterior map. -/
theorem lineAction_eq_exterior (t : ArchTuple D i) (x : Line D i t) :
    lineAction D i t x = ActualArchDeterminantMetric.determinantLineMap (hullLinearEquiv D i t) x := by
  apply (lineCoordinate D i t).injective
  rw [lineAction_coordinate]
  have h := congrArg (fun f : Line D i t →ₗ[ℂ] ℂ => f x)
    (ActualArchDeterminantMetric.determinantCoordinate_map (complexBasis D i t)
      (hullLinearEquiv D i t))
  exact h.symm

/-- ALL actual source determinant multiplicities, with no tuple deleted. -/
abbrev WeightedIndex (w : InfinitePlace (ModField D)) :=
  Σ s : Tail D i, Fin (sourceWeight D i (tuple D i w s))
abbrev WeightedLine (w : InfinitePlace (ModField D)) :=
  ⨂[ℂ] j : WeightedIndex D i w, Line D i (tuple D i w j.1)

local instance weighted_addCommGroup (w : InfinitePlace (ModField D)) :
    AddCommGroup (WeightedLine D i w) := Module.addCommMonoidToAddCommGroup ℂ

def weightedCoordinate (w : InfinitePlace (ModField D)) : WeightedLine D i w ≃ₗ[ℂ] ℂ :=
  (PiTensorProduct.congr (fun j : WeightedIndex D i w =>
    lineCoordinate D i (tuple D i w j.1))).trans
      (PiTensorProduct.constantBaseRingEquiv (WeightedIndex D i w) ℂ).toLinearEquiv

def weightedAction (w : InfinitePlace (ModField D)) : WeightedLine D i w ≃ₗ[ℂ] WeightedLine D i w :=
  PiTensorProduct.congr (fun j : WeightedIndex D i w => lineAction D i (tuple D i w j.1))

/-- Native complex coefficient is a product of GENUINE actual determinant units. -/
def coefficient (w : InfinitePlace (ModField D)) : ℂˣ :=
  ∏ j : WeightedIndex D i w, LinearEquiv.det (hullLinearEquiv D i (tuple D i w j.1))

theorem coefficient_eq_weighted (w : InfinitePlace (ModField D)) :
    coefficient D i w = ∏ s : Tail D i,
      LinearEquiv.det (hullLinearEquiv D i (tuple D i w s)) ^ sourceWeight D i (tuple D i w s) := by
  classical
  rw [coefficient, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro s _
  change (∏ _ : Fin (sourceWeight D i (tuple D i w s)),
    LinearEquiv.det (hullLinearEquiv D i (tuple D i w s))) = _
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem weightedCoordinate_tprod (w : InfinitePlace (ModField D))
    (m : ∀ j : WeightedIndex D i w, Line D i (tuple D i w j.1)) :
    weightedCoordinate D i w (PiTensorProduct.tprod ℂ m) =
      ∏ j, lineCoordinate D i (tuple D i w j.1) (m j) := by
  change (PiTensorProduct.constantBaseRingEquiv _ ℂ)
    (PiTensorProduct.congr _ (PiTensorProduct.tprod ℂ m)) = _
  rw [PiTensorProduct.congr_tprod, PiTensorProduct.constantBaseRingEquiv_tprod]

/-- Exact actual weighted tensor action on the whole determinant line. -/
theorem weighted_coordinate_action (w : InfinitePlace (ModField D)) (x : WeightedLine D i w) :
    weightedCoordinate D i w (weightedAction D i w x) =
      (coefficient D i w : ℂ) * weightedCoordinate D i w x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r m =>
    have hm : weightedCoordinate D i w (weightedAction D i w (PiTensorProduct.tprod ℂ m)) =
        (coefficient D i w : ℂ) * weightedCoordinate D i w (PiTensorProduct.tprod ℂ m) := by
      change weightedCoordinate D i w
        (PiTensorProduct.congr _ (PiTensorProduct.tprod ℂ m)) = _
      rw [PiTensorProduct.congr_tprod, weightedCoordinate_tprod, weightedCoordinate_tprod]
      simp only [lineAction_coordinate, Finset.prod_mul_distrib, coefficient,
        Units.coe_prod, LinearEquiv.coe_det]
    rw [(weightedAction D i w).map_smul, (weightedCoordinate D i w).map_smul,
      hm, (weightedCoordinate D i w).map_smul]
    change r * ((coefficient D i w : ℂ) * _) = (coefficient D i w : ℂ) * (r * _)
    ring
  | add x y hx hy =>
    rw [(weightedAction D i w).map_add, (weightedCoordinate D i w).map_add,
      hx, hy, (weightedCoordinate D i w).map_add, mul_add]

local instance weighted_finite (w : InfinitePlace (ModField D)) : Module.Finite ℂ (WeightedLine D i w) :=
  Module.Finite.equiv (weightedCoordinate D i w).symm
local instance weighted_normedGroup (w : InfinitePlace (ModField D)) : NormedAddCommGroup (WeightedLine D i w) :=
  NormedAddCommGroup.induced (WeightedLine D i w) ℂ
    (weightedCoordinate D i w).toAddEquiv.toAddMonoidHom (weightedCoordinate D i w).injective
local instance weighted_normedSpace (w : InfinitePlace (ModField D)) : NormedSpace ℂ (WeightedLine D i w) :=
  NormedSpace.induced ℂ (WeightedLine D i w) ℂ (weightedCoordinate D i w).toLinearMap

/-- Actual arch member ready for the SAME arithmetic all-place global constructor. -/
def weightedObject (w : InfinitePlace (ModField D)) : ActualArchimedeanCAF.Frobenioid :=
  ActualArchDeterminantMetric.inverseDeterminantObject (weightedAction D i w)

/-- Weighted determinant is the retained native complex coefficient, exactly. -/
theorem weighted_determinant (w : InfinitePlace (ModField D)) :
    LinearMap.det (weightedAction D i w).toLinearMap = (coefficient D i w : ℂ) := by
  have hconj : (weightedCoordinate D i w).toLinearMap ∘ₗ
      (weightedAction D i w).toLinearMap ∘ₗ (weightedCoordinate D i w).symm.toLinearMap =
      LinearMap.mulLeft ℂ (coefficient D i w : ℂ) := by
    apply LinearMap.ext
    intro z
    change weightedCoordinate D i w
      (weightedAction D i w ((weightedCoordinate D i w).symm z)) = _
    rw [weighted_coordinate_action, LinearEquiv.apply_symm_apply]
    rfl
  have h := LinearMap.det_conj (weightedAction D i w).toLinearMap (weightedCoordinate D i w)
  rw [hconj, LinearMap.det_mulLeft] at h
  exact h.symm

/-- The original completion tensor has a genuine nonzero elementary basis vector. -/
theorem packetRank_pos (t : ArchTuple D i) :
    0 < Module.finrank ℂ (ActualInitialThetaWeightedArch.Packet D i t) := by
  let b := Basis.piTensorProduct (fun a : Label D i =>
    Complex.basisOneI.map (chartReal D (D.V.sectInf (t a))).symm.toLinearEquiv)
  letI : Nontrivial (ActualInitialThetaWeightedArch.Packet D i t) :=
    ⟨⟨b (fun _ => (0 : Fin 2)), 0, b.ne_zero _⟩⟩
  exact Module.finrank_pos

theorem radius_gt_one : 1 < radius D i := by
  apply one_lt_pow₀ (lt_trans (by norm_num : (1 : ℝ) < 3) Real.pi_gt_three)
  simp [Label, ActualInitialThetaGaussianPilot.Capsule]

/-- Positivity is derived from the prescribed source pi-balls and actual dimensions. -/
theorem coefficient_norm_gt_one (w : InfinitePlace (ModField D)) :
    1 < ‖(coefficient D i w : ℂ)‖ := by
  classical
  rw [coefficient, Units.coe_prod, norm_prod]
  apply lt_of_eq_of_lt (show (1 : ℝ) = ∏ _j : WeightedIndex D i w, (1 : ℝ) from by simp)
  apply Finset.prod_lt_prod_of_nonempty (fun _ _ => zero_lt_one)
  · intro j _
    rw [LinearEquiv.coe_det, hull_determinant, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (radius_pos D i)]
    exact one_lt_pow₀ (radius_gt_one D i) (packetRank_pos D i _).ne'
  · let s : Tail D i := fun _ => Classical.arbitrary _
    exact ⟨⟨s, ⟨0, sourceWeight_pos D i (tuple D i w s)⟩⟩, Finset.mem_univ _⟩

/-- The actual prescribed arch data are nonzero, not arch0. -/
theorem weightedObject_divisor_pos (w : InfinitePlace (ModField D)) :
    0 < ((weightedObject D i w).α : ℝ) := by
  rw [weightedObject, ActualArchDeterminantMetric.inverseDeterminantObject_divisor,
    weighted_determinant]
  exact Real.log_pos (coefficient_norm_gt_one D i w)

end Iut.SourceFaithful.ActualInitialThetaWeightedArchLines
