import GateASourceLineActualForwardCompatibility

/-! SOURCE ONLY. Complete actual pulled-cocycle compatibility. The forward
case is the proved-target from original canonical section transport; reverse
uses cocycle inverse uniqueness, self/far use the ORIGINAL cocycle definition.
No compatibility premise appears in the original theorem. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineActualCocycleCompatibility
section Refine
variable {Y : LocallyRingedSpace.{u}} {U V : ℤ → Opens Y}
  (hV : ∀ i, V i ≤ U i) (c : ModCocycle U)

def refineCocycle : ModCocycle V where
  g i j := TopCat.Presheaf.restrictOpen (F := Y.presheaf) (c.g i j)
    (V i ⊓ V j) (inf_le_inf (hV i) (hV j))
  self i := by simp only [c.self, yres_one]
  mul i j k := by
    have hc := c.mul_res i j k (V i ⊓ V j ⊓ V k)
      (inf_le_inf (inf_le_inf (hV i) (hV j)) (hV k))
    simpa only [yres_res] using hc

private theorem cocycle_pow_g (d : ModCocycle V) (k : ℕ) (i j : ℤ) :
    (d ^ k).g i j = d.g i j ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ModCocycle.mul_g, ih]

/-- Equality in one orientation forces equality in the reverse orientation;
this uses inverse uniqueness in a ring, not cancellation in a domain. -/
private theorem reverse_eq (a b : ModCocycle V) (i j : ℤ)
    (hij : a.g i j = b.g i j) : a.g j i = b.g j i := by
  let W := V j ⊓ V i
  have ha := a.mul_res_symm j i W (by dsimp [W]; order)
  have hb := b.mul_res_symm i j W (by dsimp [W]; order)
  have hr := congrArg (fun t ↦ TopCat.Presheaf.restrictOpen (F := Y.presheaf)
    t W (show W ≤ V i ⊓ V j by dsimp [W]; order)) hij
  simp only [W, yres_self] at ha hb
  rw [hr] at ha
  calc
    a.g j i = a.g j i *
      (TopCat.Presheaf.restrictOpen (F := Y.presheaf) (b.g i j) W (by dsimp [W]; order) * b.g j i) := by
        rw [hb, mul_one]
    _ = (a.g j i * TopCat.Presheaf.restrictOpen (F := Y.presheaf)
        (b.g i j) W (by dsimp [W]; order)) * b.g j i := by ac_rfl
    _ = b.g j i := by rw [ha, one_mul]
end Refine

open GateASourceLineNodePullback GateASourceLineNodeRefinement
  GateASourceLineActualForwardCompatibility GateASourceConstTower.Actual
variable (D : Iut.InitialThetaData.{u}) (w : NumberField.FinitePlace D.Kt)
  (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
private abbrev T := actualTower D w htwo hw
private abbrev C (n : ℕ+) := GateASourceEtaLevelLine.divisorCocycle
  ((T D w htwo hw).R n) ((T D w htwo hw).I n) ((T D w htwo hw).q n) ((T D w htwo hw).q_mem n)

def actualRefinedPullback (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  refineCocycle (fun i ↦ node_refines_preimage D w htwo hw n m h i)
    (GateASourceLineTwistPullback.cocycleComap (sourceLevel D w htwo hw n m h)
      (C D w htwo hw n))

private theorem refined_g (n m : ℕ+) (h : (n : ℕ) ∣ m) (i j : ℤ) :
    (actualRefinedPullback D w htwo hw n m h).g i j =
      pulledTransitionOnOverlap D w htwo hw n m h i j := rfl

private theorem original_far (n : ℕ+) (i j : ℤ) (hne : i ≠ j)
    (hf : j-i ≠ 1) (hb : i-j ≠ 1) : (C D w htwo hw n).g i j = 1 := by
  by_cases hij : i < j
  · simp [C, GateASourceEtaLevelLine.divisorCocycle, GateASourceEtaLevelLine.transition,
      GateASourceEtaLevelLine.positiveTransition, hne, hij, hf] <;> rfl
  · simp [C, GateASourceEtaLevelLine.divisorCocycle, GateASourceEtaLevelLine.transition,
      GateASourceEtaLevelLine.positiveTransition, hne, hij, hb] <;> rfl

private theorem actual_forward (n m : ℕ+) (h : (n : ℕ) ∣ m) (i : ℤ) :
    (actualRefinedPullback D w htwo hw n m h).g i (i+1) =
      (C D w htwo hw m ^ ((m : ℕ)/(n : ℕ))).g i (i+1) := by
  rw [refined_g, cocycle_pow_g]
  exact actualForwardCompatibility D w htwo hw n m h i

private theorem actual_far (n m : ℕ+) (h : (n : ℕ) ∣ m) (i j : ℤ)
    (hne : i ≠ j) (hf : j-i ≠ 1) (hb : i-j ≠ 1) :
    (actualRefinedPullback D w htwo hw n m h).g i j =
      (C D w htwo hw m ^ ((m : ℕ)/(n : ℕ))).g i j := by
  rw [refined_g, cocycle_pow_g, original_far D w htwo hw m i j hne hf hb]
  simp only [pulledTransitionOnOverlap, GateASourceLineTwistPullback.cocycleComap,
    original_far D w htwo hw n i j hne hf hb, GateASourceLineTwistPullback.sourceSection,
    map_one, one_pow]
  all_goals first | rfl | exact map_one _

/-- Actual forward/reverse/self/far comparison on the entire original
node cover. It is DERIVED, not a supplied compatibility input. -/
theorem actualCocycleCompatibility (n m : ℕ+) (h : (n : ℕ) ∣ m) :
    actualRefinedPullback D w htwo hw n m h = C D w htwo hw m ^ ((m : ℕ)/(n : ℕ)) := by
  apply ModCocycle.ext
  intro i j
  by_cases hij : i = j
  · subst j
    rw [ModCocycle.self, ModCocycle.self]
  by_cases hf : j-i = 1
  · obtain rfl : j = i+1 := by omega
    exact actual_forward D w htwo hw n m h i
  by_cases hb : i-j = 1
  · obtain rfl : i = j+1 := by omega
    exact reverse_eq _ _ j (j+1) (actual_forward D w htwo hw n m h j)
  exact actual_far D w htwo hw n m h i j hij hf hb
end Iut.SourceFaithful.GateASourceLineActualCocycleCompatibility
#print axioms Iut.SourceFaithful.GateASourceLineActualCocycleCompatibility.actualRefinedPullback
#print axioms Iut.SourceFaithful.GateASourceLineActualCocycleCompatibility.actualCocycleCompatibility
