module

public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# The actual zero slice of an open partial homeomorphism

An open partial homeomorphism into `A × B` restricts to a chart on the
literal subtype where its second coordinate is zero. Its target is the
inverse image of the original open target under `u ↦ (u, 0)`.

The total inverse uses a supplied point of this subtype outside the target.
Zero-fibre membership of the genuine ambient inverse is proved only on the
target, using the ambient right inverse law. No global inverse or zero-fibre
claim outside that target is made. This generic topological adapter is
conditional on an actual ambient open partial homeomorphism; it is not by
itself a geometric chart or an implicit-function theorem.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.Archimedean

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A]
  [TopologicalSpace B] [Zero B]

/-- The literal zero fibre of the second coordinate of the ambient chart. -/
abbrev ImplicitZeroSlice (e : OpenPartialHomeomorph X (A × B)) :=
  {x : X // (e x).2 = 0}

variable (e : OpenPartialHomeomorph X (A × B)) (z0 : ImplicitZeroSlice e)

/-- Reassemble the ambient coordinates of a point on the zero slice. -/
theorem implicitZeroSlice_coordinates (z : ImplicitZeroSlice e) :
    ((e z.val).1, (0 : B)) = e z.val :=
  Prod.ext rfl z.property.symm

/-- A total inverse with an honest fallback point outside the chart target. -/
def implicitZeroSliceInverse (u : A) : ImplicitZeroSlice e := by
  classical
  exact if h : (u, (0 : B)) ∈ e.target then
    ⟨e.symm (u, 0), congrArg Prod.snd (e.right_inv h)⟩
  else z0

/-- On the target, the inverse is exactly the original ambient inverse. -/
theorem implicitZeroSliceInverse_val {u : A} (hu : (u, (0 : B)) ∈ e.target) :
    (implicitZeroSliceInverse e z0 u).val = e.symm (u, 0) := by
  classical
  simp only [implicitZeroSliceInverse, dif_pos hu]

/-- Outside the target, only the supplied zero-slice point is used. -/
theorem implicitZeroSliceInverse_of_notMem {u : A}
    (hu : (u, (0 : B)) ∉ e.target) :
    implicitZeroSliceInverse e z0 u = z0 := by
  classical
  simp only [implicitZeroSliceInverse, dif_neg hu]

/-- Restrict a genuine ambient chart to the literal zero slice. -/
def implicitZeroSliceChart : OpenPartialHomeomorph (ImplicitZeroSlice e) A where
  toFun z := (e z.val).1
  invFun := implicitZeroSliceInverse e z0
  source := {z | z.val ∈ e.source}
  target := {u | (u, (0 : B)) ∈ e.target}
  map_source' := by
    intro z hz
    change ((e z.val).1, (0 : B)) ∈ e.target
    rw [implicitZeroSlice_coordinates]
    exact e.map_source hz
  map_target' := by
    intro u hu
    change (implicitZeroSliceInverse e z0 u).val ∈ e.source
    rw [implicitZeroSliceInverse_val e z0 hu]
    exact e.map_target hu
  left_inv' := by
    intro z hz
    apply Subtype.ext
    have ht : ((e z.val).1, (0 : B)) ∈ e.target := by
      rw [implicitZeroSlice_coordinates]
      exact e.map_source hz
    rw [implicitZeroSliceInverse_val e z0 ht, implicitZeroSlice_coordinates]
    exact e.left_inv hz
  right_inv' := by
    intro u hu
    change (e (implicitZeroSliceInverse e z0 u).val).1 = u
    rw [implicitZeroSliceInverse_val e z0 hu]
    exact congrArg Prod.fst (e.right_inv hu)
  open_source := e.open_source.preimage continuous_subtype_val
  open_target := e.open_target.preimage (continuous_id.prodMk continuous_const)
  continuousOn_toFun :=
    (e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ hz => hz)).fst
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc : ContinuousOn (fun u : A => e.symm (u, (0 : B)))
        {u | (u, (0 : B)) ∈ e.target} :=
      e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hu => hu)
    exact hc.congr (fun u hu => implicitZeroSliceInverse_val e z0 hu)

@[simp]
theorem implicitZeroSliceChart_source :
    (implicitZeroSliceChart e z0).source = {z | z.val ∈ e.source} := rfl

@[simp]
theorem implicitZeroSliceChart_target :
    (implicitZeroSliceChart e z0).target = {u | (u, (0 : B)) ∈ e.target} := rfl

@[simp]
theorem implicitZeroSliceChart_mem_source (z : ImplicitZeroSlice e) :
    z ∈ (implicitZeroSliceChart e z0).source ↔ z.val ∈ e.source := Iff.rfl

@[simp]
theorem implicitZeroSliceChart_mem_target (u : A) :
    u ∈ (implicitZeroSliceChart e z0).target ↔ (u, (0 : B)) ∈ e.target := Iff.rfl

@[simp]
theorem implicitZeroSliceChart_apply (z : ImplicitZeroSlice e) :
    implicitZeroSliceChart e z0 z = (e z.val).1 := rfl

/-- The chart's inverse has the actual ambient inverse coordinates on target. -/
theorem implicitZeroSliceChart_symm_apply_val {u : A}
    (hu : (u, (0 : B)) ∈ e.target) :
    ((implicitZeroSliceChart e z0).symm u).val = e.symm (u, 0) :=
  implicitZeroSliceInverse_val e z0 hu

theorem implicitZeroSliceChart_left_inv {z : ImplicitZeroSlice e}
    (hz : z.val ∈ e.source) :
    (implicitZeroSliceChart e z0).symm (implicitZeroSliceChart e z0 z) = z :=
  (implicitZeroSliceChart e z0).left_inv hz

theorem implicitZeroSliceChart_right_inv {u : A}
    (hu : (u, (0 : B)) ∈ e.target) :
    implicitZeroSliceChart e z0 ((implicitZeroSliceChart e z0).symm u) = u :=
  (implicitZeroSliceChart e z0).right_inv hu

theorem implicitZeroSliceChart_open_source :
    IsOpen {z : ImplicitZeroSlice e | z.val ∈ e.source} :=
  e.open_source.preimage continuous_subtype_val

theorem implicitZeroSliceChart_open_target :
    IsOpen {u : A | (u, (0 : B)) ∈ e.target} :=
  e.open_target.preimage (continuous_id.prodMk continuous_const)

/-- A genuine zero-slice center in the ambient source belongs to this source. -/
theorem implicitZeroSliceChart_center_mem_source (hz0 : z0.val ∈ e.source) :
    z0 ∈ (implicitZeroSliceChart e z0).source := hz0

/-- The center's first coordinate belongs to the chart target. -/
theorem implicitZeroSliceChart_center_mem_target (hz0 : z0.val ∈ e.source) :
    (e z0.val).1 ∈ (implicitZeroSliceChart e z0).target :=
  (implicitZeroSliceChart e z0).map_source hz0

end ArithCoh.Archimedean
