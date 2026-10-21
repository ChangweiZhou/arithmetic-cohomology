import ActualOriginalAllLogDiagramPartial
import Mathlib.Logic.Relation

/-!
# Actual partial vertical arrows over every integer source level

Each level is an original InitialThetaData vertex and an actual original
cover. Its field is the selected PadicAlgCl, and its logarithmic carrier is
the original unit perfection. A post-arrow acts AFTER that literal partial
logarithm. It is never substituted for the nonlinear log-link itself.

A poly-choice below is ONE entire family of post-arrows. Paths keep that
same choice at every edge. Taking transitive closure of the union of all
one-step arrows would allow independent re-selection at intermediate levels
and is deliberately not the definition. No arbitrary capsule is declared to
carry such a family, and this is not a source-lattice existence theorem.
UNVERIFIED draft; no compiler process has been started for this module.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyVertical

open NumberField CategoryTheory Iut.Frobenioid
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualGaloisUnits ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramUnits

section OneArrow

variable (h27 : AffOrbicurve.CanLift27.{u})
  (D : Iut.SourceFaithful.ThetaData h27) (w : Index h27 D)
  (A : ArithmeticProjection h27 D w)
  (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w))
  (B : Base h27 D w)
include h27
variable {F : Type*} [Field F]
  (post : LogField L ≃+* F)

/-- Source log followed by the SAME chosen actual field-bearing post-arrow. -/
def graph (x : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) (y : F) : Prop :=
  ∃ z : LogField L,
    ActualOriginalAllLogDiagramPartial.graph h27 D w A L B x z ∧ post z = y

theorem graph_norm {x : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)} {y : F}
    (h : graph h27 D w A L B post x y) : ‖x‖ = 1 := by
  obtain ⟨z, hz, -⟩ := h
  exact ActualOriginalAllLogDiagramPartial.graph_norm h27 D w A L hz

theorem graph_source_ne_zero
    {x : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)} {y : F}
    (h : graph h27 D w A L B post x y) : x ≠ 0 := by
  obtain ⟨z, hz, -⟩ := h
  exact ActualOriginalAllLogDiagramPartial.graph_source_ne_zero h27 D w A L hz

theorem graph_single_valued
    {x : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)} {y z : F}
    (h : graph h27 D w A L B post x y)
    (h' : graph h27 D w A L B post x z) : y = z := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  exact congrArg post
    (ActualOriginalAllLogDiagramPartial.graph_single_valued h27 D w A L ha hb)

theorem graph_one_zero : graph h27 D w A L B post 1 0 :=
  ⟨0, ActualOriginalAllLogDiagramPartial.graph_one_zero h27 D w A L B,
    post.map_zero⟩

theorem graph_at_one {y : F}
    (h : graph h27 D w A L B post 1 y) : y = 0 :=
  graph_single_valued h27 D w A L B post h
    (graph_one_zero h27 D w A L B post)

/-- The true multiplication-to-addition law survives the post-map. This
is incompatible with treating the vertical arrow as a field automorphism. -/
theorem graph_mul
    {x x' : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)} {y y' : F}
    (h : graph h27 D w A L B post x y)
    (h' : graph h27 D w A L B post x' y') :
    graph h27 D w A L B post (x * x') (y + y') := by
  obtain ⟨a, ⟨v, hv, rfl⟩, rfl⟩ := h
  obtain ⟨b, ⟨v', hv', rfl⟩, rfl⟩ := h'
  refine ⟨tautologicalLog L (v * v').val, ?_, ?_⟩
  · refine ⟨v * v', ?_, rfl⟩
    change (((v.val : UnitsBar (ActualNonarchPrimeStrip.prime D w)).val :
        (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ) :
        PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) *
      (((v'.val : UnitsBar (ActualNonarchPrimeStrip.prime D w)).val :
        (PadicAlgCl (ActualNonarchPrimeStrip.prime D w))ˣ) :
        PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) = x * x'
    exact congrArg₂ (· * ·) hv hv'
  · rw [show (v * v').val = v.val * v'.val from rfl,
      tautologicalLog_mul, post.map_add]

end OneArrow

section IntegerFamily

variable (h27 : AffOrbicurve.CanLift27.{u})
  (D : ℤ → Iut.SourceFaithful.ThetaData h27)
  (w : ∀ m, Index h27 (D m))
  (A : ∀ m, ArithmeticProjection h27 (D m) (w m))
  (L : ∀ m, NativeLogarithm (ActualNonarchPrimeStrip.prime (D m) (w m)))
  (B : ∀ m, Base h27 (D m) (w m))
include h27

/-- Actual source fields at the integer levels; no field is manufactured by
copying a carrier and attaching an integer label. -/
abbrev LevelField (m : ℤ) := PadicAlgCl (ActualNonarchPrimeStrip.prime (D m) (w m))

/-- A coherent representative chooses its post-arrow at EVERY integer level. -/
abbrev PostFamily := ∀ m : ℤ, LogField (L m) ≃+* LevelField h27 D w (m + 1)

variable (post : PostFamily h27 D w L)

def step (m : ℤ) (x : LevelField h27 D w m)
    (y : LevelField h27 D w (m + 1)) : Prop :=
  graph h27 (D m) (w m) (A m) (L m) (B m) (post m) x y

theorem step_norm {m : ℤ} {x : LevelField h27 D w m}
    {y : LevelField h27 D w (m + 1)}
    (h : step h27 D w A L B post m x y) : ‖x‖ = 1 :=
  graph_norm h27 (D m) (w m) (A m) (L m) (B m) (post m) h

theorem step_one_zero (m : ℤ) : step h27 D w A L B post m 1 0 :=
  graph_one_zero h27 (D m) (w m) (A m) (L m) (B m) (post m)

/-- In particular an actual two-step domain is not the whole first unit
domain: source one reaches zero, where the next log is undefined. -/
theorem no_two_steps_from_one (m : ℤ)
    (y : LevelField h27 D w (m + 1))
    (z : LevelField h27 D w (m + 1 + 1))
    (h : step h27 D w A L B post m 1 y) :
    ¬ step h27 D w A L B post (m + 1) y z := by
  have hy : y = 0 := graph_at_one h27 (D m) (w m) (A m) (L m) (B m) (post m) h
  intro hnext
  have hn := graph_source_ne_zero h27 (D (m + 1)) (w (m + 1)) (A (m + 1))
    (L (m + 1)) (B (m + 1)) (post (m + 1)) hnext
  exact hn hy

abbrev Node := Σ m : ℤ, LevelField h27 D w m

/-- The literal dependent edge carries the original source and target levels. -/
def edge (a b : Node h27 D w) : Prop :=
  ∃ (m : ℤ) (x : LevelField h27 D w m) (y : LevelField h27 D w (m + 1)),
    a = ⟨m, x⟩ ∧ b = ⟨m + 1, y⟩ ∧ step h27 D w A L B post m x y

theorem edge_level {a b : Node h27 D w} (h : edge h27 D w A L B post a b) :
    b.1 = a.1 + 1 := by
  obtain ⟨m, x, y, rfl, rfl, -⟩ := h
  rfl

/-- Arbitrarily long valid log paths, retaining the same whole source choice. -/
def path : Node h27 D w → Node h27 D w → Prop :=
  Relation.ReflTransGen (edge h27 D w A L B post)

/-- Full-poly permission is on an entire representative, not independently
on each edge. Its actual source inhabitant must come from the original lattice. -/
def fullPath (allowed : Set (PostFamily h27 D w L))
    (a b : Node h27 D w) : Prop :=
  ∃ post ∈ allowed, path h27 D w A L B post a b

theorem fullPath_of_same_representative
    (allowed : Set (PostFamily h27 D w L)) (hp : post ∈ allowed)
    {a b c : Node h27 D w}
    (hab : path h27 D w A L B post a b)
    (hbc : path h27 D w A L B post b c) :
    fullPath h27 D w A L B allowed a c :=
  ⟨post, hp, hab.trans hbc⟩

end IntegerFamily

end Iut.SourceFaithful.LocalSourceAssemblyVertical

#print axioms Iut.SourceFaithful.LocalSourceAssemblyVertical.graph_mul
#print axioms Iut.SourceFaithful.LocalSourceAssemblyVertical.no_two_steps_from_one
#print axioms Iut.SourceFaithful.LocalSourceAssemblyVertical.edge_level
#print axioms Iut.SourceFaithful.LocalSourceAssemblyVertical.fullPath_of_same_representative
