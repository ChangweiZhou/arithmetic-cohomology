import LocalSourceAssemblyPostField

/-!
# Actual all-cover logarithmic images after the same field-bearing post-arrow

The cover category here is the ORIGINAL PiX orbit category. The image at a
cover is built from that cover's fixed RAW units, before its OWN torsion
quotient, followed by the actual logarithm and chosen post-arrow. Every
pullback is the action derived from that SAME post-arrow's ground pair.

In particular the transformed target image is contained in the source
image. This proves an actual inclusion, not an invertible Ind3 action and
not equality of arbitrary shell regions. It is a concrete local component;
the source whole-Lambda/global-family identification remains to be built.
UNVERIFIED draft, no compiler process started for this module.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoverImages

open NumberField CategoryTheory Iut.Frobenioid
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualGaloisUnits ActualTautologicalLogFrobenioid
open ActualOriginalAllLogDiagramUnits

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D) (A : ArithmeticProjection h27 D w)
  (L : NativeLogarithm (ActualNonarchPrimeStrip.prime D w))


local instance predecessorFinite : FiniteDimensional ℚ_[(ActualNonarchPrimeStrip.prime D w)] (ActualNonarchPrimeStrip.localField D w) :=
  ActualLocalFieldRealization.completionImage_finite (ActualNonarchPrimeStrip.prime D w) (D.V.sectFin w)

variable (post : LogField L ≃+* PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) (hpost : Continuous post)
  (Ksucc : IntermediateField ℚ_[(ActualNonarchPrimeStrip.prime D w)] (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)))
  [FiniteDimensional ℚ_[(ActualNonarchPrimeStrip.prime D w)] Ksucc]
  (ground : ∀ x : PadicAlgCl (ActualNonarchPrimeStrip.prime D w), x ∈ (ActualNonarchPrimeStrip.localField D w) ↔
    LocalSourceAssemblyPostField.closureAlgMap (ActualNonarchPrimeStrip.prime D w) L post hpost x ∈ Ksucc)

/-- Literal post-log image of the fixed raw units of THIS original cover. -/
def imageAt (B : Base h27 D w) : AddSubgroup (PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :=
  (logImage h27 D w A L B).map post.toAddMonoidHom

/-- Actual fixed RAW-unit witnesses, without invariants-of-quotient substitution. -/
theorem mem_imageAt (B : Base h27 D w) (y : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) :
    y ∈ imageAt h27 D w A L post B ↔
      ∃ v : rawUnits h27 D w A B, post (tautologicalLog L v.val) = y := by
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨v, rfl⟩ := (mem_logImage h27 D w A L B x).mp hx
    exact ⟨v, hxy⟩
  · rintro ⟨v, rfl⟩
    exact ⟨tautologicalLog L v.val,
      (mem_logImage h27 D w A L B _).mpr ⟨v, rfl⟩, rfl⟩

/-- The target action is constructed from the same field-bearing arrow,
including its actual Krull topology and ground-field pair. -/
def targetAction (g : PiX h27 D w) : GK (ActualNonarchPrimeStrip.prime D w) Ksucc :=
  LocalSourceAssemblyPostField.galoisMap (ActualNonarchPrimeStrip.prime D w) (ActualNonarchPrimeStrip.localField D w) Ksucc
    (LocalSourceAssemblyPostField.closureAlgMap (ActualNonarchPrimeStrip.prime D w) L post hpost) ground
      (nativeArithmetic h27 D w A g)

/-- Naturality with EVERY original cover pullback, using the original
prequotient raw unit and the derived target action. -/
theorem post_log_pullback {B C : Base h27 D w} (f : B ⟶ C)
    (v : rawUnits h27 D w A C) :
    post (tautologicalLog L (rawPullback h27 D w A f v).val) =
      targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep f)
        (post (tautologicalLog L v.val)) := by
  rw [rawLog_pullback]
  exact LocalSourceAssemblyPostField.post_equivariant (ActualNonarchPrimeStrip.prime D w) L post hpost (ActualNonarchPrimeStrip.localField D w) Ksucc
    ground (nativeArithmetic h27 D w A (OrbitHom.rep f)) (tautologicalLog L v.val)

/-- The correctly directed actual image inclusion. There is no assumption
that a cover pullback exhausts the larger source's fixed-unit image. -/
theorem pullback_mem_image {B C : Base h27 D w} (f : B ⟶ C)
    {y : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)} (hy : y ∈ imageAt h27 D w A L post C) :
    targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep f) y ∈
      imageAt h27 D w A L post B := by
  obtain ⟨v, rfl⟩ := (mem_imageAt h27 D w A L post C y).mp hy
  apply (mem_imageAt h27 D w A L post B _).mpr
  exact ⟨rawPullback h27 D w A f v,
    post_log_pullback h27 D w A L post hpost Ksucc ground f v⟩

/-- Pullback on the literal actual images. Its map is the derived GK action,
not an independently chosen map between abstract image groups. -/
def imagePullback {B C : Base h27 D w} (f : B ⟶ C) :
    imageAt h27 D w A L post C →+ imageAt h27 D w A L post B where
  toFun y := ⟨targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep f) y,
    pullback_mem_image h27 D w A L post hpost Ksucc ground f y.property⟩
  map_zero' := Subtype.ext (map_zero
    (targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep f)))
  map_add' x y := Subtype.ext (map_add
    (targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep f)) x.val y.val)

theorem imagePullback_injective {B C : Base h27 D w} (f : B ⟶ C) :
    Function.Injective (imagePullback h27 D w A L post hpost Ksucc ground f) := by
  intro x y h
  apply Subtype.ext
  exact (targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep f)).injective
    (congrArg Subtype.val h)

/-- Identity is proved on literal raw-unit witnesses, rather than by falsely
asserting the chosen orbit representative of an identity is the group unit. -/
theorem imagePullback_id (B : Base h27 D w) (y : imageAt h27 D w A L post B) :
    imagePullback h27 D w A L post hpost Ksucc ground (𝟙 B) y = y := by
  apply Subtype.ext
  obtain ⟨v, hv⟩ := (mem_imageAt h27 D w A L post B y).mp y.property
  change targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep (𝟙 B))
    (y : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) = y
  rw [← hv, ← post_log_pullback h27 D w A L post hpost Ksucc ground]
  exact congrArg (fun v : rawUnits h27 D w A B => post (tautologicalLog L v.val))
    (rawPullback_id h27 D w A B v)

/-- Composition preserves the SAME cover pullback and SAME post-arrow. -/
theorem imagePullback_comp {B C E : Base h27 D w} (f : B ⟶ C) (g : C ⟶ E)
    (y : imageAt h27 D w A L post E) :
    imagePullback h27 D w A L post hpost Ksucc ground (f ≫ g) y =
      imagePullback h27 D w A L post hpost Ksucc ground f
        (imagePullback h27 D w A L post hpost Ksucc ground g y) := by
  apply Subtype.ext
  obtain ⟨v, hv⟩ := (mem_imageAt h27 D w A L post E y).mp y.property
  change targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep (f ≫ g))
    (y : PadicAlgCl (ActualNonarchPrimeStrip.prime D w)) =
      targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep f)
        (targetAction h27 D w A L post hpost Ksucc ground (OrbitHom.rep g) y)
  rw [← hv, ← post_log_pullback h27 D w A L post hpost Ksucc ground,
    ← post_log_pullback h27 D w A L post hpost Ksucc ground,
    ← post_log_pullback h27 D w A L post hpost Ksucc ground]
  exact congrArg (fun v : rawUnits h27 D w A B => post (tautologicalLog L v.val))
    (rawPullback_comp h27 D w A f g v)

end Iut.SourceFaithful.LocalSourceAssemblyCoverImages

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoverImages.post_log_pullback
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoverImages.pullback_mem_image
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoverImages.imagePullback_injective
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoverImages.imagePullback_comp
