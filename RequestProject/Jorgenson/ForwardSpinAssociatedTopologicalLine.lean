module

public import RequestProject.Jorgenson.ForwardSpinAssociatedContinuousNorm
public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalCoveringAtlas
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Tactic.FunProp

/-!
# TRUE topological sign-associated spin line over the ORIGINAL elliptic base

The previous J09d2 source constructed the actual geometric
sign-associated set

   E_c = (X_cover,c × C) / ((x,v)~(x+deck,-v))

over the original base B=C/(Z+tau Z). The two-sheet map P : X -> B
was also shown to be a genuine TOPOLOGICAL covering map, with
its exact 2-point nontrivial deck kernel derived from the ORIGINAL
complex-period quotient.

Mathlib's pre-existing quotient topology on Quotient(Setoid ...) now
gives E_c its CANONICAL geometric topological total space. The
original class map (x,v)->[x,v] is a true quotient map, not an
untyped set function. Using its universal property we prove:

 * the actual E_c -> B projection is CONTINUOUS;
 * its independently descended Hermitian fibre norm |[x,v]|=|v|
   is CONTINUOUS on the entire geometric total space;
 * every genuine continuous deck-odd function on X yields a
   CONTINUOUS associated spin-line section over B, using the
   TRUE quotient covering map P;
 * every continuous section into E_c has a continuous squared
   fibre norm on the original base, hence automatic measurability.

This is an original geometric line space and continuous section
construction, not a Fourier formal synonym. It is NOT YET a
certified locally trivial TOPOLOGICAL COMPLEX VECTOR BUNDLE nor a
holomorphic line with smooth local frame. Explicit fibrewise linear
local chart compatibility and the C^infty/dbar geometry remain J09d2c.

No Lean compilation/Lake/tests/CI/Actions; source candidates only.
-/

@[expose] public noncomputable section

open Set Topology MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- The canonical quotient topology on the sign-associated total space. -/
instance originalSpinAssociatedTotal_topologicalSpace
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    TopologicalSpace (OriginalSpinAssociatedTotal c a b hb) :=
  inferInstanceAs (TopologicalSpace (Quotient (originalSpinAssociatedSetoid c a b hb)))

/-- The ORIGINAL class map from actual geometric covering points
and complex fibre coordinates to the associated sign quotient is
a quotient map in the GENUINE quotient topology, rather than an
assumption in a bundle record. -/
theorem originalSpinAssociatedClass_isQuotientMap
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Topology.IsQuotientMap
      (fun p : OriginalSpinPhysicalCover c a b hb × ℂ =>
        originalSpinAssociatedClass c a b hb p.1 p.2) := by
  exact isQuotientMap_quotient_mk'

theorem originalSpinAssociatedClass_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous
      (fun p : OriginalSpinPhysicalCover c a b hb × ℂ =>
        originalSpinAssociatedClass c a b hb p.1 p.2) :=
  (originalSpinAssociatedClass_isQuotientMap c a b hb).continuous

/-- The geometric ORIGINAL associated sign-line projection to
C/(Z+tau Z) is CONTINUOUS, descended from the old actual physical
covering quotient map via the proved sign-deck invariance. -/
theorem originalSpinAssociatedProjection_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous (originalSpinAssociatedProjection c a b hb) := by
  apply (originalSpinAssociatedClass_isQuotientMap c a b hb).continuous_iff.mpr
  have hpoint :
      originalSpinAssociatedProjection c a b hb ∘
        (fun p : OriginalSpinPhysicalCover c a b hb × ℂ =>
          originalSpinAssociatedClass c a b hb p.1 p.2) =
      (fun p : OriginalSpinPhysicalCover c a b hb × ℂ =>
        originalCoverPhysicalToBaseHom c a b hb p.1) := by
    funext p
    exact originalSpinAssociatedProjection_class c a b hb p.1 p.2
  rw [hpoint]
  exact (originalCoverPhysicalToBaseHom_continuous c a b hb).comp
    continuous_fst

/-- The Hermitian norm on the ORIGINAL sign-associated quotient
is continuous in the CANONICAL total-space quotient topology.
The proof uses the actual sign-equivariant representation
|[x,v]|=|v| and quotient universal property; no desired metric
value or frame normalization is postulated. -/
theorem originalSpinAssociatedFibreNorm_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous (originalSpinAssociatedFibreNorm c a b hb) := by
  apply (originalSpinAssociatedClass_isQuotientMap c a b hb).continuous_iff.mpr
  have hpoint :
      originalSpinAssociatedFibreNorm c a b hb ∘
        (fun p : OriginalSpinPhysicalCover c a b hb × ℂ =>
          originalSpinAssociatedClass c a b hb p.1 p.2) =
      (fun p : OriginalSpinPhysicalCover c a b hb × ℂ =>
        ‖p.2‖) := by
    funext p
    exact originalSpinAssociatedFibreNorm_class c a b hb p.1 p.2
  rw [hpoint]
  exact continuous_norm.comp continuous_snd

/-- A genuinely CONTINUOUS section of the ACTUAL topological
associated sign-line quotient over the original complex-period
base, whose projection is the identity. Unlike a set-theoretic
section this has a real continuity requirement. -/
structure OriginalSpinContinuousAssociatedSection
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) where
  toFun : C(OriginalSpinGeometricBase a b hb,
    OriginalSpinAssociatedTotal c a b hb)
  over : ∀ y,
    originalSpinAssociatedProjection c a b hb (toFun y) = y

/-- The original deck-odd DESCENT is automatically continuous
because the physical covering is a QUOTIENT MAP. Composing
the set-theoretic associated section with the TRUE covering P
produces exactly the continuous class map x->[x,f(x)].

The proof does NOT assume that the arbitrarily chosen global
representatives used by the set-level descent are continuous. -/
theorem OriginalSpinContinuousOdd.associatedSection_continuous
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb) :
    Continuous (f.associatedSection.toFun) := by
  have hquot := originalCoverPhysicalToBase_isQuotientMap c a b hb
  apply hquot.continuous_iff.mpr
  have hpoint :
      f.associatedSection.toFun ∘
        (originalCoverPhysicalToBaseHom c a b hb) =
      (fun x : OriginalSpinPhysicalCover c a b hb =>
        originalSpinAssociatedClass c a b hb x (f.toFun x)) := by
    funext x
    exact originalSpinAssociatedSectionOfOdd_at_cover c a b hb f.toOdd x
  rw [hpoint]
  exact (originalSpinAssociatedClass_continuous c a b hb).comp
    (continuous_id.prodMk f.toFun.continuous)

/-- A CONTINUOUS physical-cover odd function determines an
ACTUAL CONTINUOUS associated sign-line section on the original
elliptic torus, not merely an odd Fourier coefficient list. -/
noncomputable def OriginalSpinContinuousOdd.toContinuousSection
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb) :
    OriginalSpinContinuousAssociatedSection c a b hb where
  toFun := ⟨f.associatedSection.toFun,f.associatedSection_continuous⟩
  over := f.associatedSection.over

/-- ANY continuous section of the genuine geometric quotient
has a continuous BASE Hermitian squared fibre norm. The proof
uses the separately obtained actual total-space continuous
fibre norm; it does NOT use a local frame/trivialization. -/
theorem OriginalSpinContinuousAssociatedSection.normSq_continuous
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (s : OriginalSpinContinuousAssociatedSection c a b hb) :
    Continuous (fun y : OriginalSpinGeometricBase a b hb =>
      ENNReal.ofReal
        ((originalSpinAssociatedFibreNorm c a b hb (s.toFun y))^2)) := by
  exact ENNReal.continuous_ofReal.comp
    (((originalSpinAssociatedFibreNorm_continuous c a b hb).comp
      s.toFun.continuous).pow 2)

section Measurability

local instance originalTopologicalLineBaseMeasurable
    (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinGeometricBase a b hb) := borel _

local instance originalTopologicalLineBaseBorel
    (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinGeometricBase a b hb) := ⟨rfl⟩

/-- The old J09d2 normalized spin L2 measurability condition is
therefore AUTOMATIC for every continuous associated-line section,
irrespective of its choice of representatives on the physical
cover. -/
theorem OriginalSpinContinuousAssociatedSection.normSq_aemeasurable
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (s : OriginalSpinContinuousAssociatedSection c a b hb) :
    AEMeasurable
      (fun y : OriginalSpinGeometricBase a b hb =>
        ENNReal.ofReal
          ((originalSpinAssociatedFibreNorm c a b hb (s.toFun y))^2))
      (flatComplexQuotientArea a b hb.ne') :=
  s.normSq_continuous.measurable.aemeasurable

end Measurability

end ArithCoh.Jorgenson.ForwardFlatTorus
