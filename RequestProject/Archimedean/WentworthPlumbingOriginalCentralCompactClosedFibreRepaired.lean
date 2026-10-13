module

public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralExtendedProjectionHolomorphicRepaired
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralMarkedNodeTopology
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralTopologyWithCores
public import Mathlib.Topology.Compactness.Compact

set_option autoImplicit false

/-!
# ACTUAL CENTRAL t=0 FIBRE OF THE REPAIRED ORIGINAL FAMILY IS CLOSED AND COMPACT

The real original Wentworth separating smoothing now has
SOURCE-CANDIDATE full complex-analytic ℂ² total-space charts in
the CORRECTED five-source gluing topology, and the literal original
projection t is jointly holomorphic on every true source chart.

Properness of a family across t=0 is NOT implied by individual
compact fibres or by earlier compact-preimage properness over D*.
The first useful remaining topological input is an exact description
of the central fibre WITH THE CORRECTED total-space topology.

We prove the actual inverse image of complex zero under the TRUE
extended original parameter is LITERALLY the set-theoretic image of
the previous original central two-full-curve marked-point Quot:
  {x : ExtendedPoints | extendedParameter(x)=0}
    = range(centralIntoExtended).

The OLD noncentral original sewn t-family contains no zero parameter
by its literal admissible condition. Every old central Quot point has
parameter exactly zero, and no other new abstract point exists.

The central real t=0 subset is CLOSED in the corrected total topology
because the extended original parameter is CONTINUOUS there and
the singleton {0} is closed in the actual complex line.

It is also COMPACT: both unchanged original projective complex curves
are source-proved compact, so their primitive central marked Quot is
source-proved compact, and the literal central inclusion is continuous
in the CORRECTED topology. A continuous image of that compact original
central point space is compact in the real extended family.

Finally every original complex parameter in the FULL smoothing disk
occurs as an actual original sewn point: a physical old point for
nonzero t, the original marked central node at t=0. Thus this is an
actual family over the intended full disk rather than an empty or
formal t-index.

These results are NOT proof that the full projection is PROPER:
compact preimages of compact base subsets ACCUMULATING at t=0,
and total-space Hausdorffness, remain independent open gaps.
Compact/Hausdorff analytic structure on the induced central fibre
and local ring ℂ{z,w}/(zw) are also still open.

SOURCE ONLY, no Lean/lake compilation, GitHub CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
variable {a0 : ℝ} (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance trueRepairedCentralTopology :
    TopologicalSpace P.CentralPoints := P.centralTopology
local instance trueRepairedTotalTopology :
    TopologicalSpace P.ExtendedPoints :=
  P.extendedTotalTopologyWithCores

/-- The ACTUAL original central fibre t=0 in the repaired relative
topology consists of EXACTLY the unchanged two full original
projective curves' marked-node primitive Quot classes. -/
theorem OriginalFixedTwoCurvePlumbing.extendedZeroFibre_eq_originalCentral :
    {y : P.ExtendedPoints | P.extendedParameter y = 0} =
      Set.range P.centralIntoExtended := by
  ext y
  constructor
  · intro hy
    cases y with
    | inl x =>
      have ht : x.1.val = 0 := hy
      exact False.elim (x.1.property.1 ht)
    | inr c =>
      exact ⟨c,rfl⟩
  · rintro ⟨c,rfl⟩
    rfl

/-- The entire central ORIGINAL projective-curve marked Quot
fibre is CLOSED inside the same repaired global family,
because the actual complex smoothing parameter is continuous
in the correct five-source topology. -/
theorem OriginalFixedTwoCurvePlumbing.extendedZeroFibre_isClosed_repaired :
    IsClosed {y : P.ExtendedPoints | P.extendedParameter y = 0} := by
  change IsClosed
    (P.extendedParameter ⁻¹' ({0} : Set ℂ))
  exact isClosed_singleton.preimage
    P.extendedParameter_continuous_repaired

/-- The ENTIRE t=0 original marked two-curve central fibre is
COMPACT in the actual corrected t-varying total topology:
it is the continuous image of the pre-existing compact
original marked Quot of TWO unchanged compact projective
smooth complex-fibre curves. -/
theorem OriginalFixedTwoCurvePlumbing.extendedZeroFibre_isCompact_repaired :
    IsCompact {y : P.ExtendedPoints | P.extendedParameter y = 0} := by
  letI : CompactSpace P.CentralPoints := P.central_compactSpace
  have hImage : IsCompact (Set.range P.centralIntoExtended) := by
    have h := (isCompact_univ :
      IsCompact (Set.univ : Set P.CentralPoints)).image
        P.centralIntoExtended_continuous_repaired
    simpa only [Set.image_univ] using h
  rw [P.extendedZeroFibre_eq_originalCentral]
  exact hImage

/-- The actual full complex parameter disk contains no fake values:
EVERY nonzero parameter has an old original physically sewn
compact-curve point; zero has the TRUE original marked-node point. -/
theorem OriginalFixedTwoCurvePlumbing.extendedParameter_surjective_to_fullDisk
    (t : P.FullParameter) :
    ∃ y : P.ExtendedPoints, P.extendedParameter y = t.val := by
  by_cases ht : t.val = 0
  · refine ⟨Sum.inr P.centralNode,?_⟩
    exact ht.symm
  · let u : P.Parameter := ⟨t.val,⟨ht,t.property⟩⟩
    obtain ⟨x,hx⟩ :=
      P.parameterProjection_surjective_to_disk u
    refine ⟨Sum.inl x,?_⟩
    exact hx

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
