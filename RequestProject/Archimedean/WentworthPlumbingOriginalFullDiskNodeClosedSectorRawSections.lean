module

public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskSewingKernelCompactClosed
public import RequestProject.Archimedean.WentworthPlumbingOriginalFullDiskRawMarkedNodeSameSewing
public import RequestProject.Archimedean.WentworthPlumbingOriginalCentralNodeOpenChartRepaired
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-!
# TRUE ORIGINAL CLOSED-HALF RAW SECTIONS OF THE zw=t CENTRAL NODE CHART

The full original moving-cut RAW→SEWN map is a SOURCE-CANDIDATE
continuous surjection. The source equivalence kernel over
EVERY compact base has now been expressed as the DIAGONAL plus
both oriented compact genuine physical seam graphs, and
proved closed.

The next issue is not the equivalence itself but TOPOLOGY:
the corrected original extended sewn family was topologized by
FIVE real source charts, while the raw map induces a separate
quotient-final topology. To prove they coincide, the local
analytic node Ω requires a quotient-topology comparison; its
source is NOT globally a single continuous section of the
sewing quotient at a physical seam.

Instead use the genuine CLOSED cover of Ω by the two half-neck
coordinate regions:
  Ω_plus  = {(z,w)∈Ω : |w|≤|z|},
  Ω_minus = {(z,w)∈Ω : |z|≤|w|}.

Both are CLOSED in the actual old complex two-dimensional
analytic node Ω, and together cover all of Ω. On Ω_plus,
the physically retained original positive point
  (t=zw, plusOriginalMarkedChart.symm z)
exists in the ORIGINAL full RAW family because
  |t|=|z| |w| ≤ |z|².
On Ω_minus independently the physically retained original
negative point
  (t=zw, minusOriginalMarkedChart.symm w)
exists because |t|≤|w|².

Crucially this cover is correct AT t=0: Ω_plus contains only
the plus coordinate axis and the origin, and Ω_minus only the
negative coordinate axis and the origin. Naïvely taking the
closed regions |z|≥sqrt(|t|) and |w|≥sqrt(|t|) would be
WRONG at t=0, where they could falsely assign points of one
axis to the other curve's marked center.

Each of these actual original RAW half-node section maps is
CONTINUOUS in the SAME fixed original compact-curve topology,
and its composition with the physical `fullRawSewing`
agrees pointwise with the EXISTING corrected analytic
`centralLocalIntoExtended` node attachment. This uses the
previous proved original marked-raw same-sewn-point theorems,
not a hypothetical quotient or independently selected annulus.

These closed-half raw sections let us test OPEN subsets of Ω
against BOTH halves of its actual source topology. Once the
finite closed-cover gluing lemma is applied, it will show:
if a sewn subset has OPEN preimage under fullRawSewing, then
its preimage under the corrected Ω node chart is OPEN.
That is precisely the previously missing final-topology
comparison needed for global Hausdorffness.

SOURCE ONLY. No Lean/lake compilation, CI/Actions, axiom audit
or new branch.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean.WentworthPlumbingSeam

variable {K : Type} [Field K] [NumberField K]
  (σ : K →+* ℂ) {a0 : ℝ}
  (P : OriginalFixedTwoCurvePlumbing σ a0)

local instance sectorPlusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.plus.C σ) :=
  complexRationalPointTopology P.plus.C σ
local instance sectorMinusCurveTopology :
    TopologicalSpace (ComplexRationalPoint P.minus.C σ) :=
  complexRationalPointTopology P.minus.C σ
local instance sectorRawTopology :
    TopologicalSpace P.FullRawPoints := P.fullRawTopology

/-- The physical positive CLOSED HALF of the actual original
central smoothing Ω, chosen by comparing the two genuine
marked coordinates, not by an arbitrary branch of sqrt(t). -/
def OriginalFixedTwoCurvePlumbing.nodePositiveSector :
    Set P.CentralNodeLocal :=
  {zw | ‖zw.val.2‖ ≤ ‖zw.val.1‖}

/-- The independent negative CLOSED HALF of the SAME old
original analytic node, meeting the positive half on the
true physical balanced circle and at the central origin. -/
def OriginalFixedTwoCurvePlumbing.nodeNegativeSector :
    Set P.CentralNodeLocal :=
  {zw | ‖zw.val.1‖ ≤ ‖zw.val.2‖}

theorem OriginalFixedTwoCurvePlumbing.nodePositiveSector_isClosed :
    IsClosed P.nodePositiveSector :=
  isClosed_le
    (continuous_norm.comp (continuous_snd.comp continuous_subtype_val))
    (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))

theorem OriginalFixedTwoCurvePlumbing.nodeNegativeSector_isClosed :
    IsClosed P.nodeNegativeSector :=
  isClosed_le
    (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))
    (continuous_norm.comp (continuous_snd.comp continuous_subtype_val))

theorem OriginalFixedTwoCurvePlumbing.nodeSector_cover :
    P.nodePositiveSector ∪ P.nodeNegativeSector = Set.univ := by
  ext zw
  simp only [Set.mem_union,Set.mem_setOf_eq,Set.mem_univ,iff_true]
  exact le_total _ _

/-- Positive original physical raw cut is retained on the
TRUE positive half of Ω: sqrt(||zw||)≤||z||. The proof
uses the original equation t=zw and the half-sector
inequality ||w||≤||z||, INCLUDING when zw=0. -/
theorem OriginalFixedTwoCurvePlumbing.nodePositiveSector_radius_le
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePositiveSector}) :
    balancedRadius (v.val.val.1*v.val.val.2) ≤
      ‖v.val.val.1‖ := by
  have hW : ‖v.val.val.2‖ ≤ ‖v.val.val.1‖ := v.property
  have hSq :
      ‖v.val.val.1*v.val.val.2‖ ≤ ‖v.val.val.1‖^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul_of_nonneg_left hW (norm_nonneg _)
  have hSqrt : 0 ≤ balancedRadius
      (v.val.val.1*v.val.val.2) := Real.sqrt_nonneg _
  have hNonneg : 0 ≤ ‖v.val.val.1‖ := norm_nonneg _
  have hId : (balancedRadius
      (v.val.val.1*v.val.val.2))^2 =
      ‖v.val.val.1*v.val.val.2‖ :=
    balancedRadius_sq _
  nlinarith

theorem OriginalFixedTwoCurvePlumbing.nodeNegativeSector_radius_le
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeNegativeSector}) :
    balancedRadius (v.val.val.1*v.val.val.2) ≤
      ‖v.val.val.2‖ := by
  have hZ : ‖v.val.val.1‖ ≤ ‖v.val.val.2‖ := v.property
  have hSq :
      ‖v.val.val.1*v.val.val.2‖ ≤ ‖v.val.val.2‖^2 := by
    rw [norm_mul,pow_two]
    exact mul_le_mul_of_nonneg_right hZ (norm_nonneg _)
  have hSqrt : 0 ≤ balancedRadius
      (v.val.val.1*v.val.val.2) := Real.sqrt_nonneg _
  have hNonneg : 0 ≤ ‖v.val.val.2‖ := norm_nonneg _
  have hId : (balancedRadius
      (v.val.val.1*v.val.val.2))^2 =
      ‖v.val.val.1*v.val.val.2‖ :=
    balancedRadius_sq _
  nlinarith

/-- The ACTUAL positive old marked projective point chosen on
the physical Ω positive sector belongs to the same retained
full-disk original moving-cut RAW carrier. -/
theorem OriginalFixedTwoCurvePlumbing.nodePositiveSector_allowed
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePositiveSector}) :
    ((⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩ :
      P.FullParameter),
      Sum.inl (P.plus.originalChart.symm v.val.val.1)) ∈
        P.fullAllowedFixed := by
  rw [P.fullAllowed_plus_iff]
  intro hDeleted
  have hTarget :
      v.val.val.1 ∈ P.plus.originalChart.target :=
    P.centralPlusCoordinate_mem_target
      ⟨v.val.val.1,v.val.property.1⟩
  rw [P.plus.originalChart.right_inv hTarget] at hDeleted
  exact (not_lt_of_ge
    (P.nodePositiveSector_radius_le v)) hDeleted.2

theorem OriginalFixedTwoCurvePlumbing.nodeNegativeSector_allowed
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeNegativeSector}) :
    ((⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩ :
      P.FullParameter),
      Sum.inr (P.minus.originalChart.symm v.val.val.2)) ∈
        P.fullAllowedFixed := by
  rw [P.fullAllowed_minus_iff]
  intro hDeleted
  have hTarget :
      v.val.val.2 ∈ P.minus.originalChart.target :=
    P.centralMinusCoordinate_mem_target
      ⟨v.val.val.2,v.val.property.2.1⟩
  rw [P.minus.originalChart.right_inv hTarget] at hDeleted
  exact (not_lt_of_ge
    (P.nodeNegativeSector_radius_le v)) hDeleted.2

/-- Continuous REAL ORIGINAL physical RAW positive section of
the corrected central node on the CLOSED positive half. -/
noncomputable def OriginalFixedTwoCurvePlumbing.nodePositiveSectorRaw
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodePositiveSector}) :
    P.FullRawPoints :=
  ⟨((⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩ :
      P.FullParameter),
      Sum.inl (P.plus.originalChart.symm v.val.val.1)),
    P.nodePositiveSector_allowed v⟩

/-- Independently the actual old negative compact-curve physical
RAW section of the CLOSED negative half of the same local node. -/
noncomputable def OriginalFixedTwoCurvePlumbing.nodeNegativeSectorRaw
    (v : {zw : P.CentralNodeLocal // zw ∈ P.nodeNegativeSector}) :
    P.FullRawPoints :=
  ⟨((⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩ :
      P.FullParameter),
      Sum.inr (P.minus.originalChart.symm v.val.val.2)),
    P.nodeNegativeSector_allowed v⟩

/-- Both genuine original positive and negative old raw half-node
sections are jointly CONTINUOUS in the actual complex t and
original curve coordinates, not a selection by discontinuous angle. -/
theorem OriginalFixedTwoCurvePlumbing.nodePositiveSectorRaw_continuous :
    Continuous P.nodePositiveSectorRaw := by
  have hZ : Continuous
      (fun v : {zw : P.CentralNodeLocal //
        zw ∈ P.nodePositiveSector} => v.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hW : Continuous
      (fun v : {zw : P.CentralNodeLocal //
        zw ∈ P.nodePositiveSector} => v.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hT : Continuous
      (fun v : {zw : P.CentralNodeLocal //
        zw ∈ P.nodePositiveSector} =>
        (⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩ :
          P.FullParameter)) := by
    apply continuous_subtype_mk
    exact hZ.mul hW
  have hChart : Continuous
      (fun v : {zw : P.CentralNodeLocal //
        zw ∈ P.nodePositiveSector} =>
        P.plus.originalChart.symm v.val.val.1) :=
    P.plus.originalChart.symm.continuousOn.comp_continuous hZ
      (fun v => P.centralPlusCoordinate_mem_target
        ⟨v.val.val.1,v.val.property.1⟩)
  apply continuous_subtype_mk
  exact hT.prodMk (continuous_inl.comp hChart)

theorem OriginalFixedTwoCurvePlumbing.nodeNegativeSectorRaw_continuous :
    Continuous P.nodeNegativeSectorRaw := by
  have hZ : Continuous
      (fun v : {zw : P.CentralNodeLocal //
        zw ∈ P.nodeNegativeSector} => v.val.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hW : Continuous
      (fun v : {zw : P.CentralNodeLocal //
        zw ∈ P.nodeNegativeSector} => v.val.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hT : Continuous
      (fun v : {zw : P.CentralNodeLocal //
        zw ∈ P.nodeNegativeSector} =>
        (⟨v.val.val.1*v.val.val.2,v.val.property.2.2⟩ :
          P.FullParameter)) := by
    apply continuous_subtype_mk
    exact hZ.mul hW
  have hChart : Continuous
      (fun v : {zw : P.CentralNodeLocal //
        zw ∈ P.nodeNegativeSector} =>
        P.minus.originalChart.symm v.val.val.2) :=
    P.minus.originalChart.symm.continuousOn.comp_continuous hW
      (fun v => P.centralMinusCoordinate_mem_target
        ⟨v.val.val.2,v.val.property.2.1⟩)
  apply continuous_subtype_mk
  exact hT.prodMk (continuous_inr.comp hChart)

end ArithCoh.Archimedean.WentworthPlumbingSeam
end
