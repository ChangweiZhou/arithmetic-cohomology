module

public import RequestProject.Archimedean.CommonPrincipalPoint
public import RequestProject.Archimedean.PrincipalAffinePoints

/-!
# The global topology from actual affine complex points

The topology on the rigid genuine-point wrapper is final for the actual
inclusions from all affine opens, with their established complex evaluation
topologies. Common principal refinements prove that these inclusions are
open embeddings, including openness of the images of arbitrary analytic
open subsets. No smoothness, finite type, separatedness, or properness is
assumed. This module does not construct a charted space or assert separation,
countability, or compactness.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Topology

namespace ArithCoh.Archimedean

variable {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ))

namespace GlobalSchemePoint

/-- The final topology for all genuine affine-open point inclusions. -/
instance instTopologicalSpace : TopologicalSpace (GlobalSchemePoint f) :=
  ⨆ U : X.affineOpens,
    TopologicalSpace.coinduced (AffineSchemePoint.toGlobalPoint f U.val) inferInstance

/-- Global openness is exactly openness on every actual affine point space. -/
theorem isOpen_iff (S : Set (GlobalSchemePoint f)) :
    IsOpen S ↔ ∀ U : X.affineOpens,
      IsOpen (AffineSchemePoint.toGlobalPoint f U.val ⁻¹' S) := by
  change IsOpen[⨆ U : X.affineOpens,
    TopologicalSpace.coinduced (AffineSchemePoint.toGlobalPoint f U.val) inferInstance] S ↔ _
  simp only [isOpen_iSup_iff, isOpen_coinduced]

/-- A map out of global points is continuous exactly when each affine restriction is. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] (g : GlobalSchemePoint f → T) :
    Continuous g ↔ ∀ U : X.affineOpens,
      Continuous (g ∘ AffineSchemePoint.toGlobalPoint f U.val) := by
  change Continuous[⨆ U : X.affineOpens,
    TopologicalSpace.coinduced (AffineSchemePoint.toGlobalPoint f U.val) inferInstance,
    inferInstance] g ↔ _
  simp only [continuous_iSup_dom, continuous_coinduced_dom]

end GlobalSchemePoint

namespace AffineSchemePoint

variable {U V : X.Opens}

/-- The actual inclusion from any affine point space is continuous. -/
theorem continuous_toGlobalPoint (hU : IsAffineOpen U) :
    Continuous (toGlobalPoint f U) := by
  apply continuous_def.mpr
  intro S hS
  exact (GlobalSchemePoint.isOpen_iff f S).mp hS ⟨U, hU⟩

private theorem isOpenEmbedding_mapOfLE_of_basicOpen_eq
    (hU : IsAffineOpen U) (s : Γ(X, U)) (i : V ≤ U) (hV : V = X.basicOpen s) :
    IsOpenEmbedding (mapOfLE f i) := by
  subst V
  exact isOpenEmbedding_mapOfLE_basicOpen f hU s

/-- An arbitrary analytic-open subset of one affine point space has open pullback
along every other affine inclusion. The proof uses actual common principal points. -/
theorem isOpen_preimage_image_toGlobalPoint
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (S : Set (AffineSchemePoint f U)) (hS : IsOpen S) :
    IsOpen (toGlobalPoint f V ⁻¹' (toGlobalPoint f U '' S)) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro pV hpV
  obtain ⟨pU, hpU, hp⟩ := hpV
  have hp' : pU.1 ≫ U.ι = pV.1 ≫ V.ι :=
    congrArg (fun p : GlobalSchemePoint f => p.point.val) hp
  obtain ⟨W, iU, iV, a, b, hWU, hWV, q, hqU, hqV⟩ :=
    exists_commonPrincipal_pointLift f hU hV pU pV hp'
  have hiV : IsOpenEmbedding (mapOfLE f iV) :=
    isOpenEmbedding_mapOfLE_of_basicOpen_eq f hV b iV hWV
  refine ⟨mapOfLE f iV '' (mapOfLE f iU ⁻¹' S), ?_, ?_, ?_⟩
  · rintro p ⟨r, hr, rfl⟩
    change toGlobalPoint f V (mapOfLE f iV r) ∈ toGlobalPoint f U '' S
    refine ⟨mapOfLE f iU r, hr, ?_⟩
    simp only [toGlobalPoint_mapOfLE]
  · exact hiV.isOpenMap _ (hS.preimage (continuous_mapOfLE f iU))
  · refine ⟨q, ?_, hqV⟩
    change mapOfLE f iU q ∈ S
    rwa [hqU]

/-- Every analytic-open subset of an affine point space has open global image. -/
theorem isOpenMap_toGlobalPoint (hU : IsAffineOpen U) :
    IsOpenMap (toGlobalPoint f U) := by
  intro S hS
  apply (GlobalSchemePoint.isOpen_iff f _).mpr
  intro V
  exact isOpen_preimage_image_toGlobalPoint f hU V.property S hS

/-- Each actual affine inclusion identifies its evaluation topology with an open
subspace of the global point topology. -/
theorem isOpenEmbedding_toGlobalPoint (hU : IsAffineOpen U) :
    IsOpenEmbedding (toGlobalPoint f U) :=
  IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_toGlobalPoint f hU) (toGlobalPoint_injective f U)
    (isOpenMap_toGlobalPoint f hU)

/-- The image of an actual affine open is open in the global analytic topology. -/
theorem isOpen_range_toGlobalPoint (hU : IsAffineOpen U) :
    IsOpen (Set.range (toGlobalPoint f U)) :=
  (isOpenEmbedding_toGlobalPoint f hU).isOpen_range

end AffineSchemePoint

end ArithCoh.Archimedean
