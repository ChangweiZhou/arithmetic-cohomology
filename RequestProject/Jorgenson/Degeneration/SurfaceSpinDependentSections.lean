module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinTransitionProperties

/-! Genuine dependent-bundle sections reconstructed from the actual spin
coordinate data. The chart values agree in EVERY native bundle trivialization;
local continuity produces continuity into the actual bundle total space. -/
@[expose] public noncomputable section
open Set Topology Bundle
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface
variable {M : Type*} [TopologicalSpace M] {S : FiniteHolAtlas M} (P : SpinAtlas S)
variable (C : VectorBundleCore ℂ M ℂ S.ι)

def spinDependentSection (f : S.ι → M → ℂ) : ∀ p, C.Fiber p :=
  fun p => f (C.indexAt p) p

theorem spinDependentSection_coordinate
    (hb : ∀ i, C.baseSet i = (S.chart i).source)
    (hm : ∀ i j p, p ∈ (S.chart i).source ∩ (S.chart j).source →
      ∀ v, C.coordChange i j p v = P.change i j p * v)
    (f : S.ι → M → ℂ)
    (hf : ∀ i j p, p ∈ (S.chart i).source ∩ (S.chart j).source →
      f j p = P.change i j p * f i p)
    (i : S.ι) (p : M) (hp : p ∈ (S.chart i).source) :
    C.coordChange (C.indexAt p) i p (spinDependentSection C f p) = f i p := by
  let j := C.indexAt p
  have hj : p ∈ (S.chart j).source := by rw [← hb j]; exact C.mem_baseSet_at p
  change C.coordChange j i p (f j p) = _
  rw [hm j i p ⟨hj,hp⟩,hf i j p ⟨hp,hj⟩,← mul_assoc,P.change_inverse i j p ⟨hp,hj⟩,one_mul]

theorem spinDependentSection_localTriv
    (hb : ∀ i, C.baseSet i = (S.chart i).source)
    (hm : ∀ i j p, p ∈ (S.chart i).source ∩ (S.chart j).source →
      ∀ v, C.coordChange i j p v = P.change i j p * v)
    (f : S.ι → M → ℂ)
    (hf : ∀ i j p, p ∈ (S.chart i).source ∩ (S.chart j).source →
      f j p = P.change i j p * f i p)
    (i : S.ι) (p : M) (hp : p ∈ (S.chart i).source) :
    (C.localTriv i) ⟨p,spinDependentSection C f p⟩ = (p,f i p) := by
  rw [VectorBundleCore.localTriv_apply]
  exact congrArg (fun z : ℂ => (p,z)) (spinDependentSection_coordinate P C hb hm f hf i p hp)

theorem spinDependentSection_continuous
    (hb : ∀ i, C.baseSet i = (S.chart i).source)
    (hm : ∀ i j p, p ∈ (S.chart i).source ∩ (S.chart j).source →
      ∀ v, C.coordChange i j p v = P.change i j p * v)
    (f : S.ι → M → ℂ)
    (hf : ∀ i j p, p ∈ (S.chart i).source ∩ (S.chart j).source →
      f j p = P.change i j p * f i p)
    (hc : ∀ i, ContinuousOn (f i) (S.chart i).source) :
    Continuous (fun p : M => (⟨p,spinDependentSection C f p⟩ : C.TotalSpace)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let i := C.indexAt p
  have hi : C.baseSet i ∈ 𝓝 p := (C.isOpen_baseSet i).mem_nhds (C.mem_baseSet_at p)
  refine ((C.localTrivAt p).toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left ?_).2 ?_
  · exact hi
  · change ContinuousAt (fun q : M => (q,C.coordChange (C.indexAt q) i q
      (spinDependentSection C f q))) p
    apply continuousAt_id.prodMk
    have hci := hc i
    have hcoord : ContinuousOn (fun q => C.coordChange (C.indexAt q) i q
        (spinDependentSection C f q)) (S.chart i).source :=
      hci.congr (fun q hq => spinDependentSection_coordinate P C hb hm f hf i q hq)
    rw [hb i] at hi
    exact hcoord.continuousAt hi

end ArithCoh.Jorgenson.Degeneration.SpinGeometry
