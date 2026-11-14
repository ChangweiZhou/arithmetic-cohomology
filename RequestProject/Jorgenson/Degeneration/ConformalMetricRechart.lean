module
public import RequestProject.Jorgenson.Degeneration.ConformalMetricRead

/-! Transport of the SAME conformal metric to a compatible covering atlas.
Local equality with every original chart produces smoothness, positivity and
the new tensor law; none is supplied as a metric comparison premise. -/
@[expose] public noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Conformal
open Plumbing
variable {M ι κ : Type*} [TopologicalSpace M]
variable {c : ι → OpenPartialHomeomorph M ℂ} (A : AtlasMetric c)
variable (d : κ → OpenPartialHomeomorph M ℂ)
variable (hhol : ∀ i j, transition (Sum.elim c d) i j ∈ complexGroupoid)
include hhol

theorem AtlasMetric.readWeight_smooth (i : κ) :
    ContDiffOn ℝ ∞ (A.readWeight d i) (d i).target := by
  intro z hz
  let p := (d i).symm z
  let k := (A.cover p).choose
  have hk : p ∈ (c k).source := (A.cover p).choose_spec
  let T := transition (Sum.elim c d) (.inr i) (.inl k)
  have hzT : z ∈ T.source := ⟨hz,hk⟩
  have ht := groupoid_contDiff (hhol (.inr i) (.inl k))
  have htR : ContDiffOn ℝ ∞ T T.source := ht.restrict_scalars ℝ
  have hd : ContDiffOn ℝ ∞ (deriv T) T.source :=
    (ht.deriv_of_isOpen T.open_source (by rfl)).restrict_scalars ℝ
  have hn : ContDiffOn ℝ ∞ (fun w => Complex.normSq (deriv T w)) T.source := by
    simpa only [Complex.normSq_eq_norm_sq] using hd.norm_sq ℂ
  have hw : ContDiffOn ℝ ∞ (fun w => A.weight k (T w)) T.source :=
    (A.smooth k).comp htR (fun w hw => (T.map_source hw).1)
  have hh := hn.mul hw
  have he : A.readWeight d i =ᶠ[𝓝 z]
      (fun w => Complex.normSq (deriv T w) * A.weight k (T w)) := by
    filter_upwards [T.open_source.mem_nhds hzT] with w hw
    exact A.readWeight_eq d hhol i hw.1 k hw.2
  exact ((hh.contDiffAt (T.open_source.mem_nhds hzT)).congr_of_eventuallyEq he).contDiffWithinAt

theorem AtlasMetric.readWeight_transform (i j : κ) {z : ℂ}
    (hz : z ∈ (transition d i j).source) :
    A.readWeight d i z = Complex.normSq (deriv (transition d i j) z) *
      A.readWeight d j (transition d i j z) := by
  let C := Sum.elim c d
  let p := (d i).symm z
  let k := (A.cover p).choose
  have hk : p ∈ (c k).source := (A.cover p).choose_spec
  have hpj : p ∈ (d j).source := hz.2
  have hzj : transition d i j z ∈ (d j).target := (d j).map_source hpj
  have hp : (d j).symm (transition d i j z) = p := (d j).left_inv hpj
  have hzK : z ∈ (transition C (.inr i) (.inl k)).source := ⟨hz.1,hk⟩
  have hcoc := transition_deriv_cocycle C hhol (.inr i) (.inr j) (.inl k) hz hzK
  have hk' : (d j).symm (transition d i j z) ∈ (c k).source := hp ▸ hk
  rw [A.readWeight_eq d hhol i hz.1 k hk,A.readWeight_eq d hhol j hzj k hk']
  change deriv (transition C (.inr i) (.inl k)) z =
    deriv (transition C (.inr j) (.inl k)) (transition d i j z) * deriv (transition d i j) z at hcoc
  rw [hcoc,Complex.normSq_mul,hp]
  ring

def AtlasMetric.rechart (hcover : ∀ p : M, ∃ i, p ∈ (d i).source) : AtlasMetric d where
  cover := hcover
  holomorphic i j := hhol (.inr i) (.inr j)
  weight := A.readWeight d
  smooth := A.readWeight_smooth d hhol
  positive i z hz := A.readWeight_positive d hhol i hz
  transform i j z hz := A.readWeight_transform d hhol i j hz

end ArithCoh.Jorgenson.Degeneration.Conformal
