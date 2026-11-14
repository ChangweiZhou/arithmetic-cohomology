module
public import RequestProject.Jorgenson.Degeneration.ContinuousSpinSquareHolomorphic

/-! Continuous cocycles with the actual canonical square law produce
holomorphic spin atlas data on the same finite complex surface atlas. -/
@[expose] public noncomputable section
open Set Topology
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface Conformal
variable {M : Type*} [TopologicalSpace M] (S : FiniteHolAtlas M)

def spinAtlasOfContinuousSquare (a : S.ι → S.ι → M → ℂ)
    (hc : ∀ i j, ContinuousOn (a i j) ((S.chart i).source ∩ (S.chart j).source))
    (hs : ∀ i x, x ∈ (S.chart i).source → a i i x = 1)
    (hm : ∀ i j k x, x ∈ (S.chart i).source ∩ (S.chart j).source ∩ (S.chart k).source →
      a j k x * a i j x = a i k x)
    (hq : ∀ i j x, x ∈ (S.chart i).source ∩ (S.chart j).source →
      a i j x ^ 2 = deriv (transition S.chart j i) ((S.chart j) x)) : SpinAtlas S where
  change := a
  self := hs
  comp := hm
  square := hq
  holomorphic := by
    intro i j
    let U := (transition S.chart j i).source
    have hu : IsOpen U := (transition S.chart j i).open_source
    have hc' : ContinuousOn (fun z => a i j ((S.chart j).symm z)) U :=
      (hc i j).comp ((S.chart j).continuousOn_symm.mono (fun _ hz => hz.1))
        (fun z hz => ⟨hz.2,(S.chart j).map_target hz.1⟩)
    have hn : ∀ z ∈ U, a i j ((S.chart j).symm z) ≠ 0 := by
      intro z hz hz0
      have hp := hm i j i ((S.chart j).symm z)
        ⟨⟨hz.2,(S.chart j).map_target hz.1⟩,hz.2⟩
      rw [hz0,mul_zero] at hp
      have hh : a i i ((S.chart j).symm z) = 1 := hs i _ hz.2
      exact zero_ne_one (hp.trans hh)
    have hd : ContDiffOn ℂ 1 (deriv (transition S.chart j i)) U :=
      (groupoid_contDiff (S.holo j i)).deriv_of_isOpen hu (by exact WithTop.coe_le_coe.mpr le_top)
    apply differentiableOn_of_continuous_square hu hc' hn (hd.differentiableOn (by norm_num))
    intro z hz
    have hh := hq i j ((S.chart j).symm z) ⟨hz.2,(S.chart j).map_target hz.1⟩
    rwa [(S.chart j).right_inv hz.1] at hh

end ArithCoh.Jorgenson.Degeneration.SpinGeometry
