module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinAtlas
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual spin coordinate changes are nonzero and holomorphic in either original chart. -/
@[expose] public noncomputable section
open Set
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface Conformal
universe u
variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
namespace SpinAtlas
variable (P : SpinAtlas S)

theorem change_inverse (i j : S.ι) (x : M)
    (hx : x ∈ (S.chart i).source ∩ (S.chart j).source) :
    P.change j i x * P.change i j x = 1 := by
  have h := P.comp i j i x ⟨hx,hx.1⟩
  rwa [P.self i x hx.1] at h

theorem change_ne_zero (i j : S.ι) (x : M)
    (hx : x ∈ (S.chart i).source ∩ (S.chart j).source) : P.change i j x ≠ 0 := by
  intro h
  have he := P.change_inverse i j x hx
  rw [h,mul_zero] at he
  exact zero_ne_one he

theorem change_eq_inv (i j : S.ι) (x : M)
    (hx : x ∈ (S.chart i).source ∩ (S.chart j).source) :
    P.change i j x = (P.change j i x)⁻¹ := by
  apply mul_left_cancel₀ (P.change_ne_zero j i x ⟨hx.2,hx.1⟩)
  rw [P.change_inverse i j x hx,mul_inv_cancel₀ (P.change_ne_zero j i x ⟨hx.2,hx.1⟩)]

theorem change_holomorphic_left (i j : S.ι) :
    DifferentiableOn ℂ (fun z => P.change i j ((S.chart i).symm z)) (transition S.chart i j).source := by
  have hn : ∀ z ∈ (transition S.chart i j).source, P.change j i ((S.chart i).symm z) ≠ 0 := by
    intro z hz
    exact P.change_ne_zero j i _ ⟨hz.2,(S.chart i).map_target hz.1⟩
  have hd := (P.holomorphic j i).inv hn
  apply hd.congr
  intro z hz
  exact P.change_eq_inv i j _ ⟨(S.chart i).map_target hz.1,hz.2⟩

end SpinAtlas
end ArithCoh.Jorgenson.Degeneration.SpinGeometry
