module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Genuine L2 unitary transport along a proved measure-preserving measurable equivalence. -/

@[expose] public noncomputable section

open MeasureTheory

namespace ArithCoh.Jorgenson.ForwardLpMeasureEquiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

theorem compMeasureEquiv_L2_surjective (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) :
    Function.Surjective (Lp.compMeasurePreservingₗᵢ ℂ e he : Lp ℂ 2 ν → Lp ℂ 2 μ) := by
  intro f
  let hsymm := MeasurePreserving.symm e he
  let g := Lp.compMeasurePreserving e.symm hsymm f
  refine ⟨g, ?_⟩
  change Lp.compMeasurePreserving e he g = f
  apply Lp.ext
  have h0 := Lp.coeFn_compMeasurePreserving g he
  have h1 := he.quasiMeasurePreserving.ae
    (Lp.coeFn_compMeasurePreserving f hsymm)
  filter_upwards [h0, h1] with x hx hy
  calc
    _ = g (e x) := hx
    _ = f (e.symm (e x)) := hy
    _ = f x := by rw [e.symm_apply_apply]

/-- This is surjective pullback, not an assumed Hilbert-space correspondence. -/
def measureEquivL2 (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) :
    Lp ℂ 2 ν ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ e he)
    (compMeasureEquiv_L2_surjective e he)

theorem measureEquivL2_apply (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : Lp ℂ 2 ν) :
    measureEquivL2 e he f = Lp.compMeasurePreserving e he f := rfl

/-- Its representatives are the literal composition almost everywhere. -/
theorem measureEquivL2_coeFn (e : α ≃ᵐ β) (he : MeasurePreserving e μ ν) (f : Lp ℂ 2 ν) :
    measureEquivL2 e he f =ᵐ[μ] f ∘ e :=
  Lp.coeFn_compMeasurePreserving f he

end ArithCoh.Jorgenson.ForwardLpMeasureEquiv
