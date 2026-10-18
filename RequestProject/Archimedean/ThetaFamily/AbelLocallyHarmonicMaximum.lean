module

public import RequestProject.Archimedean.ThetaFamily.LocalAbelDiskCover
public import RequestProject.Archimedean.ThetaFamily.RealPartMaximum
public import RequestProject.Archimedean.ComplexFibreCompact

/-!
# Compact maximum propagation for actual locally represented real functions

A continuous real function on the actual connected compact curve is constant
when it is locally the real part of an analytic function on an actual Abel disk.
The local representations are explicit hypotheses of this helper. Their later
construction from a zero Dolbeault class, and character injectivity, are separate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric
open ArithCoh.Curves

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance abelLocallyHarmonicPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- The actual compact maximum locus is open by the existing disk real-part
maximum principle, and closed by continuity. Connectedness makes it the curve. -/
theorem abelLocallyHarmonic_eq_base
    (u : ComplexRationalPoint C σ → ℝ) (hu : Continuous u)
    (hlocal : ∀ y : ComplexRationalPoint C σ,
      ∃ D : AbelChartDisk C σ hSmooth, y ∈ D.domain C σ hSmooth ∧
        ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (ball D.center D.radius) ∧
          ∀ z ∈ ball D.center D.radius, u ((φ D.chart).symm z) = (f z).re)
    (p q : ComplexRationalPoint C σ) : u q = u p := by
  obtain ⟨x, _, hx⟩ := (complexRationalPoint_isCompact_univ C σ).exists_isMaxOn
    ⟨p, mem_univ p⟩ hu.continuousOn
  have hmax : ∀ y, u y ≤ u x := fun y => hx (mem_univ y)
  have hclosed : IsClosed {y | u y = u x} := isClosed_eq hu continuous_const
  have hopen : IsOpen {y | u y = u x} := by
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨D, hyD, f, hf, hrep⟩ := hlocal y
    have hu_eq (z : ComplexRationalPoint C σ) (hz : z ∈ D.domain C σ hSmooth) :
        u z = (f ((φ D.chart) z)).re := by
      simpa only [(φ D.chart).left_inv hz.1] using hrep ((φ D.chart) z) hz.2
    have hmy : ∀ w, u w ≤ u y := fun w => (hmax w).trans_eq hy.symm
    have hm : IsMaxOn (fun z => (f z).re) (ball D.center D.radius)
        ((φ D.chart) y) := by
      intro z hz
      calc
        (f z).re = u ((φ D.chart).symm z) := (hrep z hz).symm
        _ ≤ u y := hmy _
        _ = (f ((φ D.chart) y)).re := hu_eq y hyD
    have he := realPart_eqOn_of_isMaxOn hf.differentiableOn hyD.2 hm
    refine ⟨D.domain C σ hSmooth, ?_, D.isOpen_domain C σ hSmooth, hyD⟩
    intro z hz
    exact ((hu_eq z hz).trans (he _ hz.2)).trans ((hu_eq y hyD).symm.trans hy)
  have hall : {y | u y = u x} = univ :=
    (show IsClopen {y | u y = u x} from ⟨hclosed, hopen⟩).eq_univ ⟨x, rfl⟩
  have hq : u q = u x := by change q ∈ {y | u y = u x}; rw [hall]; trivial
  have hp : u p = u x := by change p ∈ {y | u y = u x}; rw [hall]; trivial
  exact hq.trans hp.symm

end ArithCoh.Archimedean.ThetaFamily
