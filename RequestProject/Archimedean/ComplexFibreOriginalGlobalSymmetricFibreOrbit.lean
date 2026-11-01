import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairQuotientFibreOrbit
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricChartCartesian
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricTopologicalDescent
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSwap
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Original GLOBAL symmetric quotient: exact swap-orbit fibres and open descent

We close the next REVERSE mathematical dependency of the arbitrary-target
scheme quotient property. Start with the SAME original glued quotient map
  q : B=X_C ×_ℂ X_C → Q_glued,
whose actual target charts i_U:Q_U→Q_glued are open immersions.

For any x,y in B with q(x)=q(y), the genuine quotient chart open cover
provides U and z∈Q_U with i_U(z)=q(x). Iteration 70's literal equality
   q⁻¹(i_U.opensRange) = j_U.opensRange
lifts BOTH original points x,y into the SAME actual affine product B_U.
Iteration 61's true commuting q/j/q_U/i_U square and injectivity of i_U
then give q_U(x_U)=q_U(y_U).

Iteration 75's actual prime-fibre classification forces
  x_U=y_U  OR  x_U=τ_U(y_U).
The real original chart-swap naturality transports these to
  x=y  OR  x=τ_B(y)
on ALL scheme points of the ORIGINAL global B. No closed complex-point
density argument, quotient existence axiom, or synthetic Sym² is used.

A swap-invariant original open is therefore q-saturated. Combining with
iteration 73's topological quotient produces an ACTUAL Q_glued Zariski
open with that preimage, and this applies to inverse images of opens
under any ORIGINAL swap-invariant map B→Y, even for nonaffine Y.

The resulting descended open is a TRUE scheme open; it is not yet a
descent of the structure sheaf or a scheme map Q→Y. The remaining
local affine-target ringed-space descent and gluing are separate gaps.

This code is U source only, not elaborated/kernel-checked.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Every fibre of the SAME ACTUAL original global quotient morphism
q:B→Q_glued is exactly one orbit of the TRUE scheme swap τ_B at the
level of ALL original Zariski scheme points, including nonclosed points.
This uses actual original cartesian chart squares and injective
quotient open immersions, not a fictitious global affine quotient ring. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_fibreOrbit
    (x y : complexFibreOriginalOrderedPairBase C σ)
    (hxy : complexFibreOriginalGlobalSymmetricQuotient C σ x =
      complexFibreOriginalGlobalSymmetricQuotient C σ y) :
    x = y ∨ x = complexFibreOriginalOrderedPairSwap C σ y := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  obtain ⟨U,z,hz⟩ :=
    complexFibreOriginalSymmetricGluedChart_jointly_surjective C σ (q x)
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let iU := complexFibreOriginalSymmetricGluedChart C σ U
  letI : IsOpenImmersion jU :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  letI : IsOpenImmersion iU :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let τU := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let τB := complexFibreOriginalOrderedPairSwap C σ
  have hpre : q ⁻¹ᵁ iU.opensRange = jU.opensRange :=
    complexFibreOriginalGlobalSymmetricQuotient_chart_preimage_opensRange
      C σ U
  have hxW : x ∈ jU.opensRange := by
    rw [← hpre]
    exact (Scheme.Hom.mem_opensRange).mpr ⟨z, hz⟩
  have hyW : y ∈ jU.opensRange := by
    rw [← hpre]
    change q y ∈ iU.opensRange
    rw [← hxy]
    exact (Scheme.Hom.mem_opensRange).mpr ⟨z, hz⟩
  obtain ⟨xU,hxU⟩ := (Scheme.Hom.mem_opensRange).mp hxW
  obtain ⟨yU,hyU⟩ := (Scheme.Hom.mem_opensRange).mp hyW
  have hchart := complexFibreOriginalGlobalSymmetricQuotient_chart C σ U
  have hqx : q x = iU (qU xU) := by
    have hh := congrArg
      (fun f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
        complexFibreOriginalSymmetricGluedScheme C σ => f xU) hchart
    simpa only [Scheme.Hom.comp_apply, hxU] using hh
  have hqy : q y = iU (qU yU) := by
    have hh := congrArg
      (fun f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
        complexFibreOriginalSymmetricGluedScheme C σ => f yU) hchart
    simpa only [Scheme.Hom.comp_apply, hyU] using hh
  have hqUimage : iU (qU xU) = iU (qU yU) := by
    calc
      iU (qU xU) = q x := hqx.symm
      _ = q y := hxy
      _ = iU (qU yU) := hqy
  have hqU : qU xU = qU yU :=
    iU.isOpenEmbedding.injective hqUimage
  rcases complexFibreOriginalSymmetricPairQuotientChart_fibreOrbit
      C σ U xU yU hqU with h | h
  · left
    calc
      x = jU xU := hxU.symm
      _ = jU yU := congrArg jU h
      _ = y := hyU
  · right
    have hswap : jU (τU yU) = τB (jU yU) := by
      have hh := congrArg
        (fun f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
          complexFibreOriginalOrderedPairBase C σ => f yU)
        (complexFibreOriginalSymmetricOrderedChartSwap_natural C σ U)
      simpa only [Scheme.Hom.comp_apply] using hh
    calc
      x = jU xU := hxU.symm
      _ = jU (τU yU) := congrArg jU h
      _ = τB (jU yU) := hswap
      _ = τB y := congrArg τB hyU

/-- EVERY τ_B-invariant genuine original Zariski open is saturated for
the TRUE global scheme morphism q, rather than merely stable under swap.
No smoothness hypothesis or pointwise closure-density assumption is used. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_swapInvariantOpen_saturated
    (O : (complexFibreOriginalOrderedPairBase C σ).Opens)
    (hO : complexFibreOriginalOrderedPairSwap C σ ⁻¹ᵁ O = O) :
    let q := complexFibreOriginalGlobalSymmetricQuotient C σ
    q ⁻¹' (q '' (O : Set (complexFibreOriginalOrderedPairBase C σ))) =
      (O : Set (complexFibreOriginalOrderedPairBase C σ)) := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let τ := complexFibreOriginalOrderedPairSwap C σ
  apply Set.ext
  intro x
  constructor
  · rintro ⟨y,hyO,hqy⟩
    rcases complexFibreOriginalGlobalSymmetricQuotient_fibreOrbit
      C σ x y hqy.symm with h | h
    · simpa only [h] using hyO
    · rw [h]
      have hmem : y ∈ τ ⁻¹ᵁ O := by
        rw [hO]
        exact hyO
      exact hmem
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- The SAME actual original glued quotient q carries every original
τ_B-invariant Zariski open to a TRUE Zariski open on Q_glued, whose
preimage is precisely the given one. Finiteness/smoothness appears
only in the topological quotient step. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_swapInvariantOpen_descends
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (O : (complexFibreOriginalOrderedPairBase C σ).Opens)
    (hO : complexFibreOriginalOrderedPairSwap C σ ⁻¹ᵁ O = O) :
    ∃ V : (complexFibreOriginalSymmetricGluedScheme C σ).Opens,
      (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ V = O :=
  complexFibreOriginalGlobalSymmetricQuotient_saturatedOpen_descends
    C σ hSmooth O
      (complexFibreOriginalGlobalSymmetricQuotient_swapInvariantOpen_saturated
        C σ O hO)

/-- For ANY nonaffine scheme Y and ANY original swap-invariant morphism
f:B→Y, the preimage of EVERY target Zariski open V⊆Y is the EXACT
preimage of a genuine open W in Q_glued. This is the crucial OPEN
DEScent precursor, not the missing structure-sheaf morphism factor. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_targetOpen_descends
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    {Y : Scheme}
    (f : complexFibreOriginalOrderedPairBase C σ ⟶ Y)
    (hf : complexFibreOriginalOrderedPairSwap C σ ≫ f = f)
    (V : Y.Opens) :
    ∃ W : (complexFibreOriginalSymmetricGluedScheme C σ).Opens,
      (complexFibreOriginalGlobalSymmetricQuotient C σ) ⁻¹ᵁ W =
        f ⁻¹ᵁ V := by
  let O := f ⁻¹ᵁ V
  have hO : complexFibreOriginalOrderedPairSwap C σ ⁻¹ᵁ O = O := by
    apply TopologicalSpace.Opens.ext
    intro b
    have hb : f (complexFibreOriginalOrderedPairSwap C σ b) = f b := by
      have hh := congrArg
        (fun g : complexFibreOriginalOrderedPairBase C σ ⟶ Y => g b) hf
      simpa only [Scheme.Hom.comp_apply] using hh
    change f (complexFibreOriginalOrderedPairSwap C σ b) ∈ V ↔
      f b ∈ V
    rw [hb]
  exact complexFibreOriginalGlobalSymmetricQuotient_swapInvariantOpen_descends
    C σ hSmooth O hO

end ArithCoh.Archimedean
