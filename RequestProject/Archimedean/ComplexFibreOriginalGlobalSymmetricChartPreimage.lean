import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGlobalAffineUniversal
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientImageIntersection
import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSwap
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Exact global preimage of an original glued symmetric-quotient chart

The ACTUAL original global quotient candidate is
  q:B=X_C×_(Spec ℂ)X_C→𝒬_glued,
where 𝒬_glued is the Scheme colimit of the local
invariant quotient charts Q_U=Spec Γ(U×_ℂU)^swap.
Every genuine quotient colimit chart i_U:Q_U→𝒬_glued
is an open immersion.

A local q_U scheme morphism alone does NOT prove that
the cartesian preimage of the target chart i_U in B is
the original source open W_U=pr₁⁻¹(U)∩pr₂⁻¹(U).
It is essential to exclude extra sheets or missing
components in the global scheme.

This source proves the *underlying original SCHEME-OPEN equality*
  q⁻¹(i_U.opensRange) = W_U
including ALL nonclosed scheme points.

The forward inclusion uses:
1. the previously produced original B_V open cover of B;
2. genuine global chart normalization j_V≫q=q_V≫i_V;
3. the PINNED Scheme.IsLocallyDirected.ι_eq_ι_iff:
   equality i_V(q_V b)=i_U(y) has a COMMON original
   lower quotient chart Q_T and a point z∈Q_T;
4. the ALREADY PROVED original saturated nested image
   q_V⁻¹(range(t_TV))=range(r_TV);
5. the strict original source transition r_TV≫j_V=j_T
   and T⊆U, giving b∈range(j_U)=W_U.

The reverse inclusion is immediate from the same
actual global chart identity j_U≫q=q_U≫i_U.
No quotient-fibre orbit classification or set-theoretic
complex rational pair shortcut is used.

The next leaf upgrades this exact open preimage and the
original chart commuting square to an ACTUAL CARTESIAN
scheme square, then derives finiteness of global q
locally on the original target chart cover.

No Lean/Lake/CI/parser/kernel/axiom audit: U source only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The TRUE original preimage of the quotient chart
image i_U(Q_U) is the ACTUAL source open W_U⊆B,
as Zariski opens of the same original schemes.
This is the missing topological input for the
local CARTESIAN quotient chart square. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_chart_preimage
    (U : (complexFibre C σ).affineOpens) :
    let q := complexFibreOriginalGlobalSymmetricQuotient C σ
    let iU := complexFibreOriginalSymmetricGluedChart C σ U
    letI : IsOpenImmersion iU :=
      complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
    q ⁻¹ᵁ iU.opensRange =
      complexFibreOriginalSymmetricPairOpen C σ U := by
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let iU := complexFibreOriginalSymmetricGluedChart C σ U
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  letI : IsOpenImmersion iU :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
  letI : IsOpenImmersion jU :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  apply TopologicalSpace.Opens.ext
  intro b
  constructor
  · intro hb
    obtain ⟨V,hbV⟩ := complexFibreOriginalSymmetricPairOpen_exists C σ b
    let jV := complexFibreOriginalSymmetricOrderedChartToPair C σ V
    let iV := complexFibreOriginalSymmetricGluedChart C σ V
    letI : IsOpenImmersion jV :=
      complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ V
    letI : IsOpenImmersion iV :=
      complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ V
    obtain ⟨xV,hxV⟩ :
        ∃ xV : complexFibreOriginalSymmetricOrderedChart C σ V,
          jV xV = b :=
      (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
        C σ V).symm ▸ hbV
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    let qV := complexFibreOriginalSymmetricPairQuotientChart C σ V
    have hqV : q b = iV (qV xV) := by
      have h := congrArg
        (fun g : complexFibreOriginalSymmetricOrderedChart C σ V ⟶
          complexFibreOriginalSymmetricGluedScheme C σ => g xV)
        (complexFibreOriginalGlobalSymmetricQuotient_chart C σ V)
      simpa only [Scheme.Hom.comp_apply, hxV] using h.symm
    obtain ⟨yU,hyU⟩ := (Scheme.Hom.mem_opensRange).mp hb
    have hEq : iV (qV xV) = iU yU := hqV.symm.trans hyU.symm
    obtain ⟨T,hTV,hTU,z,hzV,hzU⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (F := complexFibreOriginalSymmetricQuotientDiagram C σ)).mp
          (by simpa [complexFibreOriginalSymmetricGluedChart] using hEq)
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    let tTV := complexFibreOriginalSymmetricQuotientTransition C σ hTV.le
    let rTV := complexFibreOriginalSymmetricOrderedChartRestrict C σ hTV.le
    let rTU := complexFibreOriginalSymmetricOrderedChartRestrict C σ hTU.le
    let jT := complexFibreOriginalSymmetricOrderedChartToPair C σ T
    have hzTV : tTV z = qV xV := by
      simpa [complexFibreOriginalSymmetricQuotientDiagram] using hzV
    letI : IsOpenImmersion tTV :=
      complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hTV.le
    letI : IsOpenImmersion rTV :=
      complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hTV.le
    have hxVrange : qV xV ∈ tTV.opensRange :=
      (Scheme.Hom.mem_opensRange).mpr ⟨z,hzTV⟩
    have hxVsource : xV ∈ rTV.opensRange := by
      have hSat := complexFibreOriginalSymmetricNestedImage_saturationRange
        C σ hTV.le
      have hmem : xV ∈ qV ⁻¹ᵁ tTV.opensRange := hxVrange
      rw [hSat] at hmem
      exact hmem
    obtain ⟨xT,hxT⟩ := (Scheme.Hom.mem_opensRange).mp hxVsource
    have hbT : jT xT = b := by
      have h := congrArg
        (fun g : complexFibreOriginalSymmetricOrderedChart C σ T ⟶
          complexFibreOriginalOrderedPairBase C σ => g xT)
        (complexFibreOriginalSymmetricOrderedChartRestrict_toPair C σ hTV.le)
      calc
        jT xT = jV (rTV xT) := by
          simpa only [Scheme.Hom.comp_apply] using h.symm
        _ = jV xV := by rw [hxT]
        _ = b := hxV
    have hbUrange : b ∈ Set.range jU := by
      refine ⟨rTU xT, ?_⟩
      have h := congrArg
        (fun g : complexFibreOriginalSymmetricOrderedChart C σ T ⟶
          complexFibreOriginalOrderedPairBase C σ => g xT)
        (complexFibreOriginalSymmetricOrderedChartRestrict_toPair C σ hTU.le)
      calc
        jU (rTU xT) = jT xT := by
          simpa only [Scheme.Hom.comp_apply] using h
        _ = b := hbT
    exact (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
      C σ U).mp hbUrange
  · intro hb
    obtain ⟨xU,hxU⟩ :
        ∃ xU : complexFibreOriginalSymmetricOrderedChart C σ U,
          jU xU = b :=
      (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
        C σ U).symm ▸ hb
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
    change q b ∈ iU.opensRange
    refine (Scheme.Hom.mem_opensRange).mpr ⟨qU xU, ?_⟩
    have h := congrArg
      (fun g : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
        complexFibreOriginalSymmetricGluedScheme C σ => g xU)
      (complexFibreOriginalGlobalSymmetricQuotient_chart C σ U)
    calc
      iU (qU xU) = q (jU xU) := by
        simpa only [Scheme.Hom.comp_apply] using h.symm
      _ = q b := by rw [hxU]

end ArithCoh.Archimedean
