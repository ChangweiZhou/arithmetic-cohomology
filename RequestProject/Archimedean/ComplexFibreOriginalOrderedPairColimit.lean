import RequestProject.Archimedean.ComplexFibreOriginalSymmetricOrderedQuotientDiagram
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientImageIntersection
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.CategoryTheory.LocallyDirected

/-!
# Actual locally directed colimit of the original ORDERED source pair charts

The original source diagram U↦B_U=U×_ℂU is formed from TRUE
original curve affine opens and exact original scheme
restrictions r_UV. It is equipped with a true cocone to the
ACTUAL original parameter B=X_C×_ℂX_C (iteration 58).

The source colimit cannot be identified with B by assuming
that the quotient diagram already glues; instead this module
proves the required locally-directedness of the SOURCE diagram.

For original U,V→W, if two real source scheme points
x∈B_U,y∈B_V have the same image in B_W, iteration 55
proved the exact source-open intersection
  image(B_(U∩V)→B_W) =
      image(B_U→B_W) ∩ image(B_V→B_W).
Thus a real z∈B_(U∩V) maps to their common B_W point.
The strict original source restriction triple cocycle and
the fact that original nested r_UW,r_VW are open
immersions (hence injective) ensure the same z maps to
precisely x and y in their original source schemes.

This is the concrete condition
  (BDiagram ⋙ Scheme.forget).IsLocallyDirected.
Pinned Mathlib gives an ACTUAL Scheme colimit and canonical
open source-chart immersions and joint point cover.

The separate next leaf is the canonical ambient
\`colimit BDiagram → B\` being an isomorphism, using
the actual j_U source-open cover proved before. Only
then can the original q natural transformation yield
a global morphism on the true original B.

Source U only; no Lean/Lake/CI/kernel acceptance.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Actual ordered-source diagram is locally directed
using the exact intersection of true original pair scheme
open images inside every common ordered product chart. -/
instance complexFibreOriginalOrderedPairDiagram_locallyDirected :
    ((complexFibreOriginalOrderedPairDiagram C σ) ⋙ Scheme.forget).IsLocallyDirected where
  cond {i j k} fi fj xi xj h := by
    have hi : i.1 ≤ k.1 := fi.le
    have hj : j.1 ≤ k.1 := fj.le
    let T := complexFibreOriginalAffineOpen_inf C σ i j
    have hTi : T.1 ≤ i.1 := inf_le_left
    have hTj : T.1 ≤ j.1 := inf_le_right
    have hTk : T.1 ≤ k.1 := hTi.trans hi
    let ri := complexFibreOriginalSymmetricOrderedChartRestrict C σ hi
    let rj := complexFibreOriginalSymmetricOrderedChartRestrict C σ hj
    let rt := complexFibreOriginalSymmetricOrderedChartRestrict C σ hTk
    let rTi := complexFibreOriginalSymmetricOrderedChartRestrict C σ hTi
    let rTj := complexFibreOriginalSymmetricOrderedChartRestrict C σ hTj
    have hEq : ri xi = rj xj := by
      simpa only [Functor.comp_obj, Functor.comp_map,
        complexFibreOriginalOrderedPairDiagram,
        Scheme.forget_map] using h
    letI : IsOpenImmersion ri :=
      complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hi
    letI : IsOpenImmersion rj :=
      complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hj
    letI : IsOpenImmersion rt :=
      complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hTk
    have hImage := complexFibreOriginalSymmetricNestedSourceImages_inf
      C σ i j k hi hj
    have hCommon : ri xi ∈ rt.opensRange := by
      rw [hImage]
      refine ⟨(Scheme.Hom.mem_opensRange).mpr ⟨xi, rfl⟩, ?_⟩
      exact (Scheme.Hom.mem_opensRange).mpr ⟨xj, hEq.symm⟩
    obtain ⟨z,hz⟩ := (Scheme.Hom.mem_opensRange).mp hCommon
    have hIcomp := complexFibreOriginalSymmetricOrderedChartRestrict_comp
      C σ hTi hi
    have hJcomp := complexFibreOriginalSymmetricOrderedChartRestrict_comp
      C σ hTj hj
    have hZi : rTi z = xi := by
      apply ri.isOpenEmbedding.injective
      calc
        ri (rTi z) = rt z := by
          have he := congrArg
            (fun f : complexFibreOriginalSymmetricOrderedChart C σ T ⟶
                complexFibreOriginalSymmetricOrderedChart C σ k => f z)
            hIcomp
          simpa only [Scheme.Hom.comp_apply] using he
        _ = ri xi := hz
    have hZj : rTj z = xj := by
      apply rj.isOpenEmbedding.injective
      calc
        rj (rTj z) = rt z := by
          have he := congrArg
            (fun f : complexFibreOriginalSymmetricOrderedChart C σ T ⟶
                complexFibreOriginalSymmetricOrderedChart C σ k => f z)
            hJcomp
          simpa only [Scheme.Hom.comp_apply] using he
        _ = rj xj := hz.trans hEq
    refine ⟨T, homOfLE hTi, homOfLE hTj, z, ?_, ?_⟩
    · simpa [complexFibreOriginalOrderedPairDiagram] using hZi
    · simpa [complexFibreOriginalOrderedPairDiagram] using hZj

/-- The concrete colimit of all TRUE original ordered product
affine curve charts, using the same pinned locally directed
Scheme gluing facility as for invariant quotient charts. -/
noncomputable def complexFibreOriginalOrderedPairGluedSource : Scheme :=
  colimit (complexFibreOriginalOrderedPairDiagram C σ)

/-- Canonical source chart map B_U into the actual original
ordered-product diagram's scheme colimit. -/
def complexFibreOriginalOrderedPairColimitChart
    (U : (complexFibre C σ).affineOpens) :
    (complexFibreOriginalOrderedPairDiagram C σ).obj U ⟶
      complexFibreOriginalOrderedPairGluedSource C σ :=
  colimit.ι (complexFibreOriginalOrderedPairDiagram C σ) U

/-- Every original ordered product chart embeds openly
into the source colimit, before comparison with ambient B. -/
theorem complexFibreOriginalOrderedPairColimitChart_isOpenImmersion
    (U : (complexFibre C σ).affineOpens) :
    IsOpenImmersion (complexFibreOriginalOrderedPairColimitChart C σ U) := by
  infer_instance

/-- The canonical map from the TRUE source colimit to
the ORIGINAL ambient parameter B, induced from the previously
constructed ACTUAL original j_U source cocone. Its being
an isomorphism is the next independent proof leaf. -/
def complexFibreOriginalOrderedPairColimitToAmbient :
    complexFibreOriginalOrderedPairGluedSource C σ ⟶
      complexFibreOriginalOrderedPairBase C σ :=
  colimit.desc (complexFibreOriginalOrderedPairDiagram C σ)
    (complexFibreOriginalOrderedPairCocone C σ)

/-- The map just defined has the EXACT original source
chart inclusion as restriction, by the canonical colimit
cocone equation. No alternative B_U→B map is supplied. -/
theorem complexFibreOriginalOrderedPairColimitToAmbient_fac
    (U : (complexFibre C σ).affineOpens) :
    complexFibreOriginalOrderedPairColimitChart C σ U ≫
      complexFibreOriginalOrderedPairColimitToAmbient C σ =
        complexFibreOriginalSymmetricOrderedChartToPair C σ U := by
  exact colimit.ι_desc _ _ _

end ArithCoh.Archimedean
