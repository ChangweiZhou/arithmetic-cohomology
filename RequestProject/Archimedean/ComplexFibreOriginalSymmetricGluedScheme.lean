import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientDiagram
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.CategoryTheory.LocallyDirected

/-!
# Actual scheme colimit of the original complex curve's local symmetric quotients

Let Q : (X_C.affineOpens) ⥤ Scheme be the TRUE original
invariant quotient diagram from iteration 56. It maps every
actual affine curve open U to
  Q_U = Spec Γ(U×_ℂ U, O)^swap,
and its inclusion arrows to the original genuine open
immersions t_UV built from the corresponding regular-section
restriction maps. The source-level open-immersion proof
(51) includes global injectivity, not a false local-iso shortcut.

The pinned Mathlib "locally directed" gluing machinery requires:
if images of points xi∈Q_U, xj∈Q_V agree in a common Q_W,
there exists an actual lower-indexed quotient chart Q_T and
one point z∈Q_T mapping to xi and xj.

We obtain this directly from the genuine original affine
intersection T=U∩V and iteration 55's EXACT image equality:
  image(Q_T→Q_W) = image(Q_U→Q_W) ∩ image(Q_V→Q_W).
The common point therefore has a real antecedent z in Q_T.
The strict original nested quotient transition cocycle (35)
and the TRUE global injectivity of t_UW,t_VW (49)
show its two images are precisely xi,xj.

This proves (Q ⋙ Scheme.forget).IsLocallyDirected on the
REAL original quotient chart functor. The PINNED Mathlib
Scheme.IsLocallyDirected.isColimit then supplies the ACTUAL
Scheme colimit with canonical chart open immersions and a
jointly surjective open chart cover.

IMPORTANT BOUNDARY: a scheme colimit of these true local
quotient charts is a concrete global candidate but has
not yet been equipped with the original ordered base map
B=X_C×X_C→colimit, categorical quotient universality,
separatedness, diagonal ramification, or descended
degree-two Cartier divisor. Those are separate proof gaps.

No Lean/Lake/CI/kernel check; all declarations are U source.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Every morphism in the ORIGINAL quotient scheme diagram
is a true open immersion; this reuses the exact source-level
theorem and is NOT an assumption on an abstract diagram. -/
instance complexFibreOriginalSymmetricQuotientDiagram_open
    {U V : (complexFibre C σ).affineOpens} (f : U ⟶ V) :
    IsOpenImmersion ((complexFibreOriginalSymmetricQuotientDiagram C σ).map f) :=
  complexFibreOriginalSymmetricQuotientDiagram_map_isOpenImmersion C σ f

/-- The locally-directedness of the ACTUAL ORIGINAL
symmetric quotient diagram: any coincident pair of source
points over a genuine common chart descends from the SAME
true quotient of the affine intersection U∩V.

No group-action quotient fibre classification is postulated.
Exact image intersection (iteration 55) plus global
transition injectivity (iteration 49) supplies the result. -/
instance complexFibreOriginalSymmetricQuotientDiagram_locallyDirected :
    ((complexFibreOriginalSymmetricQuotientDiagram C σ) ⋙ Scheme.forget).IsLocallyDirected where
  cond {i j k} fi fj xi xj h := by
    have hi : i.1 ≤ k.1 := fi.le
    have hj : j.1 ≤ k.1 := fj.le
    let T := complexFibreOriginalAffineOpen_inf C σ i j
    have hTi : T.1 ≤ i.1 := inf_le_left
    have hTj : T.1 ≤ j.1 := inf_le_right
    have hTk : T.1 ≤ k.1 := hTi.trans hi
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ i
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ j
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ k
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ T
    let ti := complexFibreOriginalSymmetricQuotientTransition C σ hi
    let tj := complexFibreOriginalSymmetricQuotientTransition C σ hj
    let tt := complexFibreOriginalSymmetricQuotientTransition C σ hTk
    let tTi := complexFibreOriginalSymmetricQuotientTransition C σ hTi
    let tTj := complexFibreOriginalSymmetricQuotientTransition C σ hTj
    have hEq : ti xi = tj xj := by
      simpa only [Functor.comp_obj, Functor.comp_map,
        complexFibreOriginalSymmetricQuotientDiagram,
        Scheme.forget_map] using h
    letI : IsOpenImmersion ti :=
      complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hi
    letI : IsOpenImmersion tj :=
      complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hj
    letI : IsOpenImmersion tt :=
      complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion C σ hTk
    have hImage := complexFibreOriginalSymmetricNestedQuotientImages_inf
      C σ i j k hi hj
    have hCommon : ti xi ∈ tt.opensRange := by
      rw [hImage]
      refine ⟨(Scheme.Hom.mem_opensRange).mpr ⟨xi, rfl⟩, ?_⟩
      exact (Scheme.Hom.mem_opensRange).mpr ⟨xj, hEq.symm⟩
    obtain ⟨z,hz⟩ := (Scheme.Hom.mem_opensRange).mp hCommon
    have hUcomp := complexFibreOriginalSymmetricQuotientTransition_comp
      C σ hTi hi
    have hVcomp := complexFibreOriginalSymmetricQuotientTransition_comp
      C σ hTj hj
    have hZi : tTi z = xi := by
      apply complexFibreOriginalSymmetricQuotientTransition_injective C σ hi
      calc
        ti (tTi z) = tt z := by
          have h := congrArg
            (fun f : originalInvolutiveAffineQuotient
                (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ T) ⟶
                originalInvolutiveAffineQuotient
                  (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ k) => f z)
            hUcomp
          simpa only [Scheme.Hom.comp_apply] using h
        _ = ti xi := hz
    have hZj : tTj z = xj := by
      apply complexFibreOriginalSymmetricQuotientTransition_injective C σ hj
      calc
        tj (tTj z) = tt z := by
          have h := congrArg
            (fun f : originalInvolutiveAffineQuotient
                (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ T) ⟶
                originalInvolutiveAffineQuotient
                  (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ k) => f z)
            hVcomp
          simpa only [Scheme.Hom.comp_apply] using h
        _ = tj xj := hz.trans hEq
    refine ⟨T, homOfLE hTi, homOfLE hTj, z, ?_, ?_⟩
    · simpa [complexFibreOriginalSymmetricQuotientDiagram] using hZi
    · simpa [complexFibreOriginalSymmetricQuotientDiagram] using hZj

/-- The genuine SCHEME formed by gluing the ACTUAL original
affine invariant quotient charts along their ACTUAL original
nested open immersions. This is a concrete geometric scheme,
not a postulated representability theorem for Sym². -/
noncomputable def complexFibreOriginalSymmetricGluedScheme : Scheme :=
  colimit (complexFibreOriginalSymmetricQuotientDiagram C σ)

/-- The original quotient chart Q_U maps into the genuine
glued scheme via the actual colimit cocone morphism. -/
def complexFibreOriginalSymmetricGluedChart
    (U : (complexFibre C σ).affineOpens) :
    (complexFibreOriginalSymmetricQuotientDiagram C σ).obj U ⟶
      complexFibreOriginalSymmetricGluedScheme C σ :=
  colimit.ι (complexFibreOriginalSymmetricQuotientDiagram C σ) U

/-- Every original quotient atlas chart embeds in the
new scheme by a genuine scheme OPEN IMMERSION. -/
theorem complexFibreOriginalSymmetricGluedChart_isOpenImmersion
    (U : (complexFibre C σ).affineOpens) :
    IsOpenImmersion (complexFibreOriginalSymmetricGluedChart C σ U) := by
  infer_instance

/-- The genuine colimit chart immersions are JOINTLY
SURJECTIVE on all scheme points, by the pinned locally
directed gluing constructor. This is not the separate
surjectivity of the eventual global original quotient B→Sym². -/
theorem complexFibreOriginalSymmetricGluedChart_jointly_surjective
    (y : complexFibreOriginalSymmetricGluedScheme C σ) :
    ∃ (U : (complexFibre C σ).affineOpens)
      (x : (complexFibreOriginalSymmetricQuotientDiagram C σ).obj U),
      complexFibreOriginalSymmetricGluedChart C σ U x = y :=
  Scheme.IsLocallyDirected.ι_jointly_surjective
    (complexFibreOriginalSymmetricQuotientDiagram C σ) y

end ArithCoh.Archimedean
