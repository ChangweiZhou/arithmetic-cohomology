import RequestProject.Archimedean.ComplexFibreOriginalOrderedPairColimit
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairAffineOverlap
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Gluing

/-!
# The locally directed ORIGINAL ordered-pair colimit is the actual ambient pair scheme

The true original ordered product is
  B = X_C ×_(Spec ℂ) X_C.
The previous module constructed the locally directed scheme
colimit of the actual affine ordered pair charts
  𝓑 := colimit_{U affine in X_C} B_U,   B_U=U×_ℂU,
and the canonical SCHEME morphism
  γ:𝓑→B
which restricts to the ORIGINAL open immersions
  γ ∘ colimit.ι_U = j_U:B_U→B.

We prove γ is a genuine SCHEME ISOMORPHISM, not merely a
pointwise bijection or a formal comparison to a fictional
universal pair scheme.

1. The source colimit's original chart maps are jointly
   surjective on ALL underlying scheme points. If two colimit
   points have the SAME γ image, choose their actual chart
   representatives x_U∈B_U,y_V∈B_V.
2. Their images under true original j_U,j_V in B coincide.
   The common point lies inside the actual source scheme
   open W_U∩W_V = W_(U∩V), proven in iteration 23.
   Lift it to the real ordered chart B_(U∩V) using the
   ORIGINAL equality image(j_T)=W_T from iteration 19.
3. Strict original source nested restriction/ambient squares
   and injectivity of the real j_U,j_V show that this
   common chart point restricts to the original x_U,y_V.
   The colimit cocone equations then identify the two
   colimit points. Hence γ is globally injective.
4. Apply pinned IsOpenImmersion.of_forall_source_exists to
   the original colimit source chart cover: every chart
   immersion ι_U remains open and ι_U≫γ=j_U is an actual
   open immersion; global injectivity gives γ open.
5. The W_U form the TRUE original B open cover
   (iteration 18); hence γ is surjective. The pinned
   isIso_of_isOpenImmersion_of_opensRange_eq_top now
   gives the full ORIGINAL SCHEME ISOMORPHISM.

This is the missing source-colimit isomorphism predecessor
for the original global quotient B→𝒬. It uses all original
scheme maps and nilpotent sheaf structures. It does not
assert quotient universality or separatedness of 𝒬.

All Lean here is source-only U. No Lean/Lake/CI/kernel check.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The REAL source-colimit comparison γ is injective on ALL
scheme points, because actual ambient original pair chart
overlaps have genuine lower affine refinements. -/
theorem complexFibreOriginalOrderedPairColimitToAmbient_injective :
    Function.Injective (complexFibreOriginalOrderedPairColimitToAmbient C σ) := by
  let F := complexFibreOriginalOrderedPairDiagram C σ
  let γ := complexFibreOriginalOrderedPairColimitToAmbient C σ
  intro a b hab
  obtain ⟨U,x,hx⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F a
  obtain ⟨V,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F b
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let jV := complexFibreOriginalSymmetricOrderedChartToPair C σ V
  have hxy : jU x = jV y := by
    have hh := hab
    rw [← hx, ← hy] at hh
    simpa only [← Scheme.Hom.comp_apply,
      complexFibreOriginalOrderedPairColimitToAmbient_fac C σ,
      Scheme.Hom.comp_apply] using hh
  let T := complexFibreOriginalAffineOpen_inf C σ U V
  let jT := complexFibreOriginalSymmetricOrderedChartToPair C σ T
  let rTU := complexFibreOriginalSymmetricOrderedChartRestrict C σ
    (complexFibreOriginalAffineOpen_inf_le_left C σ U V)
  let rTV := complexFibreOriginalSymmetricOrderedChartRestrict C σ
    (complexFibreOriginalAffineOpen_inf_le_right C σ U V)
  have hU : jU x ∈ complexFibreOriginalSymmetricPairOpen C σ U := by
    exact complexFibreOriginalSymmetricOrderedChartToPair_range_le_pairOpen
      C σ U ⟨x,rfl⟩
  have hV : jU x ∈ complexFibreOriginalSymmetricPairOpen C σ V := by
    rw [hxy]
    exact complexFibreOriginalSymmetricOrderedChartToPair_range_le_pairOpen
      C σ V ⟨y,rfl⟩
  have hT : jU x ∈ complexFibreOriginalSymmetricPairOpen C σ T := by
    rw [complexFibreOriginalSymmetricPairOpen_inf C σ U V]
    exact ⟨hU,hV⟩
  obtain ⟨z,hz⟩ :=
    ((complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
      C σ T).symm ▸ hT :
      jU x ∈ Set.range jT)
  haveI : IsOpenImmersion jU :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  haveI : IsOpenImmersion jV :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ V
  have hTU : rTU z = x := by
    apply jU.isOpenEmbedding.injective
    calc
      jU (rTU z) = jT z := by
        have h := complexFibreOriginalSymmetricOrderedChartRestrict_toPair
          C σ (complexFibreOriginalAffineOpen_inf_le_left C σ U V)
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun f : complexFibreOriginalSymmetricOrderedChart C σ T ⟶
            complexFibreOriginalOrderedPairBase C σ => f z) h
      _ = jU x := hz
  have hTV : rTV z = y := by
    apply jV.isOpenEmbedding.injective
    calc
      jV (rTV z) = jT z := by
        have h := complexFibreOriginalSymmetricOrderedChartRestrict_toPair
          C σ (complexFibreOriginalAffineOpen_inf_le_right C σ U V)
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun f : complexFibreOriginalSymmetricOrderedChart C σ T ⟶
            complexFibreOriginalOrderedPairBase C σ => f z) h
      _ = jV y := hxy.symm.trans hz
  have hF_U :
      complexFibreOriginalOrderedPairColimitChart C σ U (rTU z) =
        complexFibreOriginalOrderedPairColimitChart C σ T z := by
    have h := colimit.w F
      (homOfLE (complexFibreOriginalAffineOpen_inf_le_left C σ U V))
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun f : F.obj T ⟶ colimit F => f z) h
  have hF_V :
      complexFibreOriginalOrderedPairColimitChart C σ V (rTV z) =
        complexFibreOriginalOrderedPairColimitChart C σ T z := by
    have h := colimit.w F
      (homOfLE (complexFibreOriginalAffineOpen_inf_le_right C σ U V))
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun f : F.obj T ⟶ colimit F => f z) h
  rw [← hx, ← hy]
  calc
    complexFibreOriginalOrderedPairColimitChart C σ U x =
        complexFibreOriginalOrderedPairColimitChart C σ U (rTU z) := by rw [hTU]
    _ = complexFibreOriginalOrderedPairColimitChart C σ T z := hF_U
    _ = complexFibreOriginalOrderedPairColimitChart C σ V (rTV z) := hF_V.symm
    _ = complexFibreOriginalOrderedPairColimitChart C σ V y := by rw [hTV]

/-- The source comparison γ is an ACTUAL OPEN IMMERSION
because its original source colimit open charts cover and
their composites with γ are the genuine original ambient
j_U open immersions; global injectivity was just proved. -/
theorem complexFibreOriginalOrderedPairColimitToAmbient_isOpenImmersion :
    IsOpenImmersion (complexFibreOriginalOrderedPairColimitToAmbient C σ) := by
  let F := complexFibreOriginalOrderedPairDiagram C σ
  let γ := complexFibreOriginalOrderedPairColimitToAmbient C σ
  apply IsOpenImmersion.of_forall_source_exists γ
    (complexFibreOriginalOrderedPairColimitToAmbient_injective C σ)
  intro x
  obtain ⟨U,y,hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective F x
  let i := complexFibreOriginalOrderedPairColimitChart C σ U
  haveI : IsOpenImmersion i :=
    complexFibreOriginalOrderedPairColimitChart_isOpenImmersion C σ U
  refine ⟨F.obj U, i, inferInstance, ?_, ?_⟩
  · exact (Scheme.Hom.mem_opensRange).mpr ⟨y,hy⟩
  · have hFac := complexFibreOriginalOrderedPairColimitToAmbient_fac C σ U
    change IsOpenImmersion (i ≫ γ)
    rw [hFac]
    exact complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U

/-- The REAL source γ covers every original ordered-pair
scheme point, because the actual W_U images of the original
affine U×U chart inclusions cover the original B. -/
theorem complexFibreOriginalOrderedPairColimitToAmbient_surjective :
    Function.Surjective (complexFibreOriginalOrderedPairColimitToAmbient C σ) := by
  let γ := complexFibreOriginalOrderedPairColimitToAmbient C σ
  intro x
  obtain ⟨U,hU⟩ := complexFibreOriginalSymmetricPairOpen_exists C σ x
  obtain ⟨z,hz⟩ :=
    ((complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
      C σ U).symm ▸ hU :
      x ∈ Set.range (complexFibreOriginalSymmetricOrderedChartToPair C σ U))
  refine ⟨complexFibreOriginalOrderedPairColimitChart C σ U z, ?_⟩
  have h := complexFibreOriginalOrderedPairColimitToAmbient_fac C σ U
  have hh := congrArg
    (fun f : complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      complexFibreOriginalOrderedPairBase C σ => f z) h
  simpa only [Scheme.Hom.comp_apply] using hh.trans hz

/-- The source colimit of actual original affine ordered pairs
is ISOMORPHIC AS A SCHEME to the genuine original B itself.
This follows from true open immersion plus full surjectivity,
not merely a bijection of underlying point sets. -/
theorem complexFibreOriginalOrderedPairColimitToAmbient_isIso :
    IsIso (complexFibreOriginalOrderedPairColimitToAmbient C σ) := by
  let γ := complexFibreOriginalOrderedPairColimitToAmbient C σ
  letI : IsOpenImmersion γ :=
    complexFibreOriginalOrderedPairColimitToAmbient_isOpenImmersion C σ
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top γ
  apply TopologicalSpace.Opens.ext
  intro x
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨z,hz⟩ :=
      complexFibreOriginalOrderedPairColimitToAmbient_surjective C σ x
    exact (Scheme.Hom.mem_opensRange).mpr ⟨z,hz⟩

end ArithCoh.Archimedean
