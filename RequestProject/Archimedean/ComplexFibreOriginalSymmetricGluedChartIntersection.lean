import RequestProject.Archimedean.ComplexFibreOriginalSymmetricGluedScheme
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientImageIntersection
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairAffineOverlap
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Faltings: actual intersections of the ORIGINAL global symmetric quotient charts

The original symmetric candidate Q is the SCHEME colimit of the true
affine fixed-ring quotient charts Q_U for all original affine
opens U⊆X_ℂ. The original diagram's transition morphisms
are genuine open immersions and the source has proved local
directedness via original invariant-ring image intersections.

The still missing *global sheaf descent* needs an exact scheme
description of every overlap of two glued charts Q_U,Q_V inside Q.
A bare intersection of their underlying point sets is not enough
to compare structure-sheaf restrictions.

Let T=U∩V, which is ACTUALLY affine because the original
curve is separated. We prove the EXACT OPEN equality
    image(Q_T→Q) = image(Q_U→Q) ∩ image(Q_V→Q).
The forward direction follows from genuine colimit cocone
naturality. Conversely any y in the two images has genuine
scheme points x_U,x_V which agree under the colimit maps.
The PINNED locally directed colimit equality theorem gives
a lower index k with maps k→U and k→V and a point x_k
lifting both. This original k factors into T=U∩V, so y
belongs to the image of the ACTUAL Q_T open immersion.

Next, this exact open intersection and the original
scheme transition squares produce a CARTESIAN diagram
    Q_T → Q_V
     ↓      ↓
    Q_U → Q
by the pinned IsOpenImmersion.isPullback. Thus Q_T is a
true scheme-theoretic overlap, including all local rings
and nilpotents. It is not a guessed common dense subset.

These results are the geometric common-refinement input for
patching the whole-ring local invariant Γ maps from the
earlier principal and cross-chart comparisons. The actual
arbitrary-open sheaf equalizer and nonaffine categorical
quotient still need the ringed-space sheaf gluing argument.

Uncompiled source candidate, no Lean/Lake/kernel acceptance.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The global ORIGINAL glued quotient chart Q_(U∩V) has
exactly the SCHEME OPEN image intersection of the two
original affine fixed-ring quotient charts Q_U and Q_V.

This theorem uses the actual locally-directed colimit's
equality-of-points criterion, not a weak closed-point
or topological density comparison. -/
theorem complexFibreOriginalSymmetricGluedChart_inf_opensRange
    (U V : (complexFibre C σ).affineOpens) :
    let T := complexFibreOriginalAffineOpen_inf C σ U V
    let iU := complexFibreOriginalSymmetricGluedChart C σ U
    let iV := complexFibreOriginalSymmetricGluedChart C σ V
    let iT := complexFibreOriginalSymmetricGluedChart C σ T
    letI : IsOpenImmersion iU :=
      complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
    letI : IsOpenImmersion iV :=
      complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ V
    letI : IsOpenImmersion iT :=
      complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ T
    iT.opensRange = iU.opensRange ⊓ iV.opensRange := by
  let F := complexFibreOriginalSymmetricQuotientDiagram C σ
  let T := complexFibreOriginalAffineOpen_inf C σ U V
  let hTU : T.1 ≤ U.1 :=
    complexFibreOriginalAffineOpen_inf_le_left C σ U V
  let hTV : T.1 ≤ V.1 :=
    complexFibreOriginalAffineOpen_inf_le_right C σ U V
  let tTU := F.map (homOfLE hTU)
  let tTV := F.map (homOfLE hTV)
  let iU := complexFibreOriginalSymmetricGluedChart C σ U
  let iV := complexFibreOriginalSymmetricGluedChart C σ V
  let iT := complexFibreOriginalSymmetricGluedChart C σ T
  letI : IsOpenImmersion iU :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
  letI : IsOpenImmersion iV :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ V
  letI : IsOpenImmersion iT :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ T
  have hCocU : tTU ≫ iU = iT := colimit.w F (homOfLE hTU)
  have hCocV : tTV ≫ iV = iT := colimit.w F (homOfLE hTV)
  apply TopologicalSpace.Opens.ext
  intro y
  change y ∈ Set.range iT ↔
    (y ∈ Set.range iU ∧ y ∈ Set.range iV)
  constructor
  · rintro ⟨x,hx⟩
    constructor
    · refine ⟨tTU x, ?_⟩
      have he := congrArg (fun m : F.obj T ⟶
        complexFibreOriginalSymmetricGluedScheme C σ => m x) hCocU
      calc
        iU (tTU x) = iT x := by
          simpa only [Scheme.Hom.comp_apply] using he
        _ = y := hx
    · refine ⟨tTV x, ?_⟩
      have he := congrArg (fun m : F.obj T ⟶
        complexFibreOriginalSymmetricGluedScheme C σ => m x) hCocV
      calc
        iV (tTV x) = iT x := by
          simpa only [Scheme.Hom.comp_apply] using he
        _ = y := hx
  · rintro ⟨⟨xU,hU⟩,⟨xV,hV⟩⟩
    have hEq : iU xU = iV xV := hU.trans hV.symm
    obtain ⟨W,hWU,hWV,xW,hWUpt,hWVpt⟩ :=
      (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := F)).mp hEq
    have hWT : W.1 ≤ T.1 := by
      change W.1 ≤ U.1 ⊓ V.1
      exact le_inf hWU.le hWV.le
    let tWT := F.map (homOfLE hWT)
    let iW := complexFibreOriginalSymmetricGluedChart C σ W
    have hCocWT : tWT ≫ iT = iW :=
      colimit.w F (homOfLE hWT)
    have hCocWU : F.map hWU ≫ iU = iW :=
      colimit.w F hWU
    refine ⟨tWT xW, ?_⟩
    have hWTpt := congrArg
      (fun m : F.obj W ⟶ complexFibreOriginalSymmetricGluedScheme C σ =>
        m xW) hCocWT
    have hWUPt := congrArg
      (fun m : F.obj W ⟶ complexFibreOriginalSymmetricGluedScheme C σ =>
        m xW) hCocWU
    calc
      iT (tWT xW) = iW xW := by
        simpa only [Scheme.Hom.comp_apply] using hWTpt
      _ = iU (F.map hWU xW) := by
        simpa only [Scheme.Hom.comp_apply] using hWUPt.symm
      _ = iU xU := by rw [hWUpt]
      _ = y := hU

/-- The ACTUAL original affine intersection quotient Q_T
is the SCHEME-THEORETIC pullback of its original two
glued chart embeddings Q_U,Q_V→Q. This is stronger than
the image intersection equality: it identifies local
rings and retains nilpotents on the true overlap. -/
theorem complexFibreOriginalSymmetricGluedChart_inf_isPullback
    (U V : (complexFibre C σ).affineOpens) :
    let T := complexFibreOriginalAffineOpen_inf C σ U V
    let F := complexFibreOriginalSymmetricQuotientDiagram C σ
    IsPullback
      (F.map (homOfLE
        (complexFibreOriginalAffineOpen_inf_le_right C σ U V)))
      (F.map (homOfLE
        (complexFibreOriginalAffineOpen_inf_le_left C σ U V)))
      (complexFibreOriginalSymmetricGluedChart C σ V)
      (complexFibreOriginalSymmetricGluedChart C σ U) := by
  let F := complexFibreOriginalSymmetricQuotientDiagram C σ
  let T := complexFibreOriginalAffineOpen_inf C σ U V
  let hTU := complexFibreOriginalAffineOpen_inf_le_left C σ U V
  let hTV := complexFibreOriginalAffineOpen_inf_le_right C σ U V
  let tTU := F.map (homOfLE hTU)
  let tTV := F.map (homOfLE hTV)
  let iU := complexFibreOriginalSymmetricGluedChart C σ U
  let iV := complexFibreOriginalSymmetricGluedChart C σ V
  let iT := complexFibreOriginalSymmetricGluedChart C σ T
  letI : IsOpenImmersion tTU :=
    complexFibreOriginalSymmetricQuotientDiagram_map_isOpenImmersion
      C σ (homOfLE hTU)
  letI : IsOpenImmersion tTV :=
    complexFibreOriginalSymmetricQuotientDiagram_map_isOpenImmersion
      C σ (homOfLE hTV)
  letI : IsOpenImmersion iU :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ U
  letI : IsOpenImmersion iV :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ V
  letI : IsOpenImmersion iT :=
    complexFibreOriginalSymmetricGluedChart_isOpenImmersion C σ T
  have hCocU : tTU ≫ iU = iT := colimit.w F (homOfLE hTU)
  have hCocV : tTV ≫ iV = iT := colimit.w F (homOfLE hTV)
  have hRange : iT.opensRange = iU.opensRange ⊓ iV.opensRange :=
    complexFibreOriginalSymmetricGluedChart_inf_opensRange C σ U V
  have hPreimage : iU ⁻¹ᵁ iV.opensRange = tTU.opensRange := by
    apply TopologicalSpace.Opens.ext
    intro x
    change iU x ∈ iV.opensRange ↔ x ∈ tTU.opensRange
    constructor
    · intro hx
      have hxU : iU x ∈ iU.opensRange := by
        exact (Scheme.Hom.mem_opensRange).mpr ⟨x,rfl⟩
      have hxT : iU x ∈ iT.opensRange := by
        rw [hRange]
        exact ⟨hxU,hx⟩
      obtain ⟨xt,hxt⟩ := (Scheme.Hom.mem_opensRange).mp hxT
      have hTUpt := congrArg
        (fun m : F.obj T ⟶ complexFibreOriginalSymmetricGluedScheme C σ =>
          m xt) hCocU
      have hxEq : iU (tTU xt) = iU x := by
        calc
          iU (tTU xt) = iT xt := by
            simpa only [Scheme.Hom.comp_apply] using hTUpt
          _ = iU x := hxt
      exact (Scheme.Hom.mem_opensRange).mpr
        ⟨xt,iU.isOpenEmbedding.injective hxEq⟩
    · rintro ⟨xt,hxt⟩
      have hTUpt := congrArg
        (fun m : F.obj T ⟶ complexFibreOriginalSymmetricGluedScheme C σ =>
          m xt) hCocU
      have hTVpt := congrArg
        (fun m : F.obj T ⟶ complexFibreOriginalSymmetricGluedScheme C σ =>
          m xt) hCocV
      have hx : iU x = iT xt := by
        calc
          iU x = iU (tTU xt) := by rw [← hxt]
          _ = iT xt := by
            simpa only [Scheme.Hom.comp_apply] using hTUpt
      refine (Scheme.Hom.mem_opensRange).mpr ⟨tTV xt, ?_⟩
      calc
        iV (tTV xt) = iT xt := by
          simpa only [Scheme.Hom.comp_apply] using hTVpt
        _ = iU x := hx.symm
  exact IsOpenImmersion.isPullback tTV tTU iV iU
    (by calc
      tTV ≫ iV = iT := hCocV
      _ = tTU ≫ iU := hCocU.symm)
    hPreimage

end ArithCoh.Archimedean
