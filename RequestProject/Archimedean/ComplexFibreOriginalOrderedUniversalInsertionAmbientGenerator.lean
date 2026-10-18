import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalTensorFrameNormalization
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalNestedAmbientNormalization
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalInclusionFrameDetection
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization
import RequestProject.SerreLambda.SheafTensorFrameCoordinates

/-!
# TRUE insertion-kernel inclusion takes the ORIGINAL double generator to t1*t2

This is the second and last half of the Faltings M2a-2 first-order
map-coherence calculation on the ACTUAL ordered universal double
D=V(I1I2) inside T=X_C×(X_C×X_C).

The earlier NestedAmbientNormalization proves that the first
original nested-ideal inclusion, transported through the true
closed-section image-ideal isomorphism and then into O_T, is
literally the original PRODUCT ideal inclusion ID.toModulesι.

The genuine tensor sheaf iso ID≅I2⊗I1 is now shown to take the
ACTUAL original double-frame section eD to the pure tensor of
the original SECOND and FIRST ideal-frame sections e2⊗e1,
with coefficient exactly ONE. No synthetic basis is introduced.

The DRR.Divisor.twistDownIdealTensorIso is now proved to send
that pure tensor, after the categorical kernel inclusion into
I1, to the actual multiplication
   (immersionIdealInclusion s2)(e2) • e1.
The actual closed-section image-ideal isomorphism commutes with
ambient inclusions, giving the multiplier t2; the image of e1
in O_T is t1. Hence after the genuine I1.toModulesι:
   (productKernelIso ≫ insertion.f)(eD) ↦ t2*t1 = t1*t2.

This is an equality inside the ACTUAL structure sheaf of T,
and the monicity of I1.toModulesι will then identify the TWO
source-level original inclusion morphisms. The reverse insertion
follows symmetrically, with t1*t2 in the opposite order.

All statements are source proof candidates U, not Lean compiled;
no new branch or CI action.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Geom ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ORIGINAL second ideal's geometric closed-section
image comparison takes the first true frame generator
of I2 to the same original equation t2 in O_T. -/
theorem originalUniversalSecondImmersionFrame_ambient
    (q : OriginalUniversalCartierPairChart C σ) :
    (immersionIdealInclusion
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).app q.U.1
      ((complexFibreOriginalOrderedSecondIdeal_moduleIso C σ).inv.app q.U.1
        (lineFrameGenerator
          (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierSecondTrivialOn C σ) q)) =
      q.t2 := by
  let e := complexFibreOriginalOrderedSecondIdeal_moduleIso C σ
  have hi :=
    originalClosedImmersion_idealModulesIso_ambient
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)
  calc
    _ = ((e.hom ≫
       (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModulesι).app q.U.1)
       (e.inv.app q.U.1
        (lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierSecondTrivialOn C σ) q)) := by rw [hi]
    _ = ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModulesι).app q.U.1
       (lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
         (originalUniversalCartierSecondTrivialOn C σ) q) := by
         rw [Scheme.Modules.Hom.comp_app]
         simp only [← Scheme.Modules.Hom.comp_app,
           Iso.inv_hom_id, Category.id_comp]
    _ = q.t2 := originalUniversalSecondLineFrameGenerator_ambient C σ q

/-- The first original section likewise retains its true
Cartier equation t1 under the canonical immersion-image
ideal comparison, not an unspecified unit multiple. -/
theorem originalUniversalFirstImmersionFrame_ambient
    (q : OriginalUniversalCartierPairChart C σ) :
    (immersionIdealInclusion
      (complexFibreOriginalOrderedDoubleSectionFirst C σ)).app q.U.1
      ((complexFibreOriginalOrderedFirstIdeal_moduleIso C σ).inv.app q.U.1
        (lineFrameGenerator
          (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierFirstTrivialOn C σ) q)) =
      q.t1 := by
  let e := complexFibreOriginalOrderedFirstIdeal_moduleIso C σ
  have hi :=
    originalClosedImmersion_idealModulesIso_ambient
      (complexFibreOriginalOrderedDoubleSectionFirst C σ)
  calc
    _ = ((e.hom ≫
       (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModulesι).app q.U.1)
       (e.inv.app q.U.1
         (lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
           (originalUniversalCartierFirstTrivialOn C σ) q)) := by rw [hi]
    _ = ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModulesι).app q.U.1
       (lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
         (originalUniversalCartierFirstTrivialOn C σ) q) := by
         rw [Scheme.Modules.Hom.comp_app]
         simp only [← Scheme.Modules.Hom.comp_app,
           Iso.inv_hom_id, Category.id_comp]
    _ = q.t1 := originalUniversalFirstLineFrameGenerator_ambient C σ q

/-- The ACTUAL first-then-second product-kernel iso followed
by the REAL original insertion kernel inclusion has ambient
image equal to the literal doubled-point Cartier equation
t1*t2 on every source-chart generator. -/
theorem originalUniversalFirstInsertion_generator_ambient
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (q : OriginalUniversalCartierPairChart C σ) :
    ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModulesι).app q.U.1
      (((originalUniversalFirstThenSecond_productKernelIso_proved C σ hSmooth).hom ≫
        (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).f).app q.U.1
        (lineFrameGenerator
          (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierDoubleTrivialOn C σ) q)) =
      q.t1*q.t2 := by
  let s2 := complexFibreOriginalOrderedDoubleSectionSecond C σ
  let N := complexFibreOriginalOrderedFirstIdealLine C σ
  let e := complexFibreOriginalOrderedSecondIdeal_moduleIso C σ
  let D := complexFibreOriginalOrderedDoubleIdeal C σ
  let e1 := lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierFirstTrivialOn C σ) q
  let e2 := lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierSecondTrivialOn C σ) q
  let eD := lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierDoubleTrivialOn C σ) q
  let hN : LocallyRankOne N :=
    complexFibreOriginalOrderedFirstIdeal_locallyRankOne C σ hSmooth
  have hInv :
      (originalUniversalCartierTensorSheafIso_reverse_proved C σ hSmooth).inv.app q.U.1 eD =
      sheafTensorSection
        (complexFibreOriginalOrderedSecondIdealLine C σ) N q.U.1
        (e2 ⊗ₜ[Γ(complexFibreOriginalOrderedDoubleTotal C σ,q.U.1)] e1) :=
    originalUniversalCartierTensorSheafIso_reverse_inverse_generator C σ hSmooth q
  have hMap := sheafTensorSection_map e.inv (𝟙 N) q.U.1 e2 e1
  have hMul := twistDownIdealTensorIso_section_mul s2 N hN q.U.1
    (e.inv.app q.U.1 e2) e1
  have hFormula :
      (((originalUniversalFirstThenSecond_productKernelIso_proved C σ hSmooth).hom ≫
        (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).f).app q.U.1 eD) =
      (immersionIdealInclusion s2).app q.U.1 (e.inv.app q.U.1 e2) • e1 := by
    change
      (((twistDownIdealTensorIso s2 N hN).hom ≫
        kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction s2).unit.app N)).app q.U.1)
        ((sheafTensorIso e.symm (Iso.refl N)).hom.app q.U.1
          ((originalUniversalCartierTensorSheafIso_reverse_proved C σ hSmooth).inv.app
            q.U.1 eD)) = _
    rw [hInv, hMap]
    exact hMul
  calc
    _ = ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModulesι).app q.U.1
       ((immersionIdealInclusion s2).app q.U.1
         (e.inv.app q.U.1 e2) • e1) := by rw [hFormula]
    _ = (immersionIdealInclusion s2).app q.U.1
        (e.inv.app q.U.1 e2) *
        ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModulesι).app q.U.1 e1 := by
          rw [Scheme.Modules.Hom.app_smul]
          rfl
    _ = q.t2*q.t1 := by
      rw [originalUniversalSecondImmersionFrame_ambient C σ q,
        originalUniversalFirstLineFrameGenerator_ambient C σ q]
    _ = q.t1*q.t2 := mul_comm _ _

/-- The reversed original insertion product-kernel iso,
followed by the genuine first-incidence inclusion, has
the SAME original DOUBLE Cartier generator as its image
in the ambient structure sheaf (order reversed). -/
theorem originalUniversalSecondInsertion_generator_ambient
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (q : OriginalUniversalCartierPairChart C σ) :
    ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModulesι).app q.U.1
      (((originalUniversalSecondThenFirst_productKernelIso_proved C σ hSmooth).hom ≫
        (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).f).app q.U.1
        (lineFrameGenerator
          (originalUniversalCartierAtlasOpen C σ)
          (originalUniversalCartierDoubleTrivialOn C σ) q)) =
      q.t1*q.t2 := by
  let s1 := complexFibreOriginalOrderedDoubleSectionFirst C σ
  let N := complexFibreOriginalOrderedSecondIdealLine C σ
  let e := complexFibreOriginalOrderedFirstIdeal_moduleIso C σ
  let e1 := lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierFirstTrivialOn C σ) q
  let e2 := lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierSecondTrivialOn C σ) q
  let eD := lineFrameGenerator (originalUniversalCartierAtlasOpen C σ)
    (originalUniversalCartierDoubleTrivialOn C σ) q
  let hN : LocallyRankOne N :=
    complexFibreOriginalOrderedSecondIdeal_locallyRankOne C σ hSmooth
  have hInv :
      (originalUniversalCartierTensorSheafIso_proved C σ hSmooth).inv.app q.U.1 eD =
      sheafTensorSection
        (complexFibreOriginalOrderedFirstIdealLine C σ) N q.U.1
        (e1 ⊗ₜ[Γ(complexFibreOriginalOrderedDoubleTotal C σ,q.U.1)] e2) :=
    originalUniversalCartierTensorSheafIso_inverse_generator C σ hSmooth q
  have hMap := sheafTensorSection_map e.inv (𝟙 N) q.U.1 e1 e2
  have hMul := twistDownIdealTensorIso_section_mul s1 N hN q.U.1
    (e.inv.app q.U.1 e1) e2
  have hFormula :
      (((originalUniversalSecondThenFirst_productKernelIso_proved C σ hSmooth).hom ≫
        (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).f).app q.U.1 eD) =
      (immersionIdealInclusion s1).app q.U.1 (e.inv.app q.U.1 e1) • e2 := by
    change
      (((twistDownIdealTensorIso s1 N hN).hom ≫
        kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction s1).unit.app N)).app q.U.1)
        ((sheafTensorIso e.symm (Iso.refl N)).hom.app q.U.1
          ((originalUniversalCartierTensorSheafIso_proved C σ hSmooth).inv.app
            q.U.1 eD)) = _
    rw [hInv, hMap]
    exact hMul
  calc
    _ = ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModulesι).app q.U.1
       ((immersionIdealInclusion s1).app q.U.1
         (e.inv.app q.U.1 e1) • e2) := by rw [hFormula]
    _ = (immersionIdealInclusion s1).app q.U.1
        (e.inv.app q.U.1 e1) *
        ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModulesι).app q.U.1 e2 := by
          rw [Scheme.Modules.Hom.app_smul]
          rfl
    _ = q.t1*q.t2 := by
      rw [originalUniversalFirstImmersionFrame_ambient C σ q,
        originalUniversalSecondLineFrameGenerator_ambient C σ q]

end ArithCoh.Archimedean
