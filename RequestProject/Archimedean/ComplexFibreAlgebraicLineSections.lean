module

public import RequestProject.Archimedean.ComplexFibreAlgebraicLineCoefficients
public import RequestProject.Archimedean.ComplexFibreGlobalLineDbar
public import RequestProject.Archimedean.ChartComplementaryWirtingerCovariance

/-!
# Actual global algebraic sections as dbar-closed smooth line sections

The domain is the actual space of global sections of `complexLine`, equipped
with the complex scalar action induced by its map to `Spec ℂ`. Evaluation
in the genuine algebraic frames constructs a complex-linear map into the
smooth descent space. Principal localization proves the coefficient functions
holomorphic, hence their literal dbar forms vanish. The map therefore factors
through the kernel of the constructed global Dolbeault differential.

No injectivity, surjectivity, analytic cohomology comparison, or GAGA theorem
is asserted. An RSec or full Čech H⁰ wrapper remains separate. Off-target
values are only smoothness witnesses.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Topology
open ArithCoh.Curves ArithCoh.Projective ArithCoh.Geom
open scoped ContDiff

namespace ArithCoh.Archimedean

open AffineSchemePoint

/-- Evaluation of the geometric base scalar at an actual complex point is that
scalar. The proof uses the point's actual commutation with the structure map. -/
theorem sectionEvaluation_affineSectionScalarMap {X : Scheme}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) {U : X.Opens}
    (q : AffineSchemePoint f U) (a : ℂ) :
    sectionEvaluation f q ((affineSectionScalarMap f U) a) = a := by
  have hi : U.ι.appTop ≫ U.topIso.hom =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    rw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    rfl
  have hp : f.appTop ≫ U.ι.appTop ≫ q.val.appTop = 𝟙 _ := by
    simpa only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, Category.assoc]
      using congrArg Scheme.Hom.appTop q.property
  have hm :
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop ≫
        X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ U.topIso.inv ≫
        q.val.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = 𝟙 _ := by
    calc
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
          (f.appTop ≫ U.ι.appTop ≫ q.val.appTop) ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom := by
            simp only [← hi, Category.assoc, Iso.hom_inv_id_assoc]
      _ = _ := by rw [hp]; simp
  exact congrArg (fun k : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => k.hom a) hm

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ) (L : C.X.Modules)

/-- Actual global sections with the canonical geometric complex scalar action. -/
def ComplexFibreAlgebraicLineSection : Type :=
  Γ(complexLine C σ L, ⊤)

instance : AddCommGroup (ComplexFibreAlgebraicLineSection C σ L) :=
  inferInstanceAs (AddCommGroup Γ(complexLine C σ L, ⊤))

/-- Restriction of the genuine section module action along the geometric
scalar map. No coordinate family or analytic assumption enters the domain. -/
instance : Module ℂ (ComplexFibreAlgebraicLineSection C σ L) :=
  Module.compHom Γ(complexLine C σ L, ⊤)
    (affineSectionScalarMap (complexFibreMap C σ) ⊤).hom

/-- The complex scalar action is exactly multiplication by the scalar section
induced by the actual map to `Spec ℂ`. -/
theorem complexFibreAlgebraicLineSection_smul (a : ℂ)
    (s : ComplexFibreAlgebraicLineSection C σ L) :
    (a • s : ComplexFibreAlgebraicLineSection C σ L) =
      (affineSectionScalarMap (complexFibreMap C σ) ⊤) a •
        (show Γ(complexLine C σ L, ⊤) from s) := rfl

/-- Addition of actual sections is preserved by actual frame evaluation. -/
theorem complexLineSectionAt_add {U : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ L) U)
    (s t : ComplexFibreAlgebraicLineSection C σ L) (p : ComplexRationalPoint C σ)
    (hp : p.val default ∈ U) :
    complexLineSectionAt C σ A (s + t) p hp =
      complexLineSectionAt C σ A s p hp + complexLineSectionAt C σ A t p hp := by
  simp only [complexLineSectionAt, sectionEvaluation, map_add]

/-- The geometric complex scalar action agrees with scalar multiplication of
actual evaluated coefficients, even when the frame open is not affine. -/
theorem complexLineSectionAt_smul {U : (complexFibre C σ).Opens}
    (A : ModuleTrivialOn (complexLine C σ L) U) (a : ℂ)
    (s : ComplexFibreAlgebraicLineSection C σ L) (p : ComplexRationalPoint C σ)
    (hp : p.val default ∈ U) :
    complexLineSectionAt C σ A (a • s) p hp =
      a * complexLineSectionAt C σ A s p hp := by
  have hr : resL (complexLine C σ L) (le_top : U ≤ ⊤) (a • s) =
      (affineSectionScalarMap (complexFibreMap C σ) U) a •
        resL (complexLine C σ L) le_top s := by
    change resL (complexLine C σ L) le_top
      ((affineSectionScalarMap (complexFibreMap C σ) ⊤) a •
        (show Γ(complexLine C σ L, ⊤) from s)) = _
    rw [resL_smul]
    have hres : resO (le_top : U ≤ ⊤)
        ((affineSectionScalarMap (complexFibreMap C σ) ⊤) a) =
        (affineSectionScalarMap (complexFibreMap C σ) U) a :=
      congrArg (fun k => k.hom a)
        (affineSectionScalarMap_restrict (complexFibreMap C σ) (le_top : U ≤ ⊤))
    rw [hres]
  unfold complexLineSectionAt
  rw [hr, map_smul]
  change sectionEvaluation (complexFibreMap C σ) (complexRationalPointLift C σ U p hp)
    ((affineSectionScalarMap (complexFibreMap C σ) U) a *
      A.e U le_rfl (resL (complexLine C σ L) le_top s)) = _
  rw [show sectionEvaluation (complexFibreMap C σ) (complexRationalPointLift C σ U p hp)
      ((affineSectionScalarMap (complexFibreMap C σ) U) a *
        A.e U le_rfl (resL (complexLine C σ L) le_top s)) =
      sectionEvaluation (complexFibreMap C σ) (complexRationalPointLift C σ U p hp)
        ((affineSectionScalarMap (complexFibreMap C σ) U) a) *
      sectionEvaluation (complexFibreMap C σ) (complexRationalPointLift C σ U p hp)
        (A.e U le_rfl (resL (complexLine C σ L) le_top s)) from
      map_mul (U.topIso.inv ≫ (complexRationalPointLift C σ U p hp).val.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom _ _]
  rw [sectionEvaluation_affineSectionScalarMap]

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

/-- The actual algebraic coefficients give a complex-linear smooth descent
section. Smoothness follows from the proved holomorphicity on each target. -/
def complexFibreAlgebraicLineRealization :
    ComplexFibreAlgebraicLineSection C σ L →ₗ[ℂ]
      complexFibreSmoothLineZeroSubmodule C σ hSmooth L := by
  letI := complexRationalPointTopology C σ
  refine
    { toFun := fun s => ⟨fun i z => complexFibreAlgebraicLineCoefficient C σ L hSmooth s i z.val,
        ?_⟩
      map_add' := ?_
      map_smul' := ?_ }
  · refine ⟨?_, ?_⟩
    · intro i
      refine ⟨complexFibreAlgebraicLineCoefficient C σ L hSmooth s i, ?_, fun _ => rfl⟩
      exact (AnalyticOnNhd.contDiffOn_of_completeSpace
        (complexFibreAlgebraicLineCoefficient_analyticOnNhd C σ L hSmooth s i)).restrict_scalars ℝ
    · intro i j z hz
      exact complexFibreAlgebraicLineCoefficient_overlap C σ L hSmooth s i j z hz
  · intro s t
    apply Subtype.ext
    funext i z
    change complexFibreAlgebraicLineCoefficient C σ L hSmooth (s + t) i z.val =
      complexFibreAlgebraicLineCoefficient C σ L hSmooth s i z.val +
        complexFibreAlgebraicLineCoefficient C σ L hSmooth t i z.val
    rw [complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth (s + t) i z.val z.property,
      complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth s i z.val z.property,
      complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth t i z.val z.property]
    exact complexLineSectionAt_add C σ L i.frame s t _ _
  · intro a s
    apply Subtype.ext
    funext i z
    change complexFibreAlgebraicLineCoefficient C σ L hSmooth (a • s) i z.val =
      a * complexFibreAlgebraicLineCoefficient C σ L hSmooth s i z.val
    rw [complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth (a • s) i z.val z.property,
      complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth s i z.val z.property]
    exact complexLineSectionAt_smul C σ L i.frame a s _ _

/-- The constructed map uses the genuine evaluated algebraic coefficient. -/
theorem complexFibreAlgebraicLineRealization_apply
    (s : ComplexFibreAlgebraicLineSection C σ L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    letI := complexRationalPointTopology C σ
    ∀ hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target,
      (complexFibreAlgebraicLineRealization C σ L hSmooth s).val i ⟨z, hz⟩ =
        complexLineSectionAt C σ i.frame s
          ((complexFibreLineFrameChart C σ hSmooth L i).symm z) hz.2 := by
  letI := complexRationalPointTopology C σ
  intro hz
  exact complexFibreAlgebraicLineCoefficient_apply C σ L hSmooth s i z hz

/-- The actual global Dolbeault differential of every realized algebraic
section vanishes, because each actual coefficient has a complex derivative. -/
theorem complexFibreAlgebraicLineRealization_dbar_zero
    (s : ComplexFibreAlgebraicLineSection C σ L) :
    complexFibreGlobalLineDbar C σ hSmooth L
      (complexFibreAlgebraicLineRealization C σ L hSmooth s) = 0 := by
  letI := complexRationalPointTopology C σ
  apply Subtype.ext
  funext i z
  rw [complexFibreGlobalLineDbar_apply_of_representative C σ hSmooth L
    (complexFibreAlgebraicLineRealization C σ L hSmooth s) i
    (complexFibreAlgebraicLineCoefficient C σ L hSmooth s i) z.val (fun _ => rfl) z.property]
  have hd := localDbar_of_hasDerivAt
    ((complexFibreAlgebraicLineCoefficient_analyticOnNhd C σ L hSmooth s i)
      z.val z.property).differentiableAt.hasDerivAt
  change localDbar (complexFibreAlgebraicLineCoefficient C σ L hSmooth s i) z.val •
    dbarz = (0 : ℂ →L[ℝ] ℂ)
  rw [hd]
  exact zero_smul ℂ dbarz

/-- The genuine complex-linear realization factors through the kernel of the
constructed global dbar map. This asserts closedness, not a comparison isomorphism. -/
def complexFibreAlgebraicLineToDbarKernel :
    ComplexFibreAlgebraicLineSection C σ L →ₗ[ℂ]
      LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L) :=
  (complexFibreAlgebraicLineRealization C σ L hSmooth).codRestrict _
    (complexFibreAlgebraicLineRealization_dbar_zero C σ L hSmooth)

end ArithCoh.Archimedean
