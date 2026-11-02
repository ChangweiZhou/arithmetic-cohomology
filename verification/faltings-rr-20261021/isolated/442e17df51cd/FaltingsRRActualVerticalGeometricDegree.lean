import RequestProject.Faltings.Calculus.OriginalVerticalComponentActualCycleH0Degree
import RequestProject.Faltings.Calculus.OriginalVerticalComponentFiniteZeroSchemes
import RequestProject.TwistGeneration.NativeZeroIdealTensorCore
import RequestProject.TwistGeneration.ModuleChartTensorCore
import RequestProject.DRR.HorizontalIteration.TensorCancellation
import Lean.Elab.Tactic.Omega

/- Private source-only actual native-component degree application.
The codimension-one subtype and finite-place extraction below are copied from
the already checked actual closure application. No alternate divisor carrier.
Neither this file nor its newly prepared donor prefix cut is kernel-checked. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.Faltings.Calculus ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.Projective
open scoped Classical

namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K)

private abbrev actualRRPrime :=
  {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1}

private def actualRRVerticalPlace (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
  ⟨(C.f p.1).asIdeal, (C.f p.1).isPrime, hp⟩

private theorem actualRRVerticalPlace_image (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) :
    C.f p.1 = originalFiniteBasePrime (actualRRVerticalPlace C p hp) := by
  apply PrimeSpectrum.ext
  rfl

private abbrev actualRRNativeVerticalScheme (p : actualRRPrime C)
    (hp : (C.f p.1).asIdeal ≠ ⊥) :=
  originalVerticalComponentScheme C p (actualRRVerticalPlace C p hp)
    (actualRRVerticalPlace_image C p hp)

/- PRIVATE SOURCE-ONLY literal application on the original native component.
Required existing owners, not new abstract inputs:
  OriginalVerticalComponentActualCycleH0Degree
  OriginalVerticalComponentFiniteZeroSchemes
  TwistGeneration.NativeZeroIdealTensorCore
  TwistGeneration.ModuleChartTensorCore
  DRR.HorizontalIteration.TensorCancellation
The numerical degree below is the difference of two actual finite zero-scheme
coordinate-algebra dimensions. Its definition never mentions Euler or chi.
No compiler receipt exists for this fragment or its donor import cut. -/

open ArithCoh.Geom ArithCoh.TwistGeneration
open ArithCoh.DRR.HorizontalIteration ArithCoh.SheafCoh

section ActualVerticalGeometricDegree
variable (p : actualRRPrime C) (hp : (C.f p.1).asIdeal ≠ ⊥)

/-- A concrete geometric degree of an actual native-component line, using
existing common positive sections and their original finite zero schemes. -/
private def actualRRNativeLineDegree
    (L : (actualRRNativeVerticalScheme C p hp).Modules) (hL : LocallyRankOne L) : ℤ := by
  classical
  let V := actualRRNativeVerticalScheme C p hp
  let v := actualRRVerticalPlace C p hp
  let hx := actualRRVerticalPlace_image C p hp
  let O := SheafOfModules.unit V.ringCatSheaf
  let b := originalVerticalComponent_projectiveEmbedding C p v hx
  let hc := originalVerticalComponent_common_nonzero_twisted_sections C p v hx L hL
  let m := Classical.choose hc
  let hst := Classical.choose_spec hc m le_rfl
  let Lm := preimageProjectiveTwistedModule (𝓞 K) C.dimension b L m
  let Tm := preimageProjectiveTwistedModule (𝓞 K) C.dimension b O m
  let hLm := originalVerticalComponent_twistedLine_locallyRankOne C p v hx L hL m
  let hTm := originalVerticalComponent_twistedLine_locallyRankOne C p v hx O
    (originalUnit_locallyRankOne V) m
  let s : Γ(Lm, ⊤) := Classical.choose hst.1
  let t : Γ(Tm, ⊤) := Classical.choose hst.2
  let hs := Classical.choose_spec hst.1
  let ht := Classical.choose_spec hst.2
  let zs := originalVerticalComponent_section_exists_finiteRegularZeroScheme
    C p v hx Lm hLm s hs
  let zt := originalVerticalComponent_section_exists_finiteRegularZeroScheme
    C p v hx Tm hTm t ht
  let Us := Classical.choose zs
  let Ut := Classical.choose zt
  let As := Classical.choose (Classical.choose_spec zs)
  let At := Classical.choose (Classical.choose_spec zt)
  let Zs := finiteFrameSectionZeroScheme Lm Us As s
  let Zt := finiteFrameSectionZeroScheme Tm Ut At t
  let iS := finiteFrameSectionZeroImmersion Lm Us As s
  let iT := finiteFrameSectionZeroImmersion Tm Ut At t
  let f := originalVerticalComponentToResidueField C p v hx
  letI : IsClosedImmersion iS := finiteFrameSectionZeroImmersion_isClosed Lm Us As s
  letI : IsClosedImmersion iT := finiteFrameSectionZeroImmersion_isClosed Tm Ut At t
  letI : IsFinite (iS ≫ f) := (Classical.choose_spec (Classical.choose_spec zs)).1
  letI : IsFinite (iT ≫ f) := (Classical.choose_spec (Classical.choose_spec zt)).1
  letI : IsAffine Zs := isAffine_of_isAffineHom (iS ≫ f)
  letI : IsAffine Zt := isAffine_of_isAffineHom (iT ≫ f)
  exact (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ) -
    (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ)

/-- The two actual native zero-ideal cancellations used by the degree proof.
The first is the zero section's own normalized cancellation. The second uses
only the same projective cocycle twist and existing tensor isomorphisms.
No isomorphism is supplied as a hypothesis. -/
private def actualRRNativePositiveSectionKernelIso
    (L : (actualRRNativeVerticalScheme C p hp).Modules) (hL : LocallyRankOne L)
    (U : ArithCoh.Curves.FiniteAffineCover (actualRRNativeVerticalScheme C p hp))
    (A : ArithCoh.Curves.LineBundleAtlas L U) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    twistDown (finiteFrameSectionZeroImmersion L U A s) L ≅
      SheafOfModules.unit (actualRRNativeVerticalScheme C p hp).ringCatSheaf := by
  letI := originalVerticalComponent_isIntegral C p (actualRRVerticalPlace C p hp)
    (actualRRVerticalPlace_image C p hp)
  letI := originalVerticalComponent_isSeparated C p (actualRRVerticalPlace C p hp)
    (actualRRVerticalPlace_image C p hp)
  let i := finiteFrameSectionZeroImmersion L U A s
  letI : IsClosedImmersion i := finiteFrameSectionZeroImmersion_isClosed L U A s
  have hI := nativeZeroIdeal_locallyRankOne L U A s hL hs
  exact (twistDownIdealTensorIso i L hL).symm ≪≫
    tensorCommLineIso (immersionIdealSheaf i) L hI hL ≪≫
      lineNativeZeroIdealTensorIso L U A s hL hs

/-- Actual native-component Euler dimension is invariant under the original
sheaf isomorphism, through the existing base-linear cohomology maps. -/
private theorem actualRRNativeEuler_iso
    (F G : (actualRRNativeVerticalScheme C p hp).Modules)
    (hF : LocallyRankOne F) (hG : LocallyRankOne G) (e : F ≅ G) :
    originalVerticalComponent_anyLine_eulerDimension C p
      (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp) F hF =
    originalVerticalComponent_anyLine_eulerDimension C p
      (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp) G hG := by
  let V := actualRRNativeVerticalScheme C p hp
  let v := actualRRVerticalPlace C p hp
  let hx := actualRRVerticalPlace_image C p hp
  let k := (Spec (CommRingCat.of (𝓞 K))).residueField (originalFiniteBasePrime v)
  let f := originalVerticalComponentToResidueField C p v hx
  have hq (q : ℕ) : Module.finrank k (HR (baseHom f) F q) =
      Module.finrank k (HR (baseHom f) G q) := by
    let eq : HR (baseHom f) F q ≃ₗ[k] HR (baseHom f) G q :=
      { cohomologyLinearMap (baseHom f) e.hom q with
        invFun := cohomologyLinearMap (baseHom f) e.inv q
        left_inv := by
          intro x
          change H'map ((moduleSheafToAb V).map e.inv) q ⊤
            (H'map ((moduleSheafToAb V).map e.hom) q ⊤ x) = x
          rw [← H'map_comp, ← Functor.map_comp, e.hom_inv_id,
            (moduleSheafToAb V).map_id F, H'map_id]
        right_inv := by
          intro x
          change H'map ((moduleSheafToAb V).map e.hom) q ⊤
            (H'map ((moduleSheafToAb V).map e.inv) q ⊤ x) = x
          rw [← H'map_comp, ← Functor.map_comp, e.inv_hom_id,
            (moduleSheafToAb V).map_id G, H'map_id] }
    exact eq.finrank_eq
  change (Module.finrank k (HR (baseHom f) F 0) : ℤ) -
      (Module.finrank k (HR (baseHom f) F 1) : ℤ) =
    (Module.finrank k (HR (baseHom f) G 0) : ℤ) -
      (Module.finrank k (HR (baseHom f) G 1) : ℤ)
  rw [hq 0, hq 1]

/-- Finite-field curve RR on the literal possibly singular native component,
from the existing common positive sections and actual Cartier-zero recurrences.
The degree is defined by actual finite zero schemes, never by this equality. -/
private theorem actualRRNativeLineDegree_euler
    (L : (actualRRNativeVerticalScheme C p hp).Modules) (hL : LocallyRankOne L) :
    originalVerticalComponent_anyLine_eulerDimension C p
      (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp) L hL -
    originalVerticalComponent_anyLine_eulerDimension C p
      (actualRRVerticalPlace C p hp) (actualRRVerticalPlace_image C p hp)
      (SheafOfModules.unit (actualRRNativeVerticalScheme C p hp).ringCatSheaf)
      (originalUnit_locallyRankOne _) = actualRRNativeLineDegree C p hp L hL := by
  classical
  let V := actualRRNativeVerticalScheme C p hp
  let v := actualRRVerticalPlace C p hp
  let hx := actualRRVerticalPlace_image C p hp
  let O := SheafOfModules.unit V.ringCatSheaf
  let b := originalVerticalComponent_projectiveEmbedding C p v hx
  let hc := originalVerticalComponent_common_nonzero_twisted_sections C p v hx L hL
  let m := Classical.choose hc
  let hst := Classical.choose_spec hc m le_rfl
  let Lm := preimageProjectiveTwistedModule (𝓞 K) C.dimension b L m
  let Tm := preimageProjectiveTwistedModule (𝓞 K) C.dimension b O m
  let hLm := originalVerticalComponent_twistedLine_locallyRankOne C p v hx L hL m
  let hTm := originalVerticalComponent_twistedLine_locallyRankOne C p v hx O
    (originalUnit_locallyRankOne V) m
  let s : Γ(Lm, ⊤) := Classical.choose hst.1
  let t : Γ(Tm, ⊤) := Classical.choose hst.2
  let hs := Classical.choose_spec hst.1
  let ht := Classical.choose_spec hst.2
  let zs := originalVerticalComponent_section_exists_finiteRegularZeroScheme
    C p v hx Lm hLm s hs
  let zt := originalVerticalComponent_section_exists_finiteRegularZeroScheme
    C p v hx Tm hTm t ht
  let Us := Classical.choose zs
  let Ut := Classical.choose zt
  let As := Classical.choose (Classical.choose_spec zs)
  let At := Classical.choose (Classical.choose_spec zt)
  let Zs := finiteFrameSectionZeroScheme Lm Us As s
  let Zt := finiteFrameSectionZeroScheme Tm Ut At t
  let iS := finiteFrameSectionZeroImmersion Lm Us As s
  let iT := finiteFrameSectionZeroImmersion Tm Ut At t
  let f := originalVerticalComponentToResidueField C p v hx
  letI : IsClosedImmersion iS := finiteFrameSectionZeroImmersion_isClosed Lm Us As s
  letI : IsClosedImmersion iT := finiteFrameSectionZeroImmersion_isClosed Tm Ut At t
  letI : IsFinite (iS ≫ f) := (Classical.choose_spec (Classical.choose_spec zs)).1
  letI : IsFinite (iT ≫ f) := (Classical.choose_spec (Classical.choose_spec zt)).1
  letI : IsAffine Zs := isAffine_of_isAffineHom (iS ≫ f)
  letI : IsAffine Zt := isAffine_of_isAffineHom (iT ≫ f)
  letI : IsIntegral V := originalVerticalComponent_isIntegral C p v hx
  letI : V.IsSeparated := originalVerticalComponent_isSeparated C p v hx
  let g := (coordinatePowerCocycle (𝓞 K) C.dimension (m : ℤ)).comap b
  have hcover : (⨆ j, b ⁻¹ᵁ standardOpen (𝓞 K) C.dimension j) = ⊤ := by
    apply top_unique
    intro z _
    have hz : b z ∈ (⨆ j, standardOpen (𝓞 K) C.dimension j) := by
      rw [standardOpen_covers]
      trivial
    obtain ⟨j,hj⟩ := Opens.mem_iSup.mp hz
    exact Opens.mem_iSup.mpr ⟨j,hj⟩
  let eTL : sheafTensor Tm L ≅ Lm :=
    sheafTensorIso (moduleChartUnitIso g hcover) (Iso.refl L) ≪≫
      moduleChartTensorIso g L hcover
  have hIs := nativeZeroIdeal_locallyRankOne Lm Us As s hLm hs
  have hIt := nativeZeroIdeal_locallyRankOne Tm Ut At t hTm ht
  let es : twistDown iS Lm ≅ O :=
    actualRRNativePositiveSectionKernelIso C p hp Lm hLm Us As s hs
  let et : twistDown iT Lm ≅ L :=
    (twistDownIdealTensorIso iT Lm hLm).symm ≪≫
      sheafTensorIso (Iso.refl (immersionIdealSheaf iT)) eTL.symm ≪≫
      (tensorAssocLineIso (immersionIdealSheaf iT) Tm L hIt hTm hL).symm ≪≫
      sheafTensorIso
        (tensorCommLineIso (immersionIdealSheaf iT) Tm hIt hTm ≪≫
          lineNativeZeroIdealTensorIso Tm Ut At t hTm ht) (Iso.refl L) ≪≫
      sheafTensorLeftUnitIso L
  have hsEuler := originalVerticalComponent_cartierAffineInsertion_euler_eq_degree
    C p v hx Zs iS hIs Lm hLm
  have htEuler := originalVerticalComponent_cartierAffineInsertion_euler_eq_degree
    C p v hx Zt iT hIt Lm hLm
  have hes := actualRRNativeEuler_iso C p hp (twistDown iS Lm) O
    (locallyRankOne_twistDown iS Lm hIs hLm) (originalUnit_locallyRankOne V) es
  have het := actualRRNativeEuler_iso C p hp (twistDown iT Lm) L
    (locallyRankOne_twistDown iT Lm hIt hLm) hL et
  have hsEuler' :
      originalVerticalComponent_anyLine_eulerDimension C p v hx Lm hLm =
        originalVerticalComponent_anyLine_eulerDimension C p v hx O
          (originalUnit_locallyRankOne V) +
        (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ) := by
    calc
      _ = originalVerticalComponent_anyLine_eulerDimension C p v hx
          (twistDown iS Lm) (locallyRankOne_twistDown iS Lm hIs hLm) +
          (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ) := hsEuler
      _ = _ := congrArg (fun n : ℤ => n +
        (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ)) hes
  have htEuler' :
      originalVerticalComponent_anyLine_eulerDimension C p v hx Lm hLm =
        originalVerticalComponent_anyLine_eulerDimension C p v hx L hL +
        (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ) := by
    calc
      _ = originalVerticalComponent_anyLine_eulerDimension C p v hx
          (twistDown iT Lm) (locallyRankOne_twistDown iT Lm hIt hLm) +
          (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ) := htEuler
      _ = _ := congrArg (fun n : ℤ => n +
        (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ)) het
  change originalVerticalComponent_anyLine_eulerDimension C p v hx L hL -
    originalVerticalComponent_anyLine_eulerDimension C p v hx O
      (originalUnit_locallyRankOne V) =
    (originalVerticalComponent_affineCycle_degree C p v hx Zs iS : ℤ) -
      (originalVerticalComponent_affineCycle_degree C p v hx Zt iT : ℤ)
  omega

end ActualVerticalGeometricDegree

#print axioms actualRRNativePositiveSectionKernelIso
#print axioms actualRRNativeEuler_iso
#print axioms actualRRNativeLineDegree_euler

end ArithCoh.Faltings.RiemannRochConstruction
