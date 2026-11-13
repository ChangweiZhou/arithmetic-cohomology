import RequestProject.RelativeCanonical.LCIAtlasCore
import RequestProject.RelativeCanonical.RegularSequenceBridge
import RequestProject.Faltings.Calculus.OriginalVerticalComponentLineFrameEquation
import RequestProject.DRR.Divisor.RelativeCartierCore
import RequestProject.ClosedImmersion.ChartCompatibility
import Mathlib.RingTheory.Regular.Flat

/-!
# Actual local LCI equations for the horizontal residue norm producer

Final consumer: `actualRRHorizontalConstant_canonical_restriction`, through the
minimal finite residue identity `span{c′} * DB * DW = 1`, then the approved
line-bundle `actualFaltingsRiemannRoch` endpoint. The immediate missing input is
the genuine `omegaAdj(E)|E` residue/Jacobian frame.

On an ORIGINAL regular-immersion chart where the ORIGINAL Cartier kernel has a
genuine line frame, this file lifts that frame's actual native ideal generator
to the original ambient affine ring. Appending it to the original regular
sequence gives the actual composite E→X→projective-space ideal. No equation,
quotient-kernel comparison or regularity assertion is an extra hypothesis.
This does not yet construct the semilocal square polynomial presentation.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
open ArithCoh.Faltings.Calculus
open nonZeroDivisors

namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem append_actual_regular_equation
    {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    (ρ : R →+* S) (hρ : Function.Surjective ρ) (τ : S →+* T)
    (g : List R) (hg : RingTheory.Sequence.IsWeaklyRegular R g)
    (hker : Ideal.ofList g = RingHom.ker ρ)
    (t : S) (ht : t ∈ nonZeroDivisors S) (htker : RingHom.ker τ = Ideal.span {t})
    (h : R) (hh : ρ h = t) :
    RingTheory.Sequence.IsWeaklyRegular R (g ++ [h]) ∧
      Ideal.ofList (g ++ [h]) = RingHom.ker (τ.comp ρ) := by
  constructor
  · rw [RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff, ideal_smul_top_self]
    refine ⟨hg, (quotient_regular_iff _ _).mpr ?_⟩
    intro a ha
    rw [hker, RingHom.mem_ker, map_mul, hh] at ha
    rw [hker, RingHom.mem_ker]
    exact (mem_nonZeroDivisors_iff_right.mp ht) (ρ a) ha
  · have hm : (Ideal.span {h}).map ρ = Ideal.span {t} := by
      rw [Ideal.map_span, Set.image_singleton, hh]
    rw [← RingHom.comap_ker, htker, ← hm, Ideal.comap_map_of_surjective ρ hρ,
      Ideal.ofList_append, Ideal.ofList_singleton, hker, sup_comm, RingHom.ker_eq_comap_bot]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (j : C.regularImmersion.ι)
local notation "U" => C.regularImmersion.U j
local notation "W" => C.embedding ⁻¹ᵁ U

/-- Append the actual Cartier frame equation to the original arithmetic LCI
atlas equations. The resulting regular sequence generates the actual E ideal
inside the original projective ambient affine chart and has the correct length. -/
theorem actualHorizontalResidue_originalLCIChart
    (e : (immersionIdealSheaf E.ι).restrict (W).ι ≅
      SheafOfModules.unit (W).toScheme.ringCatSheaf) :
    let b := originalImmersionIdeal_nativeBasisOfLineFrame E.ι W e
    ∃ h : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, U),
      (C.embedding.app U).hom h = ((b () : RingHom.ker (E.ι.app W).hom) : Γ(C.X, W)) ∧
      RingTheory.Sequence.IsWeaklyRegular
        Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, U)
        (C.regularImmersion.equations j ++ [h]) ∧
      Ideal.ofList (C.regularImmersion.equations j ++ [h]) =
        RingHom.ker ((E.ι ≫ C.embedding).app U).hom ∧
      (C.regularImmersion.equations j ++ [h]).length = C.dimension := by
  letI : IsClosedImmersion C.embedding := C.closed
  let b := originalImmersionIdeal_nativeBasisOfLineFrame E.ι W e
  let t : Γ(C.X, W) := (b () : RingHom.ker (E.ι.app W).hom)
  have ht : t ∈ nonZeroDivisors Γ(C.X, W) := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro a ha
    have hz : a • b () = 0 := Subtype.ext (by simpa only [smul_eq_mul] using ha)
    have hrepr := congrArg (fun v => b.repr v ()) hz
    simpa using hrepr
  have hspan : RingHom.ker (E.ι.app W).hom = Ideal.span {t} :=
    originalNativeIdeal_span_of_unitBasis _ b
  have hρ := C.embedding.app_surjective U (C.regularImmersion.affine j)
  obtain ⟨h, hh⟩ := hρ t
  have hrows := append_actual_regular_equation (C.embedding.app U).hom hρ
    (E.ι.app W).hom (C.regularImmersion.equations j)
    (C.regularImmersion.regular j) (C.regularImmersion.generates j) t ht hspan h hh
  have hcomp : ((E.ι ≫ C.embedding).app U).hom =
      (E.ι.app W).hom.comp (C.embedding.app U).hom := by
    simpa only [CommRingCat.hom_comp] using
      congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_app E.ι C.embedding U)
  refine ⟨h, hh, hrows.1, ?_, ?_⟩
  · rw [hcomp]
    exact hrows.2
  · rw [List.length_append, List.length_singleton, C.regularImmersion.length j,
      C.codimension_add_one]

theorem actualResidue_refinedAmbientEquations
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens) (hV : V.1 ≤ U) :
    let ρ := ((ArithCoh.Projective.space (𝓞 K) C.dimension).presheaf.map (homOfLE hV).op).hom
    RingTheory.Sequence.IsWeaklyRegular
      Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, V.1)
      ((C.regularImmersion.equations j).map ρ) ∧
    Ideal.ofList ((C.regularImmersion.equations j).map ρ) =
      RingHom.ker (C.embedding.app V.1).hom := by
  letI : IsClosedImmersion C.embedding := C.closed
  let Y := ArithCoh.Projective.space (𝓞 K) C.dimension
  let ρ := (Y.presheaf.map (homOfLE hV).op).hom
  letI := ρ.toAlgebra
  have hflat : ρ.Flat := by
    simpa [ρ, Scheme.Hom.appLE, Scheme.Hom.id_app] using
      (Scheme.Hom.flat_appLE (𝟙 Y) (C.regularImmersion.affine j) V.2
        (show V.1 ≤ (𝟙 Y) ⁻¹ᵁ U by simpa using hV))
  letI : Module.Flat Γ(Y, U) Γ(Y, V.1) := hflat
  constructor
  · exact (C.regularImmersion.regular j).of_flat
  · let Uaffine : Y.affineOpens := ⟨U, C.regularImmersion.affine j⟩
    have hsub : V ≤ Uaffine := hV
    have hm := C.embedding.ker.map_ideal hsub
    rw [Scheme.Hom.ker_apply, Scheme.Hom.ker_apply] at hm
    calc
      _ = (Ideal.ofList (C.regularImmersion.equations j)).map ρ :=
        (Ideal.map_ofList ρ _).symm
      _ = _ := by rw [C.regularImmersion.generates j]; exact hm

/-- The actual original composite LCI equations for any lift of the SAME
native Cartier-ideal basis generator. The inputs are actual presentation data,
not regularity, a kernel equality or a residue-duality interface. -/
theorem actualHorizontalResidue_refinedLCIChart_lift
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens) (hV : V.1 ≤ U)
    (b : Module.Basis Unit Γ(C.X, C.embedding ⁻¹ᵁ V.1)
      (RingHom.ker (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom))
    (h : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1))
    (hh : C.embedding.app V.1 h = (b () : Γ(C.X, C.embedding ⁻¹ᵁ V.1))) :
    let ρ := ((ArithCoh.Projective.space (𝓞 K) C.dimension).presheaf.map (homOfLE hV).op).hom
    RingTheory.Sequence.IsWeaklyRegular
      Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V.1)
      ((C.regularImmersion.equations j).map ρ ++ [h]) ∧
    Ideal.ofList ((C.regularImmersion.equations j).map ρ ++ [h]) =
      RingHom.ker ((E.ι ≫ C.embedding).app V.1).hom ∧
    ((C.regularImmersion.equations j).map ρ ++ [h]).length = C.dimension := by
  letI : IsClosedImmersion C.embedding := C.closed
  let t : Γ(C.X, C.embedding ⁻¹ᵁ V.1) := (b () : _)
  have ht : t ∈ nonZeroDivisors Γ(C.X, C.embedding ⁻¹ᵁ V.1) := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro a ha
    have hz : a • b () = 0 := Subtype.ext (by simpa only [smul_eq_mul] using ha)
    have hr := congrArg (fun v => b.repr v ()) hz
    simpa using hr
  have hspan : RingHom.ker (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom = Ideal.span {t} :=
    originalNativeIdeal_span_of_unitBasis _ b
  obtain ⟨hg,hgen⟩ := actualResidue_refinedAmbientEquations C j V hV
  have hrows := append_actual_regular_equation (C.embedding.app V.1).hom
    (C.embedding.app_surjective V.1 V.2) (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom
    _ hg hgen t ht hspan h hh
  have hcomp : ((E.ι ≫ C.embedding).app V.1).hom =
      (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom.comp (C.embedding.app V.1).hom := by
    simpa only [CommRingCat.hom_comp] using
      congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_app E.ι C.embedding V.1)
  refine ⟨hrows.1, ?_, ?_⟩
  · rw [hcomp]; exact hrows.2
  · rw [List.length_append, List.length_singleton, List.length_map,
      C.regularImmersion.length j, C.codimension_add_one]

/-- Actual LCI equations after a genuine affine refinement of the original
ambient chart. Only the original sheaf frame is input; its equation is produced. -/
theorem actualHorizontalResidue_refinedLCIChart
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens) (hV : V.1 ≤ U)
    (e : (immersionIdealSheaf E.ι).restrict (C.embedding ⁻¹ᵁ V.1).ι ≅
      SheafOfModules.unit (C.embedding ⁻¹ᵁ V.1).toScheme.ringCatSheaf) :
    let ρ := ((ArithCoh.Projective.space (𝓞 K) C.dimension).presheaf.map (homOfLE hV).op).hom
    let b := originalImmersionIdeal_nativeBasisOfLineFrame E.ι (C.embedding ⁻¹ᵁ V.1) e
    ∃ h : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, V.1),
      (C.embedding.app V.1).hom h =
        ((b () : RingHom.ker (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom) :
          Γ(C.X, C.embedding ⁻¹ᵁ V.1)) ∧
      RingTheory.Sequence.IsWeaklyRegular
        Γ(ArithCoh.Projective.space (𝓞 K) C.dimension, V.1)
        ((C.regularImmersion.equations j).map ρ ++ [h]) ∧
      Ideal.ofList ((C.regularImmersion.equations j).map ρ ++ [h]) =
        RingHom.ker ((E.ι ≫ C.embedding).app V.1).hom ∧
      ((C.regularImmersion.equations j).map ρ ++ [h]).length = C.dimension := by
  letI : IsClosedImmersion C.embedding := C.closed
  let ρ := ((ArithCoh.Projective.space (𝓞 K) C.dimension).presheaf.map (homOfLE hV).op).hom
  let b := originalImmersionIdeal_nativeBasisOfLineFrame E.ι (C.embedding ⁻¹ᵁ V.1) e
  let t : Γ(C.X, C.embedding ⁻¹ᵁ V.1) :=
    (b () : RingHom.ker (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom)
  have ht : t ∈ nonZeroDivisors Γ(C.X, C.embedding ⁻¹ᵁ V.1) := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro a ha
    have hz : a • b () = 0 := Subtype.ext (by simpa only [smul_eq_mul] using ha)
    have hrepr := congrArg (fun v => b.repr v ()) hz
    simpa using hrepr
  have hspan : RingHom.ker (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom = Ideal.span {t} :=
    originalNativeIdeal_span_of_unitBasis _ b
  obtain ⟨hg, hgen⟩ := actualResidue_refinedAmbientEquations C j V hV
  have hsurj := C.embedding.app_surjective V.1 V.2
  obtain ⟨h, hh⟩ := hsurj t
  have hrows := append_actual_regular_equation (C.embedding.app V.1).hom hsurj
    (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom
    ((C.regularImmersion.equations j).map ρ) hg hgen t ht hspan h hh
  have hcomp : ((E.ι ≫ C.embedding).app V.1).hom =
      (E.ι.app (C.embedding ⁻¹ᵁ V.1)).hom.comp (C.embedding.app V.1).hom := by
    simpa only [CommRingCat.hom_comp] using
      congrArg CommRingCat.Hom.hom (Scheme.Hom.comp_app E.ι C.embedding V.1)
  refine ⟨h, hh, hrows.1, ?_, ?_⟩
  · rw [hcomp]; exact hrows.2
  · rw [List.length_append, List.length_singleton, List.length_map,
      C.regularImmersion.length j, C.codimension_add_one]

/-- Every actual point of the original horizontal Cartier divisor admits a
produced principal standard-projective LCI chart and its actual Cartier frame.
This supplies genuine local presentation data for the residue/Jacobian map. -/
theorem actualHorizontalResidue_exists_principalLCIChart (z : E.D) :
    ∃ (j : C.regularImmersion.ι) (i : Fin (C.dimension + 1))
      (f : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
        ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i)),
      C.embedding (E.ι z) ∈ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f ∧
      ∃ hV : (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f ≤ C.regularImmersion.U j,
      ∃ e : (immersionIdealSheaf E.ι).restrict
          (C.embedding ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f).ι ≅
        SheafOfModules.unit
          (C.embedding ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f).toScheme.ringCatSheaf,
      let ρ := ((ArithCoh.Projective.space (𝓞 K) C.dimension).presheaf.map (homOfLE hV).op).hom
      let b := originalImmersionIdeal_nativeBasisOfLineFrame E.ι
        (C.embedding ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f) e
      ∃ h : Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
          (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f),
        (C.embedding.app _).hom h = ((b () : _) :
          Γ(C.X, C.embedding ⁻¹ᵁ (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f)) ∧
        RingTheory.Sequence.IsWeaklyRegular
          Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,
            (ArithCoh.Projective.space (𝓞 K) C.dimension).basicOpen f)
          ((C.regularImmersion.equations j).map ρ ++ [h]) ∧
        Ideal.ofList ((C.regularImmersion.equations j).map ρ ++ [h]) =
          RingHom.ker ((E.ι ≫ C.embedding).app _).hom ∧
        ((C.regularImmersion.equations j).map ρ ++ [h]).length = C.dimension := by
  letI : IsClosedImmersion C.embedding := C.closed
  let Y := ArithCoh.Projective.space (𝓞 K) C.dimension
  let x : C.X := E.ι z
  obtain ⟨Vx, hxVx, ⟨eVx⟩⟩ := E.cartier x
  obtain ⟨T, hT, hpre⟩ :=
    C.embedding.isClosedEmbedding.isEmbedding.isInducing.isOpen_iff.mp Vx.isOpen
  let O : Y.Opens := ⟨T, hT⟩
  have hpreO : C.embedding ⁻¹ᵁ O = Vx := by
    apply TopologicalSpace.Opens.ext
    exact hpre
  have hxO : C.embedding x ∈ O := by
    change x ∈ C.embedding ⁻¹ᵁ O
    rw [hpreO]
    exact hxVx
  have hxCover : x ∈ ⨆ j, C.embedding ⁻¹ᵁ C.regularImmersion.U j := by
    rw [C.regularImmersion.cover]; trivial
  obtain ⟨j, hxj⟩ := TopologicalSpace.Opens.mem_iSup.mp hxCover
  have hxStd : C.embedding x ∈ ⨆ i, ArithCoh.Projective.standardOpen (𝓞 K) C.dimension i := by
    rw [ArithCoh.Projective.standardOpen_covers]; trivial
  obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxStd
  obtain ⟨f, hfsub, hxf⟩ :=
    (ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension i).exists_basicOpen_le
      (⟨C.embedding x, ⟨hxj, hxO⟩⟩ : ↥(C.regularImmersion.U j ⊓ O)) hxi
  let V : Y.affineOpens := ⟨Y.basicOpen f,
    (ArithCoh.Projective.standardOpen_isAffine (𝓞 K) C.dimension i).basicOpen f⟩
  have hV : V.1 ≤ C.regularImmersion.U j := hfsub.trans inf_le_left
  have hWV : C.embedding ⁻¹ᵁ V.1 ≤ Vx := by
    rw [← hpreO]
    intro y hy
    exact (hfsub hy).2
  let eW : (immersionIdealSheaf E.ι).restrict (C.embedding ⁻¹ᵁ V.1).ι ≅
      SheafOfModules.unit (C.embedding ⁻¹ᵁ V.1).toScheme.ringCatSheaf :=
    ArithCoh.ClosedImmersion.localModelRestrictionIso (immersionIdealSheaf E.ι) hWV
      (SheafOfModules.unit Vx.toScheme.ringCatSheaf) eVx ≪≫
        Scheme.Modules.restrictUnitIso (C.X.homOfLE hWV)
  refine ⟨j, i, f, hxf, hV, eW, ?_⟩
  exact actualHorizontalResidue_refinedLCIChart C E j V hV eW

end ArithCoh.Faltings.RiemannRochConstruction
