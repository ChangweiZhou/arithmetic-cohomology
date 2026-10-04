module

public import RequestProject.SerreLambda.S3BSerreCycleMap
public import RequestProject.SerreLambda.S3BSerreLocalExactness
public import RequestProject.SerreLambda.S3BDualSheafExactness
public import RequestProject.SerreLambda.S3BDualIncomingBoundary
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-! The actual geometric Serre target is the top homology sheaf of the
original S3B dual complex. The quotient map is the checked original signed
Ext coordinate, glued on the entire ambient basis. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.PNSerre
namespace ArithCoh.SerreLambda

/-- Equality of module-sheaf maps is checked on an actual open basis. -/
theorem serreModuleHom_ext_basis {Y : Scheme.{0}} {B : Set Y.Opens}
    (hB : Opens.IsBasis B) {F G : Y.Modules} (f g : F ⟶ G)
    (hfg : ∀ V ∈ B, ∀ z : Γ(F, V), f.app V z = g.app V z) : f = g := by
  apply (Scheme.Modules.toPresheaf Y).map_injective
  refine TopCat.Sheaf.hom_ext (B := fun V : B => V.1) F.presheaf
    ⟨G.presheaf, G.isSheaf⟩ ?_ ?_
  · simpa only [Subtype.range_val] using hB
  · intro V
    ext z
    exact hfg V.1 V.2 z

/-- A pointwise zero composite on a basis is the actual zero sheaf morphism. -/
theorem serreModuleHom_comp_zero_basis {Y : Scheme.{0}} {B : Set Y.Opens}
    (hB : Opens.IsBasis B) {F G H : Y.Modules} (f : F ⟶ G) (g : G ⟶ H)
    (hfg : ∀ V ∈ B, ∀ z : Γ(F, V), g.app V (f.app V z) = 0) : f ≫ g = 0 :=
  serreModuleHom_ext_basis hB (f ≫ g) 0 hfg

/-- Zero actual source sections annihilate every actual Ext class, in all degrees. -/
theorem serreExt_eq_zero_of_subsingleton_source {B : Type} [CommRing B]
    (M W : ModuleCat B) [Subsingleton M] (q : ℕ) (e : Ext M W q) : e = 0 := by
  have hid : 𝟙 M = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _
  calc
    e = (Ext.mk₀ (𝟙 M)).comp e (zero_add q) := (Ext.mk₀_id_comp e).symm
    _ = 0 := by rw [hid, Ext.mk₀_zero, Ext.zero_comp]

/-- The standard kernel/cokernel homology construction with its actual
quotient map. All rewriting happens before concrete sheaf complexes enter. -/
def serreCochainKernelQuotientIso {D : Type*} [Category* D] [Abelian D]
    (K : CochainComplex D ℕ) (q : ℕ) (d : K.X q ⟶ K.X (q + 1))
    (hd : K.d q (q + 1) = d)
    (wd : K.d ((ComplexShape.up ℕ).prev q) q ≫ d = 0)
    (H : D) (π : kernel d ⟶ H)
    (wπ : kernel.lift d (K.d ((ComplexShape.up ℕ).prev q) q) wd ≫ π = 0)
    (hπ : (ShortComplex.mk (kernel.lift d (K.d ((ComplexShape.up ℕ).prev q) q) wd) π wπ).Exact)
    [Epi π] : K.homology q ≅ H := by
  let S : ShortComplex D := ShortComplex.mk (K.d ((ComplexShape.up ℕ).prev q) q) d wd
  let data : S.LeftHomologyData := {
    K := kernel d
    H := H
    i := kernel.ι d
    π := π
    wi := kernel.condition d
    hi := kernelIsKernel d
    wπ := wπ
    hπ := hπ.gIsCokernel }
  let eS : K.sc' ((ComplexShape.up ℕ).prev q) q (q + 1) ≅ S :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [S]) (by simp [S, hd])
  exact (K.homologyIsoSc' ((ComplexShape.up ℕ).prev q) q (q + 1) rfl
    (CochainComplex.next ℕ q)).trans ((ShortComplex.homologyMapIso eS).trans data.homologyIso)

variable {K : Type} [Field K] [NumberField K]
    (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

local instance : IsClosedImmersion C.embedding := C.closed

section Presented
variable [((Scheme.Modules.pushforward C.embedding).obj L).IsFinitePresentation]

/-- The actual global map is surjective on every member of the adapted basis. -/
theorem s3bSerreCycleMap_surjective_on_basis
    (V : (space (𝓞 K) C.dimension).Opens) (hV : s3bSerreAdmissibleAffine C L hL V) :
    Function.Surjective ((s3bSerreCycleMap C L hL).app V) := by
  classical
  by_cases hd : Nonempty (SerreAffineFrameData C L hL V)
  · intro y
    let d := hd.some
    obtain ⟨z, hz⟩ := s3bSerreLocalMap_surjective C L hL d y
    exact ⟨z, (s3bSerreCycleMap_app C L hL d z).trans hz⟩
  · haveI := serrePushforwardSection_subsingleton C.embedding
      (arithmeticSerreTarget C L hL) (hV.2.2.resolve_right hd)
    intro y
    exact ⟨0, Subsingleton.elim _ _⟩

/-- Surjectivity is proved for the genuine module-sheaf map. -/
theorem s3bSerreCycleMap_epi : Epi (s3bSerreCycleMap C L hL) :=
  moduleSheaf_epi_of_surjective_on_basis (s3bSerreAdmissibleAffine_isBasis C L hL)
    (s3bSerreCycleMap C L hL)
    (fun V hV => s3bSerreCycleMap_surjective_on_basis C L hL V hV)

/-- On the adapted basis, the actual global map has exactly the original
Ext-class kernel; this includes the closed-image complement. -/
theorem s3bSerreCycleMap_eq_zero_iff_on_basis
    (V : (space (𝓞 K) C.dimension).Opens) (hV : s3bSerreAdmissibleAffine C L hL V)
    (a : Fin (C.dimension + 1)) (ha : V ≤ stdOpen (𝓞 K) C.dimension a)
    (z : Γ(s3bDualCycleSheaf (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension, V)) :
    (s3bSerreCycleMap C L hL).app V z = 0 ↔
      s3bDualCycleExtMap (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
        V hV.1 a ha C.codimension z = 0 := by
  classical
  by_cases hd : Nonempty (SerreAffineFrameData C L hL V)
  · let d := hd.some
    rw [s3bSerreCycleMap_app C L hL d, s3bSerreLocalMap_eq_zero_iff]
    rfl
  · have hempty := hV.2.2.resolve_right hd
    haveI := serrePushforwardSection_subsingleton C.embedding L hempty
    have hext := serreExt_eq_zero_of_subsingleton_source
      (ModuleCat.of Γ(space (𝓞 K) C.dimension, V)
        Γ((Scheme.Modules.pushforward C.embedding).obj L, V))
      (ModuleCat.of Γ(space (𝓞 K) C.dimension, V) Γ(omegaPN (𝓞 K) C.dimension, V))
      C.codimension
      (s3bDualCycleExtMap (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L)
        V hV.1 a ha C.codimension z)
    haveI := serrePushforwardSection_subsingleton C.embedding (arithmeticSerreTarget C L hL) hempty
    exact ⟨fun _ => hext, fun _ => Subsingleton.elim _ _⟩

/-- The genuine incoming differential is annihilated by the actual Serre map. -/
theorem s3bSerreBoundary_comp :
    s3bDualIncomingBoundarySheafMap (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension ≫
      s3bSerreCycleMap C L hL = 0 := by
  refine serreModuleHom_comp_zero_basis (s3bSerreAdmissibleAffine_isBasis C L hL)
    _ _ ?_
  intro V hV y
  obtain ⟨a, ha⟩ := hV.2.1
  have hm : s3bDualIncomingBoundarySection (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V C.codimension y ∈
      LinearMap.range (s3bDualIncomingBoundarySection (𝓞 K) C.dimension
        ((Scheme.Modules.pushforward C.embedding).obj L) V C.codimension) := ⟨y, rfl⟩
  rw [s3bDualIncomingBoundarySection_range (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) V hV.1 a ha C.codimension] at hm
  exact (s3bSerreCycleMap_eq_zero_iff_on_basis C L hL V hV a ha _).mpr hm

/-- The actual boundary, actual cycle and actual geometric target form a short complex. -/
def s3bSerreCycleShortComplex : ShortComplex (space (𝓞 K) C.dimension).Modules :=
  ShortComplex.mk
    (s3bDualIncomingBoundarySheafMap (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bSerreCycleMap C L hL) (s3bSerreBoundary_comp C L hL)

/-- The image/kernel equality is proved as exactness of genuine sheaves. -/
theorem s3bSerreCycleShortComplex_exact : (s3bSerreCycleShortComplex C L hL).Exact := by
  refine moduleSheaf_exact_of_evaluation_exact_on_basis
    (s3bSerreAdmissibleAffine_isBasis C L hL) (s3bSerreCycleShortComplex C L hL) ?_
  intro V hV
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  obtain ⟨a, ha⟩ := hV.2.1
  have hext := (s3bSerreCycleMap_eq_zero_iff_on_basis C L hL V hV a ha z).mp hz
  have hm : z ∈ LinearMap.range (s3bDualIncomingBoundarySection (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V C.codimension) := by
    rw [s3bDualIncomingBoundarySection_range (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) V hV.1 a ha C.codimension]
    exact hext
  exact hm

/-- The top homology of the literal original all-column dual complex is the
actual independently defined geometric Serre target. -/
def s3bSerreHomologyIso :
    (s3bDualSheafComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)).homology C.codimension ≅
      (Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL) := by
  letI := s3bSerreCycleMap_epi C L hL
  exact serreCochainKernelQuotientIso
    (s3bDualSheafComplex (𝓞 K) C.dimension ((Scheme.Modules.pushforward C.embedding).obj L))
    C.codimension (s3bDualSheafDifferential (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualSheafComplex_d (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    (s3bDualIncomingBoundary_comp (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L) C.codimension)
    ((Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL))
    (s3bSerreCycleMap C L hL) (s3bSerreBoundary_comp C L hL)
    (s3bSerreCycleShortComplex_exact C L hL)

end Presented

/-- The arithmetic epi conclusion has no finite-presentation premise: it is
derived from the supplied line frames inside the endpoint. -/
theorem arithmeticS3BSerreCycleMap_epi :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    Epi (arithmeticS3BSerreCycleMap C L hL) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreCycleMap_epi C L hL

/-- Arithmetic homology comparison with finite presentation derived from the
original line frames, including codimension zero. -/
def arithmeticS3BSerreHomologyIso :
    letI := s3bArithmeticSource_isFinitePresentation C L hL
    (s3bDualSheafComplex (𝓞 K) C.dimension
      ((Scheme.Modules.pushforward C.embedding).obj L)).homology C.codimension ≅
      (Scheme.Modules.pushforward C.embedding).obj (arithmeticSerreTarget C L hL) := by
  letI := s3bArithmeticSource_isFinitePresentation C L hL
  exact s3bSerreHomologyIso C L hL

end ArithCoh.SerreLambda
