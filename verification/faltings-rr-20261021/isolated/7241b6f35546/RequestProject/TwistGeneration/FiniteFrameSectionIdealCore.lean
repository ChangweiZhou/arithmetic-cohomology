module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.TwistGeneration.SectionCoordinateIdealsCore
public import RequestProject.Curves.FiniteAffineCover
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Affine


/-! Native ideal-sheaf data for the zero scheme of an actual line section.
The local ideals are literal coordinate ideals, their finite pushforward
intersection has those same ideals on each chart, and Mathlib supplies the
actual closed subscheme. No finiteness or regularity is asserted here. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Curves
namespace ArithCoh.TwistGeneration
variable {X : Scheme.{0}} (L : X.Modules)

/-- Coordinate ideals on the open subscheme use its literal image opens in X. -/
def frameSectionIdealOnOpen {U : X.Opens} (A : ModuleTrivialOn L U)
    (s : Γ(L, ⊤)) : U.toScheme.IdealSheafData where
  ideal V := lineSectionCoordinateIdeal L A (U.ι ''ᵁ V.1) (U.ι_image_le V.1) s
  map_ideal_basicOpen V r := by
    exact lineSectionCoordinateIdeal_map L A (U.ι_image_le V.1)
      (U.ι.image_mono (U.toScheme.basicOpen_le r)) s

/-- The genuine native pushforward ideal is computed through the original open-immersion map. -/
theorem frameSectionIdealOnOpen_map_ideal [X.IsSeparated]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (A : ModuleTrivialOn L U) (s : Γ(L, ⊤)) :
    ((frameSectionIdealOnOpen L A s).map U.ι).ideal ⟨V, hV⟩ =
      (lineSectionCoordinateIdeal L A (U.ι ''ᵁ (U.ι ⁻¹ᵁ V))
        (U.ι_image_le _) s).comap (U.ι.app V).hom := by
  letI : IsAffine U.toScheme := hU
  letI : IsAffineHom U.ι := IsAffineHom.of_comp U.ι (terminal.from X)
  exact Scheme.IdealSheafData.ideal_map_of_isAffineHom
    (frameSectionIdealOnOpen L A s) U.ι ⟨V, hV⟩

/-- On any other affine frame, its coordinate ideal lies in this actual pushforward ideal. -/
theorem lineSectionCoordinateIdeal_le_frameSectionIdeal_map [X.IsSeparated]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (A : ModuleTrivialOn L U) (B : ModuleTrivialOn L V) (s : Γ(L, ⊤)) :
    lineSectionCoordinateIdeal L B V le_rfl s ≤
      ((frameSectionIdealOnOpen L A s).map U.ι).ideal ⟨V, hV⟩ := by
  rw [frameSectionIdealOnOpen_map_ideal L hU hV A s]
  apply Ideal.map_le_iff_le_comap.mp
  change (lineSectionCoordinateIdeal L B V le_rfl s).map
      (X.presheaf.map (homOfLE (U.ι.image_preimage_le V)).op).hom ≤ _
  rw [lineSectionCoordinateIdeal_map]
  exact (lineSectionCoordinateIdeal_eq L B A
    (U.ι.image_preimage_le V) (U.ι_image_le _) s).le

/-- The self-chart term is exactly the original principal coordinate ideal. -/
theorem frameSectionIdealOnOpen_map_self [X.IsSeparated]
    {U : X.Opens} (hU : IsAffineOpen U) (A : ModuleTrivialOn L U)
    (s : Γ(L, ⊤)) :
    ((frameSectionIdealOnOpen L A s).map U.ι).ideal ⟨U, hU⟩ =
      lineSectionCoordinateIdeal L A U le_rfl s := by
  rw [frameSectionIdealOnOpen_map_ideal L hU hU A s]
  have hm : (lineSectionCoordinateIdeal L A U le_rfl s).map (U.ι.app U).hom =
      lineSectionCoordinateIdeal L A (U.ι ''ᵁ (U.ι ⁻¹ᵁ U))
        (U.ι_image_le _) s := by
    exact lineSectionCoordinateIdeal_map L A le_rfl (U.ι.image_preimage_le U) s
  rw [← hm]
  letI : IsIso (U.ι.app U) := by
    rw [U.ι_app_self]
    infer_instance
  exact Ideal.comap_map_of_bijective (U.ι.app U).hom
    (ConcreteCategory.bijective_of_isIso (U.ι.app U))

/-- A finite intersection of native pushforward ideals, with no gluing data assumed. -/
def finiteFrameSectionIdeal (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘)
    (s : Γ(L, ⊤)) : X.IdealSheafData :=
  ⨅ i, (frameSectionIdealOnOpen L (A i) s).map (𝔘.U i).ι

/-- Its ideal on every actual atlas chart is the literal coordinate principal ideal. -/
theorem finiteFrameSectionIdeal_ideal [X.IsSeparated]
    (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘) (s : Γ(L, ⊤)) (i : 𝔘.ι) :
    (finiteFrameSectionIdeal L 𝔘 A s).ideal ⟨𝔘.U i, 𝔘.isAffine i⟩ =
      lineSectionCoordinateIdeal L (A i) (𝔘.U i) le_rfl s := by
  simp only [finiteFrameSectionIdeal, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  apply le_antisymm
  · exact (iInf_le _ i).trans_eq
      (frameSectionIdealOnOpen_map_self L (𝔘.isAffine i) (A i) s)
  · exact le_iInf fun j => lineSectionCoordinateIdeal_le_frameSectionIdeal_map L
      (𝔘.isAffine j) (𝔘.isAffine i) (A j) (A i) s

/-- The actual closed subscheme supplied by the constructed native ideal. -/
def finiteFrameSectionZeroScheme (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘)
    (s : Γ(L, ⊤)) : Scheme := (finiteFrameSectionIdeal L 𝔘 A s).subscheme

def finiteFrameSectionZeroImmersion (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘)
    (s : Γ(L, ⊤)) : finiteFrameSectionZeroScheme L 𝔘 A s ⟶ X :=
  (finiteFrameSectionIdeal L 𝔘 A s).subschemeι

/-- The literal zero-scheme immersion is closed, without a finiteness claim. -/
theorem finiteFrameSectionZeroImmersion_isClosed (𝔘 : FiniteAffineCover X)
    (A : LineBundleAtlas L 𝔘) (s : Γ(L, ⊤)) :
    IsClosedImmersion (finiteFrameSectionZeroImmersion L 𝔘 A s) := by
  unfold finiteFrameSectionZeroImmersion
  infer_instance

/-- Its actual kernel has exactly the prescribed principal coordinate ideal. -/
theorem finiteFrameSectionZeroImmersion_ideal [X.IsSeparated]
    (𝔘 : FiniteAffineCover X) (A : LineBundleAtlas L 𝔘) (s : Γ(L, ⊤)) (i : 𝔘.ι) :
    (finiteFrameSectionZeroImmersion L 𝔘 A s).ker.ideal ⟨𝔘.U i, 𝔘.isAffine i⟩ =
      lineSectionCoordinateIdeal L (A i) (𝔘.U i) le_rfl s := by
  change (finiteFrameSectionIdeal L 𝔘 A s).subschemeι.ker.ideal _ = _
  rw [Scheme.IdealSheafData.ker_subschemeι]
  exact finiteFrameSectionIdeal_ideal L 𝔘 A s i

end ArithCoh.TwistGeneration
