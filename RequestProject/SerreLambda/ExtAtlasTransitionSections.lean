module

public import RequestProject.SerreLambda.ExtAtlasExtCocycle
public import RequestProject.SerreLambda.ExtAtlasRefinedFrameTransition

/-! Overlap sections are glued from coordinates of actual common-open
Yoneda generators. Their equality with the existing normal-determinant
transition is a theorem, not their definition. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Geom

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c) [(immersionIdealSheaf i).IsQuasicoherent]

/-- The actual Yoneda coordinate computes the existing S5B transition. -/
theorem atlasExtTransitionValue_eq_normal (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    atlasExtTransitionValue A j k hV hj hk =
      resO (le_inf (i.preimage_mono hj) (i.preimage_mono hk))
        ((normalDeterminantCocycle (atlasConormalCover A) (atlasConormalCoordinates A)).transition j k) := by
  rw [atlasNormalDeterminantCocycle_equation_matrix A j k hj hk
    (atlasEquationMatrix A j k hV hj hk) (atlasEquationMatrix_spec A j k hV hj hk)]
  unfold atlasExtTransitionValue
  rw [atlasExtQuotientCoordinate_transition A j k hV hj hk,
    equationExtQuotientAtIdeal_generator, mul_one]
  exact RingHom.quotientKerEquivOfSurjective_apply_mk _ _

/-- Every common ambient affine refinement, with its actual source preimage. -/
def atlasOverlapAffineIndex (j k : A.ι) :=
  { V : Y.Opens // IsAffineOpen V ∧ V ≤ A.U j ∧ V ≤ A.U k }

theorem atlasOverlapAffineCover (j k : A.ι) :
    atlasConormalCover A j ⊓ atlasConormalCover A k ≤
      ⨆ V : atlasOverlapAffineIndex A j k, i ⁻¹ᵁ V.1 := by
  intro x hx
  have hy : i x ∈ A.U j ⊓ A.U k := hx
  obtain ⟨V, hV, hxV, hVU⟩ := (Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens) hy
  exact Opens.mem_iSup.mpr ⟨⟨V, hV, hVU.trans inf_le_left, hVU.trans inf_le_right⟩, hxV⟩

/-- Actual Ext coordinate sections form a compatible family on the affine cover. -/
theorem atlasExtTransitionValue_compatible (j k : A.ι)
    (V W : atlasOverlapAffineIndex A j k) :
    resO (inf_le_left : (i ⁻¹ᵁ V.1) ⊓ (i ⁻¹ᵁ W.1) ≤ i ⁻¹ᵁ V.1)
        (atlasExtTransitionValue A j k V.2.1 V.2.2.1 V.2.2.2) =
      resO (inf_le_right : (i ⁻¹ᵁ V.1) ⊓ (i ⁻¹ᵁ W.1) ≤ i ⁻¹ᵁ W.1)
        (atlasExtTransitionValue A j k W.2.1 W.2.2.1 W.2.2.2) := by
  rw [atlasExtTransitionValue_eq_normal, atlasExtTransitionValue_eq_normal]
  simp only [resO_resO]

/-- Existence and uniqueness of the section specified by actual local Ext classes. -/
theorem atlasExtTransitionSection_exists (j k : A.ι) :
    ∃! s : Γ(X, atlasConormalCover A j ⊓ atlasConormalCover A k),
      ∀ V : atlasOverlapAffineIndex A j k,
        resO (le_inf (i.preimage_mono V.2.2.1) (i.preimage_mono V.2.2.2)) s =
          atlasExtTransitionValue A j k V.2.1 V.2.2.1 V.2.2.2 :=
  X.sheaf.existsUnique_gluing' (fun V : atlasOverlapAffineIndex A j k => i ⁻¹ᵁ V.1)
    (atlasConormalCover A j ⊓ atlasConormalCover A k)
    (fun V => homOfLE (le_inf (i.preimage_mono V.2.2.1) (i.preimage_mono V.2.2.2)))
    (atlasOverlapAffineCover A j k)
    (fun V => atlasExtTransitionValue A j k V.2.1 V.2.2.1 V.2.2.2)
    (atlasExtTransitionValue_compatible A j k)

/-- The overlap transition is the sheaf gluing of the actual Yoneda coordinates. -/
def atlasExtTransitionSection (j k : A.ι) :
    Γ(X, atlasConormalCover A j ⊓ atlasConormalCover A k) :=
  (atlasExtTransitionSection_exists A j k).choose

theorem atlasExtTransitionSection_restrict (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    resO (le_inf (i.preimage_mono hj) (i.preimage_mono hk))
        (atlasExtTransitionSection A j k) = atlasExtTransitionValue A j k hV hj hk :=
  (atlasExtTransitionSection_exists A j k).choose_spec.1 ⟨V, hV, hj, hk⟩

/-- The independent actual-Ext construction agrees with the existing global cocycle. -/
theorem atlasExtTransitionSection_eq_normal (j k : A.ι) :
    atlasExtTransitionSection A j k =
      (normalDeterminantCocycle (atlasConormalCover A) (atlasConormalCoordinates A)).transition j k := by
  symm
  apply (atlasExtTransitionSection_exists A j k).choose_spec.2
  intro V
  exact (atlasExtTransitionValue_eq_normal A j k V.2.1 V.2.2.1 V.2.2.2).symm

/-- The actual Ext overlap data has the cocycle laws. -/
def atlasExtCocycle : ChartCocycle (atlasConormalCover A) where
  transition := atlasExtTransitionSection A
  identity j W h := by
    rw [atlasExtTransitionSection_eq_normal]
    exact (normalDeterminantCocycle (atlasConormalCover A) (atlasConormalCoordinates A)).identity j W h
  composition j k l W hj hk hl := by
    rw [atlasExtTransitionSection_eq_normal, atlasExtTransitionSection_eq_normal,
      atlasExtTransitionSection_eq_normal]
    exact (normalDeterminantCocycle (atlasConormalCover A) (atlasConormalCoordinates A)).composition
      j k l W hj hk hl

/-- The module sheaf glued from actual Ext transition sections. Its local
identifications with the original atlas Ext sheaves are a separate consumer. -/
def atlasExtDescentLine : X.Modules := chartModule (atlasConormalCover A) (atlasExtCocycle A)

end ArithCoh.SerreLambda
