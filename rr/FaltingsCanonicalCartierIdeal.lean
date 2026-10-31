import FaltingsCanonicalCartierPoints
import RequestProject.TwistGeneration.InverseLineNativeIdealMapCore
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Roadmap M2 (Lane K): local generators of an immersion ideal sheaf

For a closed immersion `i : Z ⟶ X` and a frame `B` of its ideal sheaf `I` on `W`, the image
`frrCanonicalIdealGen i B ∈ Γ(X, W)` of the frame generator:

* generates every section on smaller opens (`frrCanonicalIdealGen_mul`), restricts with frames
  (`frrCanonicalIdealGen_mono`) and changes by the frame transition
  (`frrCanonicalIdealGen_transition`);
* is nonzero (`frrCanonicalIdealGen_ne_zero`), a unit at points off `Z`
  (`frrCanonicalIdealGen_isUnit_off`), and generates the maximal ideal of the stalk at a point
  `p` whose affine ideals are its prime (`frrCanonicalIdealGen_span_maximal`).
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace IsLocalRing
open ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus ArithCoh.TwistGeneration

namespace ArithCoh.Faltings.CanonicalCartier
variable {X Z : Scheme.{0}} (i : Z ⟶ X) {W : X.Opens}

/-- The ideal element given by a frame generator. -/
def frrCanonicalIdealGen (B : ModuleTrivialOn (immersionIdealSheaf i) W) : Γ(X, W) :=
  (immersionIdealInclusion i).app W ((B.e W le_rfl).symm 1)

theorem frrCanonicalIdeal_symm_one (B : ModuleTrivialOn (immersionIdealSheaf i) W)
    {W' : X.Opens} (h : W' ≤ W) :
    (B.e W' h).symm 1 = moduleRes (immersionIdealSheaf i) h ((B.e W le_rfl).symm 1) := by
  rw [moduleRes, ModuleTrivialOn.symm_res B W W' le_rfl h, map_one]

theorem frrCanonicalIdeal_inc_res {W' : X.Opens} (h : W' ≤ W)
    (s : Γ(immersionIdealSheaf i, W)) :
    (immersionIdealInclusion i).app W' (moduleRes (immersionIdealSheaf i) h s) =
      resO h ((immersionIdealInclusion i).app W s) :=
  (moduleHom_res (immersionIdealInclusion i) h s).symm

theorem frrCanonicalIdealGen_mul (B : ModuleTrivialOn (immersionIdealSheaf i) W)
    {W' : X.Opens} (h : W' ≤ W) (s : Γ(immersionIdealSheaf i, W')) :
    (immersionIdealInclusion i).app W' s = B.e W' h s * resO h (frrCanonicalIdealGen i B) := by
  have hs : s = (B.e W' h s) • (B.e W' h).symm 1 := by
    apply (B.e W' h).injective
    simp
  conv_lhs => rw [hs]
  rw [Scheme.Modules.Hom.app_smul, frrCanonicalIdeal_symm_one i B h, frrCanonicalIdeal_inc_res]
  rfl

theorem frrCanonicalIdealGen_mono (B : ModuleTrivialOn (immersionIdealSheaf i) W)
    {W' : X.Opens} (h : W' ≤ W) :
    frrCanonicalIdealGen i (B.mono h) = resO h (frrCanonicalIdealGen i B) := by
  unfold frrCanonicalIdealGen
  change (immersionIdealInclusion i).app W' ((B.e W' (le_rfl.trans h)).symm 1) = _
  rw [frrCanonicalIdeal_symm_one i B, frrCanonicalIdeal_inc_res]

theorem frrCanonicalIdealGen_transition {W' : X.Opens}
    (B : ModuleTrivialOn (immersionIdealSheaf i) W)
    (B' : ModuleTrivialOn (immersionIdealSheaf i) W') :
    lineTransition B B' (W ⊓ W') inf_le_left inf_le_right *
        resO inf_le_left (frrCanonicalIdealGen i B) =
      resO inf_le_right (frrCanonicalIdealGen i B') := by
  have h1 := frrCanonicalIdealGen_mul i B (inf_le_left : W ⊓ W' ≤ W)
    ((B'.e (W ⊓ W') inf_le_right).symm 1)
  rw [frrCanonicalIdeal_symm_one i B' inf_le_right, frrCanonicalIdeal_inc_res] at h1
  rw [← frrCanonicalIdeal_symm_one i B' inf_le_right] at h1
  exact h1.symm

variable [IsIntegral X]

theorem frrCanonicalIdealGen_ne_zero (B : ModuleTrivialOn (immersionIdealSheaf i) W)
    (hW : genericPoint X ∈ W) : frrCanonicalIdealGen i B ≠ 0 := by
  intro h0
  have h1 : (B.e W le_rfl).symm 1 = 0 := by
    apply immersionIdealInclusion_app_injective i W
    rw [map_zero]
    exact h0
  have h2 : (1 : Γ(X, W)) = 0 := by
    have := congrArg (B.e W le_rfl) h1
    simpa using this
  have h3 := congrArg (frrCanonicalGermK X W hW) h2
  rw [map_one, map_zero] at h3
  exact one_ne_zero h3

/-- Off `Z` the generator is a local unit. -/
theorem frrCanonicalIdealGen_isUnit_off [IsClosedImmersion i]
    (B : ModuleTrivialOn (immersionIdealSheaf i) W) {y : X} (hyW : y ∈ W)
    (hy : y ∉ Set.range i) : IsUnit (X.presheaf.germ W y hyW (frrCanonicalIdealGen i B)) := by
  have hclosed : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  let T : X.Opens := W ⊓ ⟨(Set.range i)ᶜ, hclosed.isOpen_compl⟩
  have hyT : y ∈ T := ⟨hyW, hy⟩
  have hTW : T ≤ W := inf_le_left
  have hpre : i ⁻¹ᵁ T = ⊥ := by
    ext z
    simp only [Scheme.Hom.mem_preimage, Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hz
    exact hz.2 ⟨z, rfl⟩
  have hsub : Subsingleton Γ(Z, i ⁻¹ᵁ T) := by rw [hpre]; infer_instance
  have h1 : (1 : Γ(X, T)) ∈ RingHom.ker (i.app T).hom := by
    rw [RingHom.mem_ker]
    exact Subsingleton.elim _ _
  let s1 := (immersionIdealSectionsIso i T).inv ⟨1, h1⟩
  have hs1 : (immersionIdealInclusion i).app T s1 = 1 := by
    rw [immersionIdealInclusion_app_eq]
    change (((immersionIdealSectionsIso i T).inv ≫ (immersionIdealSectionsIso i T).hom)
      ⟨1, h1⟩ : Γ(X, T)) = 1
    rw [Iso.inv_hom_id]
    rfl
  have hmul := frrCanonicalIdealGen_mul i B hTW s1
  rw [hs1] at hmul
  have hu : IsUnit (resO hTW (frrCanonicalIdealGen i B)) := isUnit_of_mul_eq_one_right _ _ hmul.symm
  have := hu.map (X.presheaf.germ T y hyT).hom
  rwa [resO, ← CommRingCat.comp_apply, X.presheaf.germ_res] at this

/-- At `p` with prime affine ideals, the generator spans the maximal ideal of the stalk. -/
theorem frrCanonicalIdealGen_span_maximal (B : ModuleTrivialOn (immersionIdealSheaf i) W)
    {p : X} (hpW : p ∈ W)
    (hker : ∀ (T : X.Opens) (hT : IsAffineOpen T) (hpT : p ∈ T),
      RingHom.ker (i.app T).hom = (hT.primeIdealOf ⟨p, hpT⟩).asIdeal) :
    maximalIdeal (X.presheaf.stalk p) =
      Ideal.span {X.presheaf.germ W p hpW (frrCanonicalIdealGen i B)} := by
  obtain ⟨T, hT, hpT, hTW'⟩ := exists_isAffineOpen_mem_and_subset hpW
  have hTW : T ≤ W := hTW'
  letI := X.presheaf.algebra_section_stalk ⟨p, hpT⟩
  letI loc := hT.isLocalization_stalk ⟨p, hpT⟩
  let P := (hT.primeIdealOf ⟨p, hpT⟩).asIdeal
  have hgerm : X.presheaf.germ W p hpW (frrCanonicalIdealGen i B) =
      algebraMap Γ(X, T) (X.presheaf.stalk p) (resO hTW (frrCanonicalIdealGen i B)) := by
    change _ = (X.presheaf.germ T p hpT).hom ((X.presheaf.map (homOfLE hTW).op).hom _)
    rw [← CommRingCat.comp_apply, X.presheaf.germ_res]
    rfl
  have hmemker : ∀ s : Γ(immersionIdealSheaf i, T),
      (immersionIdealInclusion i).app T s ∈ P := by
    intro s
    rw [← hker T hT hpT, immersionIdealInclusion_app_eq]
    exact ((immersionIdealSectionsIso i T).hom s).2
  have hresmem : resO hTW (frrCanonicalIdealGen i B) ∈ P := by
    have := hmemker ((B.e T hTW).symm 1)
    rwa [frrCanonicalIdeal_symm_one i B hTW, frrCanonicalIdeal_inc_res] at this
  rw [hgerm]
  apply le_antisymm
  · intro m hm
    obtain ⟨⟨r, t⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl m
    have hr : r ∈ P := (IsLocalization.AtPrime.mk'_mem_maximal_iff (X.presheaf.stalk p) P r t).mp hm
    rw [← hker T hT hpT] at hr
    let s := (immersionIdealSectionsIso i T).inv ⟨r, hr⟩
    have hs : (immersionIdealInclusion i).app T s = r := by
      rw [immersionIdealInclusion_app_eq]
      change (((immersionIdealSectionsIso i T).inv ≫ (immersionIdealSectionsIso i T).hom)
        ⟨r, hr⟩ : Γ(X, T)) = r
      rw [Iso.inv_hom_id]
      rfl
    have hmul := frrCanonicalIdealGen_mul i B hTW s
    rw [hs] at hmul
    rw [Ideal.mem_span_singleton']
    refine ⟨algebraMap Γ(X, T) (X.presheaf.stalk p) (B.e T hTW s) *
      IsLocalization.mk' (X.presheaf.stalk p) (1 : Γ(X, T)) t, ?_⟩
    rw [IsLocalization.mk'_eq_mul_mk'_one, hmul, map_mul]
    ring
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (X.presheaf.stalk p) P _).mpr hresmem

end ArithCoh.Faltings.CanonicalCartier
