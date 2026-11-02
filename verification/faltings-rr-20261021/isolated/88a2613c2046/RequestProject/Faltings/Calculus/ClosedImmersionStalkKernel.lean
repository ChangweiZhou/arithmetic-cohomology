module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Localization.Ideal

/-! The actual affine closed-immersion stalk kernel.  This is the
localization step between the original section quotient and the genuine
vertical-fibre stalk quotient used in the RR local-length calculation. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.Faltings.Calculus

/-- Localizing a surjective ring map localizes its actual kernel. The
denominator condition describes the same source and target primes. -/
theorem surjective_localized_kernel
    {R S Rₚ Sₚ : Type*} [CommRing R] [CommRing S]
    [CommRing Rₚ] [CommRing Sₚ]
    [Algebra R Rₚ] [Algebra S Sₚ]
    (M : Submonoid R) (N : Submonoid S)
    [IsLocalization M Rₚ] [IsLocalization N Sₚ]
    (f : R →+* S) (hf : Function.Surjective f)
    (g : Rₚ →+* Sₚ)
    (hcomm : g.comp (algebraMap R Rₚ) = (algebraMap S Sₚ).comp f)
    (hdenom : ∀ r, f r ∈ N ↔ r ∈ M) :
    RingHom.ker g = (RingHom.ker f).map (algebraMap R Rₚ) := by
  apply le_antisymm
  · rw [← IsLocalization.map_comap M Rₚ (RingHom.ker g)]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    have hzero : algebraMap S Sₚ (f a) = 0 := by
      change g (algebraMap R Rₚ a) = 0 at ha
      exact (RingHom.congr_fun hcomm a).symm.trans ha
    obtain ⟨b, hb⟩ := (IsLocalization.map_eq_zero_iff N Sₚ (f a)).mp hzero
    obtain ⟨c, hc⟩ := hf (b : S)
    apply (IsLocalization.algebraMap_mem_map_algebraMap_iff M Rₚ
      (RingHom.ker f) a).mpr
    refine ⟨c, (hdenom c).mp (hc.symm ▸ b.property), ?_⟩
    change f (c * a) = 0
    rw [map_mul, hc]
    exact hb
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change g (algebraMap R Rₚ a) = 0
    change f a = 0 at ha
    calc
      g (algebraMap R Rₚ a) = algebraMap S Sₚ (f a) := RingHom.congr_fun hcomm a
      _ = 0 := by rw [ha, map_zero]

/-- On an actual affine scheme, the kernel of the original closed
immersion's stalk map is the germ-image of its original section kernel.
There is no assumed stalk-kernel comparison. -/
theorem closedImmersion_stalkMap_kernel_of_isAffine
    {X Y : Scheme} (f : X ⟶ Y) [IsClosedImmersion f] [IsAffine Y]
    (x : X) :
    RingHom.ker (f.stalkMap x).hom =
      (RingHom.ker f.appTop.hom).map
        (Y.presheaf.germ ⊤ (f x) (by trivial)).hom := by
  letI : IsAffine X := isAffine_of_isAffineHom f
  letI := Y.presheaf.algebra_section_stalk ⟨f x, (by trivial : f x ∈ (⊤ : Y.Opens))⟩
  letI := X.presheaf.algebra_section_stalk ⟨x, (by trivial : x ∈ (⊤ : X.Opens))⟩
  let p := (isAffineOpen_top Y).primeIdealOf ⟨f x, trivial⟩
  let q := (isAffineOpen_top X).primeIdealOf ⟨x, trivial⟩
  letI := (isAffineOpen_top Y).isLocalization_stalk ⟨f x, trivial⟩
  letI := (isAffineOpen_top X).isLocalization_stalk ⟨x, trivial⟩
  have hp : q.comap f.appTop.hom = p := by
    simpa [Scheme.Hom.appLE, Scheme.Hom.appTop] using
      (IsAffineOpen.comap_primeIdealOf_appLE (f := f) ⊤ (isAffineOpen_top Y)
        ⊤ (isAffineOpen_top X) (by simp) (by trivial : x ∈ (⊤ : X.Opens)))
  apply surjective_localized_kernel p.asIdeal.primeCompl q.asIdeal.primeCompl
    f.appTop.hom (f.app_surjective ⊤ (isAffineOpen_top Y)) (f.stalkMap x).hom
  · ext a
    change (f.stalkMap x).hom ((Y.presheaf.germ ⊤ (f x) trivial).hom a) =
      (X.presheaf.germ ⊤ x trivial).hom (f.appTop.hom a)
    simpa [Scheme.Hom.appTop, TopCat.Presheaf.germ_res_apply] using
      (Scheme.Hom.germ_stalkMap_apply f ⊤ x trivial a)
  · intro a
    change f.appTop.hom a ∉ q.asIdeal ↔ a ∉ p.asIdeal
    rw [← hp]
    rfl

end ArithCoh.Faltings.Calculus
