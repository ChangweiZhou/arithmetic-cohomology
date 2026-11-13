module

/- Private source-only exact degree-application cut. Not compiled. -/
public import RequestProject.Faltings.Calculus.OriginalFiniteFieldAffineNonzeroLineSection
public import RequestProject.TwistGeneration.PreimageTwistedSectionsCore
public import RequestProject.TwistGeneration.ProjectiveDenominatorsCore
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion


/-! Actual nonzero positive sections from a nonempty affine inverse-image chart.
The given closed immersion and its true pushforward determine every map. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Geom ArithCoh.Projective ArithCoh.RelativeCanonical
open ArithCoh.Faltings.Calculus
namespace ArithCoh.TwistGeneration

/-- Restricting actual rank-one frames uses the canonical restriction/pullback iso. -/
theorem line_restrict_locallyRankOne {X : Scheme.{0}} (L : X.Modules)
    (hL : LocallyRankOne L) (U : X.Opens) : LocallyRankOne (L.restrict U.ι) :=
  locallyRankOne_of_iso ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app L)
    (pullback_locallyRankOne U.ι L hL)

/-- A genuine nonzero section on a nonempty affine open, in the original sheaf. -/
theorem exists_nonzero_line_section_on_affine_open {X : Scheme.{0}} [X.IsSeparated]
    (L : X.Modules) (hL : LocallyRankOne L) (U : X.Opens)
    (hU : IsAffineOpen U) [Nonempty U] : ∃ s : Γ(L, U), s ≠ 0 := by
  letI : IsAffine U.toScheme := hU
  obtain ⟨s, hs⟩ := originalAffine_lineSheaf_exists_nonzero_section
    (L.restrict U.ι) (line_restrict_locallyRankOne L hL U)
  let e : Γ(L.restrict U.ι, ⊤) ≅ Γ(L, U) :=
    L.restrictAppIso U.ι ⊤ ≪≫ L.presheaf.mapIso (eqToIso U.ι_image_top.symm).op
  refine ⟨e.hom s, ?_⟩
  intro hz
  apply hs
  have hh := congrArg e.inv hz
  simpa only [Iso.hom_inv_id_apply, map_zero] using hh

variable (R : Type) [CommRing R] (N : ℕ)
  {X : Scheme.{0}} (b : X ⟶ space R N) (L : X.Modules)

/-- The literal source module glued with the inverse image of the canonical
projective ratio cocycle. Its line/tensor identification is a separate theorem. -/
def preimageProjectiveTwistedModule (m : ℕ) : X.Modules :=
  moduleChartModule (fun j => b ⁻¹ᵁ standardOpen R N j)
    ((coordinatePowerCocycle R N (m : ℤ)).comap b) L

/-- A nonzero section on one actual affine chart extends at every sufficiently
positive twist. Neither a section nor global generation is assumed. -/
theorem exists_eventually_nonzero_preimage_twisted_section
    [Nonempty X] [X.IsSeparated] [IsClosedImmersion b]
    [((Scheme.Modules.pushforward b).obj L).IsQuasicoherent]
    (hL : LocallyRankOne L) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      ∃ s : Γ(preimageProjectiveTwistedModule R N b L m, ⊤), s ≠ 0 := by
  classical
  let x : X := Classical.choice inferInstance
  have hx : b x ∈ (⨆ j, standardOpen R N j) := by
    rw [standardOpen_covers]
    trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let U : X.Opens := b ⁻¹ᵁ standardOpen R N i
  letI : Nonempty U := ⟨⟨x, hi⟩⟩
  obtain ⟨s, hs⟩ := exists_nonzero_line_section_on_affine_open L hL U
    ((standardOpen_isAffine R N i).preimage b)
  obtain ⟨m₀, hm₀⟩ := projective_exists_eventually_twisted_coefficients R N
    ((Scheme.Modules.pushforward b).obj L) i s
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨t, ht, hi⟩ := hm₀ m hm
  have ht' := twistedModule_positive_compatible R N
    ((Scheme.Modules.pushforward b).obj L) m t ht
  refine ⟨preimageTwistedGlobalOfCompatible b (standardOpen R N)
    (coordinatePowerCocycle R N (m : ℤ)) L t ht', ?_⟩
  apply preimageTwistedGlobalOfCompatible_ne_zero b (standardOpen R N)
    (coordinatePowerCocycle R N (m : ℤ)) L t ht' i
  simpa only [hi] using hs

end ArithCoh.TwistGeneration
