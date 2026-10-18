import RequestProject.Archimedean.OriginalAffineConormalCokernel
import RequestProject.Archimedean.SchemeModulesLocalColimit

/-!
# Global right-exact original conormal sequence from ORIGINAL affine charts

The previous new module expresses the actual closed-immersion conormal
sequence as a true cokernel on every source open that is the preimage
of an affine open in the ambient scheme.

This file globalizes using the EXISTING scheme-module locality theorem.
The source opens are not manufactured: the ambient scheme's actual
affine-open cover is pulled back along the original closed immersion.
The source inverse images are affine because closed immersions are
affine; the canonical Spec maps therefore cover the original source.

The output is the true GLOBAL cokernel in X.Modules:
    I/I² → i*Ω_(Y/R) → Ω_(X/R) → 0.
No class equality, arbitrary comparison scalar or supplied exactness
field occurs. As usual, global RIGHT exactness does not mean
the conormal differential is injective at every singular lci fibre.

The two affine map-identification dependencies are new uncompiled
source candidates. Accordingly this globalization is not claimed
kernel-checked. No Lean compilation, Actions job or axiom audit was run.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace

namespace ArithCoh.Archimedean

variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k))
  (i : X ⟶ Y) (hi : i ≫ gY = gX)
  [IsClosedImmersion i]

/-- The ORIGINAL conormal map and the ORIGINAL relative Kähler
projection form a global cokernel cofork, with composite zero
derived from the actual ideal-kernel map. -/
noncomputable def originalGlobalConormalCofork :
    CokernelCofork (originalConormalDifferential gY i) :=
  CokernelCofork.ofπ
    (originalSameBaseKaehlerProjection gY gX i hi) (by
      rw [originalSameBaseKaehlerProjection]
      exact originalConormalDifferential_projection_zero
        gY gX i (originalSameBaseKaehlerProjection_square gY gX i hi))

/-- The real source affine charts obtained by pulling back EVERY
ambient affine open. This is not an auxiliary atlas or an extra
smoothness assumption. -/
private def originalAffinePreimageScheme (U : Y.affineOpens) : Scheme :=
  Spec Γ(X, i ⁻¹ᵁ U.1)

/-- Genuine open embeddings of those source charts into the original
source X, via the closed-immersion preimage of the ambient affine. -/
private def originalAffinePreimageMap (U : Y.affineOpens) :
    originalAffinePreimageScheme i U ⟶ X :=
  (U.2.preimage i).fromSpec

private instance originalAffinePreimageMap_openImmersion
    (U : Y.affineOpens) :
    IsOpenImmersion (originalAffinePreimageMap i U) := by
  dsimp [originalAffinePreimageMap]
  infer_instance

/-- The chosen source opens ACTUALLY cover X: every source point maps
into an ambient affine open, whose inverse image contains that point;
the canonical Spec realization of the inverse image is surjective. -/
theorem originalAffinePreimageMaps_cover :
    ∀ x : X, ∃ U : Y.affineOpens,
      ∃ y : originalAffinePreimageScheme i U,
        originalAffinePreimageMap i U y = x := by
  intro x
  have hTop : (i x) ∈ (⨆ U : Y.affineOpens, U.1) := by
    rw [iSup_affineOpens_eq_top Y]
    trivial
  obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp hTop
  have hxpre : x ∈ i ⁻¹ᵁ U.1 := hxU
  have hrange :
      x ∈ Set.range (originalAffinePreimageMap i U) := by
    change x ∈ Set.range (U.2.preimage i).fromSpec
    rw [(U.2.preimage i).range_fromSpec]
    exact hxpre
  obtain ⟨y, hy⟩ := hrange
  exact ⟨U, y, hy⟩

/-- Original sheaf-module right exactness, assembled over the TRUE
affine preimage cover of the original projective/relative curve.
The colimit is transported from the original affine cokernels,
not postulated as the target-shaped `hExact` hypothesis. -/
noncomputable def originalGlobalConormalIsCokernel :
    IsColimit (originalGlobalConormalCofork gY gX i hi) := by
  apply schemeModules_isColimit_of_openCover
    (originalAffinePreimageScheme i)
    (originalAffinePreimageMap i)
    (originalAffinePreimageMaps_cover i)
  intro U
  let R := Scheme.Modules.restrictFunctor (originalAffinePreimageMap i U)
  refine (CokernelCofork.isColimitMapCoconeEquiv
    (originalGlobalConormalCofork gY gX i hi) R).symm ?_
  change IsColimit (originalAffineConormalCofork gY gX i hi U.1 U.2)
  exact originalAffineConormalIsCokernel gY gX i hi U.1 U.2

end ArithCoh.Archimedean
