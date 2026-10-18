import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIncidenceKernelPushforward
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalAffineIncidenceKernel
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.RingTheory.Ideal.Maps

/-!
# Recover the TRUE original D-incidence ideal by actual quotient-ring pullback

Let i:D→T be the original relative ordered doubled-point closed
immersion and j1,j2:B→D its actual two incidence sections.
The original tautological sections satisfy
    j1≫i = s1,    j2≫i = s2.

Pinned Mathlib's ORIGINAL SCHEME IDEAL functoriality says

    (j≫i).ker = (j.ker).map i

without requiring a diagram of abstract proxies. Thus the
genuine *global ideal-sheaf data* obey

    (j1.ker).map i = I1,   (j2.ker).map i = I2.

Because the genuine i is a closed immersion, on EVERY real
affine U⊂T the ring restriction
    ρ_U : O_T(U) ↠ O_D(i^{-1}U)
is surjective. The pinned ideal map theorem and the exact
surjective ideal correspondence therefore produce

    (I1(U)).map ρ_U = j1.ker(i^{-1}U)
    (I2(U)).map ρ_U = j2.ker(i^{-1}U).

These are the missing ACTUAL AFFINE IMAGE formulas connecting
the earlier abstract kernel I1/(I1I2) to the original D-side
incidence ideal sheaf. They hold INCLUDING the nonreduced
diagonal and require no selected equation or basis.

The next categorical step is to turn these exact affine
correspondences into one honest O_T-module isomorphism
i_*(j1.ker.toModules) ≅ ker(i_* O_D→s1_*O_B),
compatible with restrictions, then push along d.

No Lean/Lake compilation or CI, no new branch.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Globally, the FIRST true original section ideal is the
scheme-theoretic image ideal of the real incidence section
inside the actual doubled-point closed subscheme. -/
theorem complexFibreOriginalOrderedFirstIncidenceIdeal_mapImmersion :
    ((complexFibreOriginalOrderedDoubleFirstSection C σ).ker).map
      (complexFibreOriginalOrderedDoubleImmersion C σ) =
        (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker := by
  rw [Scheme.IdealSheafData.map_ker]
  rw [complexFibreOriginalOrderedDoubleFirstSection_fac]

/-- Same genuine scheme-level global ideal identity for the
SECOND tautological incidence section. -/
theorem complexFibreOriginalOrderedSecondIncidenceIdeal_mapImmersion :
    ((complexFibreOriginalOrderedDoubleSecondSection C σ).ker).map
      (complexFibreOriginalOrderedDoubleImmersion C σ) =
        (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker := by
  rw [Scheme.IdealSheafData.map_ker]
  rw [complexFibreOriginalOrderedDoubleSecondSection_fac]

/-- At EVERY actual original affine open U⊂T, the closed immersion
i:D→T induces a SURJECTIVE ring map of structure sections.
No finite-flatness assumption is needed. -/
theorem complexFibreOriginalOrderedImmersion_affine_surjective
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    Function.Surjective
      ((complexFibreOriginalOrderedDoubleImmersion C σ).app U.1).hom := by
  letI : IsClosedImmersion (complexFibreOriginalOrderedDoubleImmersion C σ) :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  exact (complexFibreOriginalOrderedDoubleImmersion C σ).app_surjective U.1 U.2

/-- The closed immersion `D → T` is an affine morphism, so affine opens
pull back to affine opens. -/
instance complexFibreOriginalOrderedDoubleImmersion_isAffineHom :
    IsAffineHom (complexFibreOriginalOrderedDoubleImmersion C σ) := by
  haveI := complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  infer_instance

/-- On each original affine U of T, the TRUE ideal of the
first incidence j1 INSIDE D is exactly the image under the
actual surjective ring restriction of I1(U).

This is the mathematically missing map from the original
T-side Cartier equation to the original D-side ideal. -/
theorem complexFibreOriginalOrderedFirstIncidenceIdeal_affine_image
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let i := complexFibreOriginalOrderedDoubleImmersion C σ
    ( (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal U ).map
      (i.app U.1).hom =
    ((complexFibreOriginalOrderedDoubleFirstSection C σ).ker).ideal
      ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ := by
  dsimp only
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let j := complexFibreOriginalOrderedDoubleFirstSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  let W : (complexFibreOriginalOrderedDoubleScheme C σ).affineOpens :=
    ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩
  let ρ := (i.app U.1).hom
  have hContract :
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal U =
        (j.ker.ideal W).comap ρ := by
    rw [← complexFibreOriginalOrderedFirstIncidenceIdeal_mapImmersion C σ]
    exact Scheme.IdealSheafData.ideal_map_of_isAffineHom j.ker i U
  rw [hContract]
  exact Ideal.map_comap_of_surjective ρ
    (complexFibreOriginalOrderedImmersion_affine_surjective C σ U)
    (j.ker.ideal W)

/-- Same genuine affine ideal restriction image identity
for the SECOND original incidence section, including all
diagonal parameter values and nilpotent fibre directions. -/
theorem complexFibreOriginalOrderedSecondIncidenceIdeal_affine_image
    (U : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens) :
    let i := complexFibreOriginalOrderedDoubleImmersion C σ
    ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal U).map
      (i.app U.1).hom =
    ((complexFibreOriginalOrderedDoubleSecondSection C σ).ker).ideal
      ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩ := by
  dsimp only
  let i := complexFibreOriginalOrderedDoubleImmersion C σ
  let j := complexFibreOriginalOrderedDoubleSecondSection C σ
  letI : IsClosedImmersion i :=
    complexFibreOriginalOrderedDoubleImmersion_isClosed C σ
  let W : (complexFibreOriginalOrderedDoubleScheme C σ).affineOpens :=
    ⟨i ⁻¹ᵁ U.1, U.2.preimage i⟩
  let ρ := (i.app U.1).hom
  have hContract :
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal U =
        (j.ker.ideal W).comap ρ := by
    rw [← complexFibreOriginalOrderedSecondIncidenceIdeal_mapImmersion C σ]
    exact Scheme.IdealSheafData.ideal_map_of_isAffineHom j.ker i U
  rw [hContract]
  exact Ideal.map_comap_of_surjective ρ
    (complexFibreOriginalOrderedImmersion_affine_surjective C σ U)
    (j.ker.ideal W)

end ArithCoh.Archimedean
