import RequestProject.Archimedean.OriginalAffineKaehlerProjectionModule
import RequestProject.Archimedean.OriginalAffineDifferentialUnitValues
import RequestProject.Archimedean.ExtensionCotangentSpaceHomExt

/-!
# The ORIGINAL geometric Kähler projection equals algebraic toKaehler

The original sheaf map `Scheme.Hom.kaehlerPullbackMap` is restricted to
a genuine source chart of the closed immersion, then expressed through
the independently derived original ambient/source sheaf equivalences.
On each ORIGINAL differentiated ambient section the result is the
Kähler differential of its image under the original structural ring
map. Hence, by the existing universal cotangent-space hom-ext theorem,
the whole geometric map equals the actual `Extension.toKaehler`.

This repairs the archived October 12 source candidate's giant
`hv.trans hr` elaboration with direct rewriting of the original
unit-value square. The imported carrier/unit producer lemmas are
reused unchanged.

NO Lean compilation or axiom audit was run. This is a candidate
for the original geometric arrow, not yet an accepted proof receipt.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k))
  (i : X ⟶ Y) (hi : i ≫ gY = gX)
  [IsClosedImmersion i] (U : Y.Opens) (hU : IsAffineOpen U)

set_option maxRecDepth 4096 in
/-- The ORIGINAL geometric sheaf projection has the exact universal
derivative formula on every actual ambient equation coordinate. -/
theorem originalAffineKaehlerProjectionModule_tmul_D (a : Γ(Y, U)) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    let P := originalClosedImmersionAffineExtension gY gX i hi U hU
    originalAffineKaehlerProjectionModule gY gX i hi U hU
      ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring]
        KaehlerDifferential.D k P.Ring a) =
      KaehlerDifferential.D k Γ(X, i ⁻¹ᵁ U) (i.app U a) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  let T := tilde.functor Γ(X, i ⁻¹ᵁ U)
  let q := originalAffineKaehlerProjectionModule gY gX i hi U hU
  let eΩ := originalClosedAffineCotangentSpaceIso gY gX i hi U hU
  let eX := affineOpenKaehlerTildeIso gX (hU.preimage i).fromSpec
    (originalAffineChart_over gX (i ⁻¹ᵁ U) (hU.preimage i))
  let π := (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
    (originalSameBaseKaehlerProjection gY gX i hi)
  let s := originalAffinePullbackUnitSection i U hU gY.kaehler
    (gY.kaehlerToSections U (KaehlerDifferential.D k Γ(Y, U) a))
  have hSquare : eΩ.hom ≫ T.map q = π ≫ eX.inv := by
    dsimp only [T, q, eΩ, eX, π]
    rw [originalAffineKaehlerProjectionModule_map]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hv := congrArg (fun f => (Scheme.Modules.Hom.app f ⊤) s) hSquare
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hv
  have hu := originalClosedAffineCotangentSpaceIso_differential_unit_section
    gY gX i hi U hU a
  have hd := originalAffineKaehlerProjection_unitSection
    (gY := gY) (gX := gX) (i := i)
    (hi := originalSameBaseKaehlerProjection_square gY gX i hi)
    (U := U) (hU := hU) a
  have hDY : AnthropicKaehlerPullback.OmegaPull.dK gY U a =
      KaehlerDifferential.D k Γ(Y, U) a := rfl
  have hDX : AnthropicKaehlerPullback.OmegaPull.dK gX (i ⁻¹ᵁ U) (i.app U a) =
      KaehlerDifferential.D k Γ(X, i ⁻¹ᵁ U) (i.app U a) := rfl
  rw [hDY, hDX] at hd
  have hmap : (homOfLE
      (show (hU.preimage i).fromSpec ''ᵁ ⊤ ≤ i ⁻¹ᵁ U by simp)) =
    eqToHom (show (hU.preimage i).fromSpec ''ᵁ ⊤ = i ⁻¹ᵁ U by simp) :=
    Subsingleton.elim _ _
  rw [hmap] at hd
  have ha := originalAffineKaehlerTildeIso_original_differential_coordinate
    (gY := gX) (U := i ⁻¹ᵁ U) (hU := hU.preimage i) (i.app U a)
  change (T.map q).app ⊤ (eΩ.hom.app ⊤ s) =
    eX.inv.app ⊤ (π.app ⊤ s) at hv
  change π.app ⊤ s = _ at hd
  rw [hu, hd, ha] at hv
  have hn := affineTilde_map_unit_section
    (B := Γ(X, i ⁻¹ᵁ U)) q
      ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring]
        KaehlerDifferential.D k P.Ring a)
  have heq :
      (tilde.isoTop
        (ModuleCat.of Γ(X, i ⁻¹ᵁ U)
          (KaehlerDifferential k Γ(X, i ⁻¹ᵁ U)))).hom
          (q ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring]
              KaehlerDifferential.D k P.Ring a)) =
      (tilde.isoTop
        (ModuleCat.of Γ(X, i ⁻¹ᵁ U)
          (KaehlerDifferential k Γ(X, i ⁻¹ᵁ U)))).hom
          (KaehlerDifferential.D k Γ(X, i ⁻¹ᵁ U) (i.app U a)) :=
    hn.symm.trans hv
  exact (tilde.isoTop
    (ModuleCat.of Γ(X, i ⁻¹ᵁ U)
      (KaehlerDifferential k Γ(X, i ⁻¹ᵁ U)))).toLinearEquiv.injective heq

/-- As equality of actual module arrows, the restricted ORIGINAL
sheaf-theoretic Kähler projection is exactly the algebraic
projection from the ORIGINAL affine cotangent complex. -/
theorem originalAffineKaehlerProjectionModule_eq_toKaehler :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    originalAffineKaehlerProjectionModule gY gX i hi U hU =
      ModuleCat.ofHom
        (originalClosedImmersionAffineExtension gY gX i hi U hU).toKaehler := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  apply ModuleCat.hom_ext
  apply extensionCotangentSpace_hom_ext P
  intro a
  change originalAffineKaehlerProjectionModule gY gX i hi U hU
      ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring]
        KaehlerDifferential.D k P.Ring a) =
    P.toKaehler ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring]
        KaehlerDifferential.D k P.Ring a)
  rw [originalAffineKaehlerProjectionModule_tmul_D]
  simp only [Algebra.Extension.toKaehler,
    KaehlerDifferential.mapBaseChange_tmul,
    KaehlerDifferential.map_D, one_smul]
  rfl

end ArithCoh.Archimedean
