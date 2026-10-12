import RequestProject.Archimedean.OriginalAffineConormalUnitValues
import RequestProject.Archimedean.OriginalAffineDifferentialUnitValues
import RequestProject.Archimedean.OriginalAffineConormalDifferentialModule

/-!
# Original geometric conormal differential = actual affine cotangent complex

This reworks the archived October 12 candidate at the two original
geometric sheaf comparison maps. That archived draft stopped at a
recursion-depth failure while chaining enormous transported equalities.
Here the comparison is simplified by rewriting the already checked
unit-section identities directly inside the actual commuting square,
without the previous `hright.trans ha` elaboration.

This is the ORIGINAL conormal sheaf differential restricted to an actual
closed-immersion affine chart, not a new abstract presentation. In the
original affine carrier the map is proved to be the actual
`Algebra.Extension.cotangentComplex`, on every true kernel generator
and hence on the entire cotangent module.

NO compilation, `#print axioms`, or CI was run. Proof source remains
a candidate until a pinned Lean check. The derived middle exactness
does not assert injectivity at a singular lci fibre.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
namespace ArithCoh.Archimedean

variable {k : Type} [CommRing k] {X Y : Scheme}
  (gY : Y ⟶ Spec (CommRingCat.of k))
  (gX : X ⟶ Spec (CommRingCat.of k))
  (i : X ⟶ Y) (hi : i ≫ gY = gX)
  [IsClosedImmersion i] (U : Y.Opens) (hU : IsAffineOpen U)

/-- Action of the ORIGINAL geometric conormal morphism on the original
affine ring-kernel class: precisely the universal equation derivative.
The source and target coordinates are the original conormal and ambient
Kähler sheaf pullbacks, not additional isomorphism hypotheses. -/
set_option maxRecDepth 4096 in
theorem originalAffineConormalDifferentialModule_mk
    (a : RingHom.ker (i.app U).hom) :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    let P := originalClosedImmersionAffineExtension gY gX i hi U hU
    originalAffineConormalDifferentialModule gY gX i hi U hU
      (Algebra.Extension.Cotangent.mk a) =
      (1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring]
        KaehlerDifferential.D k P.Ring (a.val : P.Ring) := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  let P := originalClosedImmersionAffineExtension gY gX i hi U hU
  let T := tilde.functor Γ(X, i ⁻¹ᵁ U)
  let d := originalAffineConormalDifferentialModule gY gX i hi U hU
  let e := originalClosedConormalAffineCotangentIso gY gX i hi U hU
  let eΩ := originalClosedAffineCotangentSpaceIso gY gX i hi U hU
  let δ := (Scheme.Modules.restrictFunctor (hU.preimage i).fromSpec).map
    (originalConormalDifferential gY i)
  let s := originalAffinePullbackUnitSection i U hU
    (ArithCoh.RelativeCanonical.immersionIdealSheaf i)
    ((originalIdealSectionsIso i U).inv a)
  have hSquare : e.hom ≫ T.map d = δ ≫ eΩ.hom := by
    change e.hom ≫ T.map d = δ ≫ eΩ.hom
    rw [originalAffineConormalDifferentialModule_map]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]
  have hv := congrArg (fun f => (Scheme.Modules.Hom.app f ⊤) s) hSquare
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hv
  have hu := originalClosedConormalAffineCotangentIso_unit_section
    gY gX i hi U hU a
  have hd := originalAffineConormalDifferential_unitSection
    (i := i) (U := U) (hU := hU) (gY := gY) a
  dsimp only [AnthropicKaehlerPullback.OmegaPull.dK,
    CommRingCat.KaehlerDifferential.d, CommRingCat.KaehlerDifferential.D,
    ModuleCat.Derivation.d, ModuleCat.Derivation.mk] at hd
  have ha := originalClosedAffineCotangentSpaceIso_differential_unit_section
    gY gX i hi U hU a.val
  change (T.map d).app ⊤ (e.hom.app ⊤ s) =
    eΩ.hom.app ⊤ (δ.app ⊤ s) at hv
  rw [hu, hd, ha] at hv
  have hn := affineTilde_map_unit_section (B := Γ(X, i ⁻¹ᵁ U))
    d (Algebra.Extension.Cotangent.mk a)
  have heq :
      (tilde.isoTop
        (ModuleCat.of Γ(X, i ⁻¹ᵁ U) P.CotangentSpace)).hom
        (d (Algebra.Extension.Cotangent.mk a)) =
      (tilde.isoTop
        (ModuleCat.of Γ(X, i ⁻¹ᵁ U) P.CotangentSpace)).hom
          ((1 : Γ(X, i ⁻¹ᵁ U)) ⊗ₜ[P.Ring]
            KaehlerDifferential.D k P.Ring a.val) :=
    hn.symm.trans hv
  exact (tilde.isoTop
    (ModuleCat.of Γ(X, i ⁻¹ᵁ U) P.CotangentSpace)).toLinearEquiv.injective heq

/-- The ENTIRE actual global conormal differential, transported by
the original affine sheaf comparison, is the original ring surjection's
algebraic cotangent-complex map. No injectivity/smoothness assumption
is smuggled into this equality. -/
theorem originalAffineConormalDifferentialModule_eq_cotangentComplex :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    originalAffineConormalDifferentialModule gY gX i hi U hU =
      ModuleCat.ofHom
        (originalClosedImmersionAffineExtension gY gX i hi U hU).cotangentComplex := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := Algebra.Extension.Cotangent.mk_surjective x
  exact (originalAffineConormalDifferentialModule_mk gY gX i hi U hU a).trans
    ((originalClosedImmersionAffineExtension gY gX i hi U hU).cotangentComplex_mk a).symm

/-- Genuine algebraic middle exactness for the ORIGINAL geometric
conormal map on every affine ambient chart. Global sheaf exactness
requires the original chart cover and colimit/locality argument. -/
theorem originalAffineConormalDifferentialModule_exact_toKaehler :
    letI := gY.sectionsAlgebra U
    letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
    Function.Exact (originalAffineConormalDifferentialModule gY gX i hi U hU)
      (originalClosedImmersionAffineExtension gY gX i hi U hU).toKaehler := by
  letI := gY.sectionsAlgebra U
  letI := gX.sectionsAlgebra (i ⁻¹ᵁ U)
  rw [originalAffineConormalDifferentialModule_eq_cotangentComplex]
  exact (originalClosedImmersionAffineExtension gY gX i hi U hU).exact_cotangentComplex_toKaehler

end ArithCoh.Archimedean
