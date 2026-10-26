import RequestProject.Archimedean.ComplexProjectiveAmbientComparisonChartMaps

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The exact affine-target extensionality needed by the ambient overlap proof

SOURCE-ONLY: not compiled. These helpers concern maps into one actual standard
chart and the literal projective coordinate sections. No ambient isomorphism or
chart-compatibility data is accepted as an input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.Geom

namespace ArithCoh.Archimedean

/-- A factorization through an actual open has its literal section pullback. -/
theorem ambientComparison_factor_appLE {X Y : Scheme} (U : Y.Opens)
    (f : X ⟶ U.toScheme) (h : ⊤ ≤ (f ≫ U.ι) ⁻¹ᵁ U) :
    (f ≫ U.ι).appLE U ⊤ h = U.topIso.inv ≫ f.appTop := by
  have hι : U.ι.appLE U ⊤ U.ι_preimage_self.ge = U.topIso.inv := by
    simp only [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have he := Scheme.Hom.appLE_comp_appLE f U.ι U ⊤ ⊤
    U.ι_preimage_self.ge (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_rfl)
  have htop : f.appLE ⊤ ⊤ (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_rfl) = f.appTop := by
    simpa only [Scheme.Hom.preimage_top] using
      (Scheme.Hom.appLE_eq_app f (U := ⊤))
  simpa only [hι, htop] using he.symm

/-- Restricting an actual affine-open chart preserves the ordinary restriction
map under the two canonical top-section identifications. -/
theorem ambientComparison_homOfLE_topIso {X : Scheme} {U V : X.Opens} (h : V ≤ U) :
    U.topIso.inv ≫ (X.homOfLE h).appTop ≫ V.topIso.hom =
      X.presheaf.map (homOfLE h).op := by
  simp only [Scheme.Opens.topIso_inv, Scheme.Opens.topIso_hom,
    Scheme.homOfLE_appTop, ← Functor.map_comp]
  rfl

/-- The coefficients in a canonical chart pull back by the actual structure
map, even when the source scheme is not affine. -/
theorem ambientComparison_projective_scalar {X : Scheme} (N : ℕ)
    (f : X ⟶ space ℂ N) (i : Fin (N + 1)) (hi : ⊤ ≤ f ⁻¹ᵁ standardOpen ℂ N i)
    (c : ℂ) :
    letI := (structureMap ℂ N).sectionsAlgebra (standardOpen ℂ N i)
    f.appLE (standardOpen ℂ N i) ⊤ hi
        (algebraMap ℂ Γ(space ℂ N, standardOpen ℂ N i) c) =
      affineSectionScalarMap (f ≫ structureMap ℂ N) ⊤ c := by
  letI := (structureMap ℂ N).sectionsAlgebra (standardOpen ℂ N i)
  change (affineSectionScalarMap (structureMap ℂ N) (standardOpen ℂ N i) ≫
    f.appLE (standardOpen ℂ N i) ⊤ hi).hom c = _
  simp only [affineSectionScalarMap, Category.assoc, Scheme.Hom.appLE_comp_appLE]

/-- Morphisms whose whole images lie in the same actual chart are equal once
their actual base maps and coordinate-section pullbacks are equal. -/
theorem ambientComparison_projective_hom_ext {X : Scheme} (N : ℕ)
    (f g : X ⟶ space ℂ N) (i : Fin (N + 1))
    (hf : ⊤ ≤ f ⁻¹ᵁ standardOpen ℂ N i)
    (hg : ⊤ ≤ g ⁻¹ᵁ standardOpen ℂ N i)
    (hbase : f ≫ structureMap ℂ N = g ≫ structureMap ℂ N)
    (hcoord : ∀ j : {j : Fin (N + 1) // j ≠ i},
      f.appLE (standardOpen ℂ N i) ⊤ hf (coordinateSection ℂ N i j.val) =
        g.appLE (standardOpen ℂ N i) ⊤ hg (coordinateSection ℂ N i j.val)) :
    f = g := by
  letI := (structureMap ℂ N).sectionsAlgebra (standardOpen ℂ N i)
  let c := projectiveOriginalScalarPolynomialAlgEquiv ℂ N i
  have hp : (f.appLE (standardOpen ℂ N i) ⊤ hf).hom.comp c.toRingHom =
      (g.appLE (standardOpen ℂ N i) ⊤ hg).hom.comp c.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change f.appLE (standardOpen ℂ N i) ⊤ hf (c (MvPolynomial.C r)) =
        g.appLE (standardOpen ℂ N i) ⊤ hg (c (MvPolynomial.C r))
      rw [show c (MvPolynomial.C r) =
        algebraMap ℂ Γ(space ℂ N, standardOpen ℂ N i) r from c.commutes r]
      rw [ambientComparison_projective_scalar, ambientComparison_projective_scalar, hbase]
    · intro j
      change f.appLE (standardOpen ℂ N i) ⊤ hf (c (MvPolynomial.X j)) =
        g.appLE (standardOpen ℂ N i) ⊤ hg (c (MvPolynomial.X j))
      rw [show c (MvPolynomial.X j) = coordinateSection ℂ N i j.val from
        projectiveOriginalScalarPolynomialAlgEquiv_X ℂ N i j]
      exact hcoord j
  have hs : f.appLE (standardOpen ℂ N i) ⊤ hf =
      g.appLE (standardOpen ℂ N i) ⊤ hg := by
    ext s
    obtain ⟨p, rfl⟩ := c.surjective s
    exact RingHom.congr_fun hp p
  apply (cancel_epi X.topIso.hom).1
  change (⊤ : X.Opens).ι ≫ f = (⊤ : X.Opens).ι ≫ g
  rw [← Scheme.Hom.resLE_comp_ι f hf, ← Scheme.Hom.resLE_comp_ι g hg]
  congr 1
  apply (cancel_mono (standardOpen_isAffine ℂ N i).isoSpec.hom).1
  change f.resLE (standardOpen ℂ N i) ⊤ hf ≫ (standardOpen ℂ N i).toSpecΓ =
    g.resLE (standardOpen ℂ N i) ⊤ hg ≫ (standardOpen ℂ N i).toSpecΓ
  rw [← Scheme.Opens.toSpecΓ_SpecMap_appLE f,
    ← Scheme.Opens.toSpecΓ_SpecMap_appLE g, hs]

private theorem ambientComparison_pullback_resO {X Y : Scheme} (f : X ⟶ Y)
    {U V : Y.Opens} (h : V ≤ U) {W : X.Opens} (e : W ≤ f ⁻¹ᵁ V)
    (s : Γ(Y, U)) :
    f.appLE V W e (resO h s) =
      f.appLE U W (e.trans ((Opens.map f.base).map (homOfLE h)).le) s := by
  exact congrArg (fun g : Γ(Y, U) ⟶ Γ(X, W) => g s)
    (f.map_appLE e (homOfLE h).op)

/-- The genuine ratio identity after pullback by a morphism whose image lies
in the two denominator charts. This is the identity consumed by gluing. -/
theorem ambientComparison_projective_pullback_comp {X : Scheme} (N : ℕ)
    (f : X ⟶ space ℂ N) (i j k : Fin (N + 1))
    (hi : ⊤ ≤ f ⁻¹ᵁ standardOpen ℂ N i)
    (hj : ⊤ ≤ f ⁻¹ᵁ standardOpen ℂ N j) :
    f.appLE (standardOpen ℂ N i) ⊤ hi (coordinateSection ℂ N i j) *
        f.appLE (standardOpen ℂ N j) ⊤ hj (coordinateSection ℂ N j k) =
      f.appLE (standardOpen ℂ N i) ⊤ hi (coordinateSection ℂ N i k) := by
  let U := standardOpen ℂ N i ⊓ standardOpen ℂ N j
  have hU : ⊤ ≤ f ⁻¹ᵁ U := le_inf hi hj
  have h := congrArg (f.appLE U ⊤ hU)
    (coordinateSection_comp_of_le ℂ N i j k (W := U) inf_le_left inf_le_right)
  simpa only [map_mul, ambientComparison_pullback_resO] using h

end ArithCoh.Archimedean
