import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization

/-! # Functoriality of the actual determinant transport (Λ lane, M5f)

`ActualSwapCohomology.determinantEquiv φ s` (the map λ(A) ≃ λ(B) induced on determinant
lines of cohomology by a sheaf isomorphism `s : A ≅ B`) is functorial:
* `faltingsLambdaDet_trans`: `det (s ≪≫ t) = det s ≫ det t`;
* `faltingsLambdaDet_refl`: `det (Iso.refl A) = id`;
* `faltingsLambdaDet_symm`: `det s.symm = (det s).symm`.
The proofs go through the cast-free form `cohomologyExteriorTransport_eq_determinantEquiv`;
the exterior-degree casts are removed by equality induction.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.SheafCoh ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct

namespace ArithCoh.Faltings.LambdaWord

section Exterior
variable {V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

theorem faltingsLambda_exteriorDegreeCongr_map {i j : ℕ} (h : i = j) (f : V ≃ₗ[ℂ] W)
    (x : ⋀[ℂ]^i V) :
    exteriorMapEquiv j f (exteriorDegreeCongr V h x) =
      exteriorDegreeCongr W h (exteriorMapEquiv i f x) := by
  subst h
  rfl

theorem faltingsLambda_exteriorDegreeCongr_trans {i j k : ℕ} (h1 : i = j) (h2 : j = k)
    (x : ⋀[ℂ]^i V) :
    exteriorDegreeCongr V h2 (exteriorDegreeCongr V h1 x) =
      exteriorDegreeCongr V (h1.trans h2) x := by
  subst h1
  subst h2
  rfl

theorem faltingsLambda_topExteriorTransport_trans (e : V ≃ₗ[ℂ] W) (f : W ≃ₗ[ℂ] U) :
    topExteriorTransport (e.trans f) =
      (topExteriorTransport e).trans (topExteriorTransport f) := by
  apply LinearEquiv.ext
  intro x
  simp only [topExteriorTransport, LinearEquiv.trans_apply, exteriorMapEquiv_trans]
  rw [faltingsLambda_exteriorDegreeCongr_map, faltingsLambda_exteriorDegreeCongr_trans]

end Exterior

section Cohomology
variable {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module ℂ A0] [AddCommGroup A1] [Module ℂ A1]
  [AddCommGroup B0] [Module ℂ B0] [AddCommGroup B1] [Module ℂ B1]
  [AddCommGroup C0] [Module ℂ C0] [AddCommGroup C1] [Module ℂ C1]

theorem faltingsLambda_cohomologyExteriorTransport_trans
    (e0 : A0 ≃ₗ[ℂ] B0) (e1 : A1 ≃ₗ[ℂ] B1) (f0 : B0 ≃ₗ[ℂ] C0) (f1 : B1 ≃ₗ[ℂ] C1) :
    cohomologyExteriorTransport (e0.trans f0) (e1.trans f1) =
      (cohomologyExteriorTransport e0 e1).trans (cohomologyExteriorTransport f0 f1) := by
  simp only [cohomologyExteriorTransport, faltingsLambda_topExteriorTransport_trans,
    LinearEquiv.trans_symm, ← LinearEquiv.dualMap_trans, TensorProduct.congr_trans]

end Cohomology

section Determinant
variable {X : Scheme.{0}}
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(X, ⊤))

theorem faltingsLambda_cohomologyEquiv_trans {A B D : X.Modules} (s : A ≅ B) (t : B ≅ D)
    (j : ℕ) :
    ActualSwapCohomology.cohomologyEquiv φ (s ≪≫ t) j =
      (ActualSwapCohomology.cohomologyEquiv φ s j).trans
        (ActualSwapCohomology.cohomologyEquiv φ t j) := by
  apply LinearEquiv.ext
  intro x
  change ArithCoh.TwistGeneration.cohomologyLinearMap φ (s.hom ≫ t.hom) j x = _
  rw [ActualSwapCohomology.map_comp]
  rfl

theorem faltingsLambda_cohomologyEquiv_refl (A : X.Modules) (j : ℕ) :
    ActualSwapCohomology.cohomologyEquiv φ (Iso.refl A) j = LinearEquiv.refl ℂ _ := by
  apply LinearEquiv.ext
  intro x
  change ArithCoh.TwistGeneration.cohomologyLinearMap φ (𝟙 A) j x = x
  rw [ActualSwapCohomology.map_id]
  rfl

/-- `det (s ≪≫ t) = det s ≫ det t`. -/
theorem faltingsLambdaDet_trans {A B D : X.Modules} (s : A ≅ B) (t : B ≅ D) :
    ActualSwapCohomology.determinantEquiv φ (s ≪≫ t) =
      (ActualSwapCohomology.determinantEquiv φ s).trans
        (ActualSwapCohomology.determinantEquiv φ t) := by
  rw [← cohomologyExteriorTransport_eq_determinantEquiv,
    ← cohomologyExteriorTransport_eq_determinantEquiv,
    ← cohomologyExteriorTransport_eq_determinantEquiv,
    faltingsLambda_cohomologyEquiv_trans, faltingsLambda_cohomologyEquiv_trans,
    faltingsLambda_cohomologyExteriorTransport_trans]

/-- `det (Iso.refl A) = id`. -/
theorem faltingsLambdaDet_refl (A : X.Modules) :
    ActualSwapCohomology.determinantEquiv φ (Iso.refl A) = LinearEquiv.refl ℂ _ := by
  rw [← cohomologyExteriorTransport_eq_determinantEquiv,
    faltingsLambda_cohomologyEquiv_refl, faltingsLambda_cohomologyEquiv_refl,
    cohomologyExteriorTransport_refl]

theorem faltingsLambdaDet_trans_apply {A B D : X.Modules} (s : A ≅ B) (t : B ≅ D) (x) :
    ActualSwapCohomology.determinantEquiv φ (s ≪≫ t) x =
      ActualSwapCohomology.determinantEquiv φ t
        (ActualSwapCohomology.determinantEquiv φ s x) := by
  rw [faltingsLambdaDet_trans]
  rfl

theorem faltingsLambdaDet_refl_apply (A : X.Modules) (x) :
    ActualSwapCohomology.determinantEquiv φ (Iso.refl A) x = x := by
  rw [faltingsLambdaDet_refl]
  rfl

/-- Determinant transport only depends on the isomorphism. -/
theorem faltingsLambdaDet_congr {A B : X.Modules} {s t : A ≅ B} (h : s = t) (x) :
    ActualSwapCohomology.determinantEquiv φ s x =
      ActualSwapCohomology.determinantEquiv φ t x := by
  rw [h]

/-- `det s.symm = (det s).symm`. -/
theorem faltingsLambdaDet_symm {A B : X.Modules} (s : A ≅ B) :
    ActualSwapCohomology.determinantEquiv φ s.symm =
      (ActualSwapCohomology.determinantEquiv φ s).symm := by
  apply LinearEquiv.ext
  intro y
  apply (ActualSwapCohomology.determinantEquiv φ s).injective
  rw [LinearEquiv.apply_symm_apply, ← faltingsLambdaDet_trans_apply,
    faltingsLambdaDet_congr φ (Iso.symm_self_id s), faltingsLambdaDet_refl_apply]

end Determinant
end ArithCoh.Faltings.LambdaWord
