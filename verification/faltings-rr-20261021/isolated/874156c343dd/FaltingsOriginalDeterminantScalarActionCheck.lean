import RequestProject.Archimedean.ComplexPointInsertion.ExteriorTransportNormalization

/-!
Internal construction for arithmetic Riemann--Roch.

The degree-(g-1) determinant seed must retain both H0 and inverse-dual H1.
The scalar ambiguity in a universal-section identification cancels exactly
when these two ranks agree. These are internal components of that proof,
not a claim that the norm descent or arithmetic RR has been completed.
-/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem exterior_scalar_action
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (n : ℕ) (c : ℂˣ) (x : ⋀[ℂ]^n V) :
    exteriorMapEquiv n (LinearEquiv.smulOfUnit (M := V) c) x =
      (c : ℂ)^n • x := by
  have h : (exteriorMapEquiv n (LinearEquiv.smulOfUnit (M := V) c)).toLinearMap =
      (c : ℂ)^n • (LinearMap.id : (⋀[ℂ]^n V) →ₗ[ℂ] (⋀[ℂ]^n V)) := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    change exteriorMapEquiv n (LinearEquiv.smulOfUnit (M := V) c)
      (exteriorPower.ιMulti ℂ n v) = _
    rw [exteriorMapEquiv_apply_wedge]
    change exteriorPower.ιMulti ℂ n (fun i => (c : ℂ) • v i) =
      (c : ℂ)^n • exteriorPower.ιMulti ℂ n v
    simpa using
      (exteriorPower.ιMulti ℂ n).toMultilinearMap.map_smul_univ
        (fun _ => (c : ℂ)) v
  exact LinearMap.congr_fun h x

private theorem topExterior_scalar_action
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂˣ) (x : TopExterior V) :
    topExteriorTransport (LinearEquiv.smulOfUnit (M := V) c) x =
      (c : ℂ)^(Module.finrank ℂ V) • x := by
  exact exterior_scalar_action (Module.finrank ℂ V) c x

private theorem topExterior_scalar_inverse_action
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂˣ) (x : TopExterior V) :
    (topExteriorTransport (LinearEquiv.smulOfUnit (M := V) c)).symm x =
      ((c : ℂ)^(Module.finrank ℂ V))⁻¹ • x := by
  apply (topExteriorTransport (LinearEquiv.smulOfUnit (M := V) c)).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, topExterior_scalar_action, smul_smul]
  simp [pow_ne_zero _ c.ne_zero]

private theorem topExterior_scalar_dual_action
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (c : ℂˣ) (q : Module.Dual ℂ (TopExterior V)) :
    (topExteriorTransport (LinearEquiv.smulOfUnit (M := V) c)).symm.dualMap q =
      ((c : ℂ)^(Module.finrank ℂ V))⁻¹ • q := by
  apply LinearMap.ext
  intro x
  change q ((topExteriorTransport (LinearEquiv.smulOfUnit (M := V) c)).symm x) = _
  rw [topExterior_scalar_inverse_action, map_smul]
  rfl

/-- In Euler characteristic zero, simultaneous scalar transport on the
actual two cohomology spaces acts identically on det H0 tensor dual det H1.
No vanishing of either space is used. -/
theorem cohomology_scalar_transport_euler_zero
    {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (hchi : Module.finrank ℂ V = Module.finrank ℂ W) (c : ℂˣ) :
    cohomologyExteriorTransport
      (LinearEquiv.smulOfUnit (M := V) c) (LinearEquiv.smulOfUnit (M := W) c) =
      LinearEquiv.refl ℂ (CohomologyLine V W) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x q
  change cohomologyExteriorTransport
      (LinearEquiv.smulOfUnit (M := V) c) (LinearEquiv.smulOfUnit (M := W) c)
      (x ⊗ₜ[ℂ] q) = x ⊗ₜ[ℂ] q
  rw [cohomologyExteriorTransport_tmul, topExterior_scalar_action,
    topExterior_scalar_dual_action, hchi]
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
  simp [pow_ne_zero _ c.ne_zero]

section OriginalCohomology

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration ArithCoh.Geom
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology

variable {X : Scheme.{0}}
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(X, ⊤)) (N : X.Modules)

/-- Multiplication by the original constant section on the original module
sheaf, not an independently supplied cohomology automorphism. -/
private def originalScalarHom (c : ℂ) : N ⟶ N :=
  ⟨{ app := fun U => ModuleCat.ofHom
        ((baseSec φ U.unop c) • (LinearMap.id :
          (N.val.obj U) →ₗ[Γ(X, U.unop)] (N.val.obj U)))
     naturality := fun {U V} i => by
       ext x
       have h := Scheme.Modules.map_smul N i.unop (baseSec φ U.unop c) x
       rw [resO_map, resO_baseSec] at h
       exact h.symm }⟩

private theorem originalScalarHom_forget (c : ℂ) :
    (moduleSheafToAb X).map (originalScalarHom φ N c) = baseAct φ N c := by
  apply Sheaf.hom_ext
  ext U x
  rfl

/-- The genuine scalar bundle isomorphism. -/
def originalScalarIso (c : ℂˣ) : N ≅ N where
  hom := originalScalarHom φ N c
  inv := originalScalarHom φ N ↑(c⁻¹)
  hom_inv_id := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    change baseSec φ U (↑(c⁻¹) : ℂ) • (baseSec φ U (c : ℂ) • x) = x
    rw [smul_smul, ← baseSecHom_apply, ← baseSecHom_apply, ← map_mul]
    simp
  inv_hom_id := by
    apply Scheme.Modules.hom_ext
    intro U
    ext x
    change baseSec φ U (c : ℂ) • (baseSec φ U (↑(c⁻¹) : ℂ) • x) = x
    rw [smul_smul, ← baseSecHom_apply, ← baseSecHom_apply, ← map_mul]
    simp

private theorem originalScalarIso_cohomology (c : ℂˣ) (j : ℕ) :
    cohomologyEquiv φ (originalScalarIso φ N c) j =
      LinearEquiv.smulOfUnit (M := HR φ N j) c := by
  apply LinearEquiv.ext
  intro x
  change H'map ((moduleSheafToAb X).map (originalScalarHom φ N c)) j ⊤ x = _
  rw [originalScalarHom_forget]
  rfl

/-- The actual sheaf scalar isomorphism acts trivially on its actual
cohomological determinant when chi is zero. Both original cohomology
groups remain in the carrier and may be nonzero. -/
theorem originalScalarIso_determinant_euler_zero
    (hchi : Module.finrank ℂ (HR φ N 0) = Module.finrank ℂ (HR φ N 1))
    (c : ℂˣ) :
    determinantEquiv φ (originalScalarIso φ N c) =
      LinearEquiv.refl ℂ (cohomologyLine φ N) := by
  rw [← cohomologyExteriorTransport_eq_determinantEquiv,
    originalScalarIso_cohomology, originalScalarIso_cohomology]
  exact cohomology_scalar_transport_euler_zero hchi c

/-!
SOURCE ONLY, NOT COMPILED. Same-file fragment for FaltingsRiemannRochConstruction,
inside section OriginalCohomology. It uses the existing PRIVATE
originalScalarIso_cohomology, topExterior_scalar_action and
 topExterior_scalar_dual_action; it does not replace the original sheaf map.
-/

/-- The initial determinant action required for the metric-scaled structure
sheaf. Both original cohomology ranks occur, with H1 inverse-dual action. -/
private theorem originalScalarIso_determinant_apply
    (c : ℂˣ) (x : cohomologyLine φ N) :
    determinantEquiv φ (originalScalarIso φ N c) x =
      ((c : ℂ) ^ Module.finrank ℂ (HR φ N 0) /
        (c : ℂ) ^ Module.finrank ℂ (HR φ N 1)) • x := by
  rw [← cohomologyExteriorTransport_eq_determinantEquiv,
    originalScalarIso_cohomology, originalScalarIso_cohomology]
  have h : (cohomologyExteriorTransport
      (LinearEquiv.smulOfUnit (M := HR φ N 0) c)
      (LinearEquiv.smulOfUnit (M := HR φ N 1) c)).toLinearMap =
      ((c : ℂ) ^ Module.finrank ℂ (HR φ N 0) /
        (c : ℂ) ^ Module.finrank ℂ (HR φ N 1)) •
        (LinearMap.id : CohomologyLine (HR φ N 0) (HR φ N 1) →ₗ[ℂ]
          CohomologyLine (HR φ N 0) (HR φ N 1)) := by
    apply TensorProduct.ext'
    intro a q
    change cohomologyExteriorTransport
      (LinearEquiv.smulOfUnit (M := HR φ N 0) c)
      (LinearEquiv.smulOfUnit (M := HR φ N 1) c) (a ⊗ₜ[ℂ] q) =
        ((c : ℂ) ^ Module.finrank ℂ (HR φ N 0) /
          (c : ℂ) ^ Module.finrank ℂ (HR φ N 1)) • (a ⊗ₜ[ℂ] q)
    rw [cohomologyExteriorTransport_tmul, topExterior_scalar_action,
      topExterior_scalar_dual_action]
    simpa only [div_eq_mul_inv] using
      (TensorProduct.smul_tmul_smul (R := ℂ)
        (M := TopExterior (HR φ N 0))
        (N := Module.Dual ℂ (TopExterior (HR φ N 1)))
        ((c : ℂ) ^ Module.finrank ℂ (HR φ N 0))
        (((c : ℂ) ^ Module.finrank ℂ (HR φ N 1))⁻¹) a q)
  exact LinearMap.congr_fun h x

/-- Pulling the chosen initial norm through the ACTUAL constant sheaf
isomorphism gives its scaling law; norm scaling is not a hypothesis. -/
private theorem originalScalarIso_determinant_norm
    (ν : cohomologyLine φ N → ℝ)
    (hν : ∀ (z : ℂ) x, ν (z • x) = ‖z‖ * ν x)
    (c : ℂˣ) (x : cohomologyLine φ N) :
    ν (determinantEquiv φ (originalScalarIso φ N c) x) =
      (‖(c : ℂ)‖ ^ Module.finrank ℂ (HR φ N 0) /
        ‖(c : ℂ)‖ ^ Module.finrank ℂ (HR φ N 1)) * ν x := by
  rw [originalScalarIso_determinant_apply, hν, norm_div, norm_pow, norm_pow]

/-
Exact seed specialization, not a new premise:
N = SheafOfModules.unit (complexFibre C σ).ringCatSheaf,
φ = baseHom (complexFibreMap C σ),
c = Units.mk0 ((Real.exp (-t) : ℝ) : ℂ) (by exact_mod_cast Real.exp_ne_zero (-t)).
The last coefficient is exp(-t*(h0(O)-h1(O))).
To identify it with exp(-t*(1-g)), derive h0(O)=1 as follows:
  1. Under the fixed smooth geometrically irreducible generic baseline, attach
     IsIntegral (complexFibre C σ), which is literally the pullback of
     genericFibreMap C by complexEmbeddingMap K σ. This is the remaining
     geometric application, NOT an added h0=1 hypothesis.
     Existing GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible
     and GeometricallyIntegral.isIntegral_of_subsingleton supply the integral
     part once smooth reducedness on this base change is attached.
  2. H0(unit) ≃ Γ(O) via original H0 sections; its finiteness is the checked
     complexFibre_line_cohomology_finite applied to the actual unit sheaf.
  3. IsIntegral gives IsDomain Γ(O) (Mathlib AlgebraicGeometry/Properties:230),
     finiteness gives Algebra.IsIntegral, and
     IsAlgClosed.algebraMap_bijective_of_isIntegral gives ℂ ≃ₐ[ℂ] Γ(O).
     Its original H0 linear comparison yields rank1.
  4. Use the geometric genus definition/identification with h1(O), retaining H1.
The chosen seed norm may be arbitrary up to its usual norm laws; its common
positive normalization cancels from relative chi. Identification of the whole
signed insertion family with the intended Faltings family remains separate.
-/

#check originalScalarIso_determinant_apply
#check originalScalarIso_determinant_norm
#print axioms originalScalarIso_determinant_apply
#print axioms originalScalarIso_determinant_norm

end OriginalCohomology

end ArithCoh.Faltings.RiemannRochConstruction
