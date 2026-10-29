import RequestProject.Deligne.ProjDet
import RequestProject.SerreLambda.IntegralDeterminantLineMaps
import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Deligne1.1 termwise exterior determinant coordinates on the ACTUAL native
integral determinant image. This construction retains finite-projective
complex terms; it does not replace a complex by generic cohomology. -/
set_option autoImplicit false
noncomputable section
open TensorProduct exteriorPower
open scoped nonZeroDivisors
namespace ArithCoh.Deligne
open ArithCoh.DRR ArithCoh.SerreLambda
variable {R K M : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [AddCommGroup M] [Module R M] {n : ℕ}

private def integralDetAlt (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    M [⋀^Fin n]→ₗ[R] K where
  toMultilinearMap := (b.det.toMultilinearMap.restrictScalars R).compLinearMap
    (fun _ => TensorProduct.mk R K M 1)
  map_eq_zero_of_eq' v i j h hij := by
    exact b.det.map_eq_zero_of_eq _ (congrArg (fun m => (1 : K) ⊗ₜ[R] m) h) hij

/-- The literal wedge-to-coordinate-determinant map on integral terms. -/
def integralExteriorCoordinate (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    (⋀[R]^n M) →ₗ[R] K :=
  alternatingMapLinearEquiv (integralDetAlt b)

/-- Its defining formula uses SAME native scalar extension and ordered wedge. -/
theorem integralExteriorCoordinate_wedge (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (v : Fin n → M) :
    integralExteriorCoordinate b (ιMulti R n v) =
      b.det (fun i => (1 : K) ⊗ₜ[R] v i) := by
  exact alternatingMapLinearEquiv_apply_ιMulti _ v

/-- The actual integral image is the native determinant ideal, not just its
class. Neither a lattice equality nor a determinant scalar is supplied. -/
theorem integralExteriorCoordinate_range (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    LinearMap.range (integralExteriorCoordinate b) = detIdeal b (canLattice R K M) := by
  rw [LinearMap.range_eq_map, ← ιMulti_span R n M, Submodule.map_span]
  unfold detIdeal
  congr 1
  ext c
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨fun i => ⟨(1 : K) ⊗ₜ[R] v i, ⟨v i, rfl⟩⟩, ?_⟩
    exact (integralExteriorCoordinate_wedge b v).symm
  · rintro ⟨v, rfl⟩
    choose w hw using fun i => (v i).property
    refine ⟨ιMulti R n w, ⟨w, rfl⟩, ?_⟩
    rw [integralExteriorCoordinate_wedge]
    congr 1
    funext i
    exact hw i

private def genericExteriorCoordinate (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    (⋀[K]^n (K ⊗[R] M)) →ₗ[K] K := alternatingMapLinearEquiv b.det

private theorem genericExteriorCoordinate_injective
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    Function.Injective (genericExteriorCoordinate b) := by
  haveI : Module.Finite K (K ⊗[R] M) := Module.Finite.of_basis b
  have hd : Module.finrank K (⋀[K]^n (K ⊗[R] M)) = Module.finrank K K := by
    rw [exteriorPower.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin,
      Nat.choose_self, Module.finrank_self]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).2
  intro c
  refine ⟨c • ιMulti K n b, ?_⟩
  rw [map_smul]
  rw [genericExteriorCoordinate, alternatingMapLinearEquiv_apply_ιMulti, b.det_self, smul_eq_mul, mul_one]

private theorem integralExteriorCoordinate_factor
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) (x : ⋀[R]^n M) :
    genericExteriorCoordinate b (extBCR K n x) = integralExteriorCoordinate b x := by
  have he : (genericExteriorCoordinate b).restrictScalars R ∘ₗ extBCR K n =
      integralExteriorCoordinate b := by
    apply LinearMap.ext_on (ιMulti_span R n M)
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.comp_apply, extBCR_ιMulti, integralExteriorCoordinate_wedge]
    exact alternatingMapLinearEquiv_apply_ιMulti b.det _
  exact LinearMap.congr_fun he x

/-- Finite-projective integral terms have no discarded torsion: the explicit
coordinate map itself is injective, by actual exterior scalar extension. -/
theorem integralExteriorCoordinate_injective [IsFractionRing R K]
    [Module.Finite R M] [Module.Projective R M]
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    Function.Injective (integralExteriorCoordinate b) := by
  have hi : Function.Injective (TensorProduct.mk R K (⋀[R]^n M) 1) := by
    apply (IsLocalizedModule.injective_iff_isRegular R⁰ _).2
    intro c
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ⋀[R]^n M) c.property
  intro x y h
  apply hi
  apply (extBCEquiv K n (M := M)).injective
  change extBC K n ((1 : K) ⊗ₜ[R] x) = extBC K n ((1 : K) ⊗ₜ[R] y)
  rw [extBC_one_tmul, extBC_one_tmul]
  apply genericExteriorCoordinate_injective b
  rw [integralExteriorCoordinate_factor, integralExteriorCoordinate_factor, h]

/-- The actual term exterior determinant IS the actual native integral
lattice, through the explicitly normalized wedge-coordinate map. -/
def integralExteriorDeterminantEquiv [IsFractionRing R K]
    [Module.Finite R M] [Module.Projective R M]
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    (⋀[R]^n M) ≃ₗ[R] detIdeal b (canLattice R K M) :=
  (LinearEquiv.ofInjective (integralExteriorCoordinate b)
    (integralExteriorCoordinate_injective b)).trans
    (LinearEquiv.ofEq _ _ (integralExteriorCoordinate_range b))

/-- The actual equivalence retains the explicit coordinate map on EVERY
exterior element, not merely on generators or Picard classes. -/
theorem integralExteriorDeterminantEquiv_coe [IsFractionRing R K]
    [Module.Finite R M] [Module.Projective R M]
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) (x : ⋀[R]^n M) :
    (integralExteriorDeterminantEquiv b x : K) = integralExteriorCoordinate b x := rfl

/-- Exact ordered wedge formula for the integral determinant equivalence. -/
theorem integralExteriorDeterminantEquiv_wedge [IsFractionRing R K]
    [Module.Finite R M] [Module.Projective R M]
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) (v : Fin n → M) :
    (integralExteriorDeterminantEquiv b (ιMulti R n v) : K) =
      b.det (fun i => (1 : K) ⊗ₜ[R] v i) := integralExteriorCoordinate_wedge b v

/-- Literal fraction-field scalar-extension square, with the existing
exterior base-change map and the same ordered coordinate determinant. -/
theorem integralExteriorCoordinate_scalarExtension
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) (c : K) (x : ⋀[R]^n M) :
    alternatingMapLinearEquiv b.det (extBC K n (c ⊗ₜ[R] x)) =
      c * integralExteriorCoordinate b x := by
  rw [extBC_tmul', map_smul]
  change c * genericExteriorCoordinate b (extBCR K n x) = _
  rw [integralExteriorCoordinate_factor]

section Transport
variable {N : Type*} [AddCommGroup N] [Module R N]

/-- Exact exterior transport formula: its scalar is the existing native
coordinate determinant of the SAME base-changed equivalence. -/
theorem integralExteriorCoordinate_transport
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (b' : Module.Basis (Fin n) K (K ⊗[R] N)) (e : M ≃ₗ[R] N) (x : ⋀[R]^n M) :
    integralExteriorCoordinate b' (exteriorPower.map n e.toLinearMap x) =
      determinantScalar b b' (baseChangeEquiv (K := K) e) * integralExteriorCoordinate b x := by
  have he : (integralExteriorCoordinate b').comp (exteriorPower.map n e.toLinearMap) =
      (determinantScalar b b' (baseChangeEquiv (K := K) e)) • integralExteriorCoordinate b := by
    apply LinearMap.ext_on (ιMulti_span R n M)
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
      integralExteriorCoordinate_wedge]
    change b'.det (fun i => (1 : K) ⊗ₜ[R] e (v i)) =
      determinantScalar b b' (baseChangeEquiv (K := K) e) *
        integralExteriorCoordinate b (ιMulti R n v)
    rw [integralExteriorCoordinate_wedge]
    have h := determinantScalar_mul_det b b' (baseChangeEquiv (K := K) e)
      (fun i => (1 : K) ⊗ₜ[R] v i)
    simpa [baseChangeEquiv] using h
  exact LinearMap.congr_fun he x

/-- WHOLE native determinant transport commutes with exterior transport on
actual integral terms, with no supplied diagram or scalar-normalization input. -/
theorem integralExteriorDeterminantEquiv_transport [IsFractionRing R K]
    [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R N] [Module.Projective R N]
    (b : Module.Basis (Fin n) K (K ⊗[R] M))
    (b' : Module.Basis (Fin n) K (K ⊗[R] N)) (e : M ≃ₗ[R] N) (x : ⋀[R]^n M) :
    integralDeterminantEquiv b b' (baseChangeEquiv (K := K) e)
      (canLattice R K M) (canLattice R K N) (canLattice_map_baseChangeEquiv e)
      (integralExteriorDeterminantEquiv b x) =
      integralExteriorDeterminantEquiv b' (exteriorPower.map n e.toLinearMap x) := by
  apply Subtype.ext
  rw [integralDeterminantEquiv_apply, integralExteriorDeterminantEquiv_coe,
    integralExteriorDeterminantEquiv_coe, integralExteriorCoordinate_transport]

end Transport

/-- The SAME normalized exterior comparison into the lattice retained by
native IntegralDeterminantData. Its equality field fixes the actual image. -/
def integralExteriorNativeDataEquiv [IsFractionRing R K]
    [Module.Finite R M] [Module.Projective R M]
    (d : IntegralDeterminantData R K M) :
    (⋀[R]^d.rank M) ≃ₗ[R] (d.lattice : Submodule R K) :=
  (integralExteriorDeterminantEquiv d.basis).trans
    (LinearEquiv.ofEq _ _ d.lattice_eq.symm)

/-- Native data do not alter the ordered determinant formula. -/
theorem integralExteriorNativeDataEquiv_wedge [IsFractionRing R K]
    [Module.Finite R M] [Module.Projective R M]
    (d : IntegralDeterminantData R K M) (v : Fin d.rank → M) :
    (integralExteriorNativeDataEquiv d (ιMulti R d.rank v) : K) =
      d.basis.det (fun i => (1 : K) ⊗ₜ[R] v i) := integralExteriorCoordinate_wedge d.basis v

end ArithCoh.Deligne
