import FaltingsChiInsertion.FaltingsOriginalInsertionContraction
import FaltingsChiInsertion.RequestProject_Archimedean_ComplexPointInsertion_ExteriorExactRows

/-! Direct determinant-one corrections for the original insertion lifts.
Only the actual cohomology contraction is used; these results do not yet assert
the geometric insertion square. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh.FiniteHermitian ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalInsertion_exterior_lowerShear
    {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {n m : ℕ}
    (a : Module.Basis (Fin n) ℂ X) (b : Module.Basis (Fin m) ℂ Y)
    (v : X →ₗ[ℂ] Y) :
    exteriorMapEquiv (n+m) (lowerShear v) =
      LinearEquiv.refl ℂ (⋀[ℂ]^(n+m) (X × Y)) := by
  apply LinearEquiv.toLinearMap_injective
  apply detExterior_linearMap_ext (orderedSumBasis a b)
  change exteriorMapEquiv (n+m) (lowerShear v)
      (detVector (orderedSumBasis a b)) = detVector (orderedSumBasis a b)
  rw [exteriorMapEquiv_detVector,
    detVector_change (orderedSumBasis a b) ((orderedSumBasis a b).map (lowerShear v))]
  have hd : (orderedSumBasis a b).det
      ((orderedSumBasis a b).map (lowerShear v)) = 1 := by
    have hs : determinantScalar (orderedSumBasis a b) (orderedSumBasis a b)
        (lowerShear v) = 1 := by
      rw [orderedSumBasis, determinantScalar_reindex, determinantScalar_lowerShear]
    simpa only [determinantScalar, Module.Basis.map_apply] using hs
  rw [hd, one_smul]

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {p q r : ℕ} (d : V →ₗ[ℂ] W)
  (bH0 : Module.Basis (Fin p) ℂ (H0 d))
  (bH1 : Module.Basis (Fin q) ℂ (H1 d))
  (bA : Module.Basis (Fin r) ℂ (A d))
  (bB : Module.Basis (Fin r) ℂ (B d))

/-- Any actual lift of the acyclic differential differs by a kernel vector. -/
def originalInsertionSourceCorrection (s : A d →ₗ[ℂ] V)
    (hs : d.comp s = d.comp (A d).subtype) : A d →ₗ[ℂ] H0 d :=
  (s - (A d).subtype).codRestrict (H0 d) (by
    intro a
    change d (s a - (a : V)) = 0
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun hs a)

/-- Any actual lift of a cokernel class differs by an original boundary. -/
def originalInsertionTargetCorrection (t : H1 d →ₗ[ℂ] W)
    (ht : (B d).mkQ.comp t = (B d).mkQ.comp (H1 d).subtype) :
    H1 d →ₗ[ℂ] B d :=
  (t - (H1 d).subtype).codRestrict (B d) (by
    intro h
    exact (Submodule.Quotient.eq (B d)).mp (LinearMap.congr_fun ht h))

/-- Adapted source basis with the ORIGINAL boundary lifts. -/
def originalInsertionLiftedBasis0 (s : A d →ₗ[ℂ] V)
    (hs : d.comp s = d.comp (A d).subtype) :
    Module.Basis (Fin (p+r)) ℂ V :=
  (orderedSumBasis bH0 bA).map
    ((upperShear (originalInsertionSourceCorrection d s hs)).trans
      (harmonicSourceCoordinates d).symm)

/-- Adapted target basis with the ORIGINAL full-cokernel lifts, harmonic first. -/
def originalInsertionLiftedBasis1 (t : H1 d →ₗ[ℂ] W)
    (ht : (B d).mkQ.comp t = (B d).mkQ.comp (H1 d).subtype) :
    Module.Basis (Fin (q+r)) ℂ W :=
  (orderedSumBasis bH1 bB).map
    ((lowerShear (originalInsertionTargetCorrection d t ht)).trans
      (harmonicTargetCoordinates d).symm)

theorem originalInsertionLiftedBasis0_left (s : A d →ₗ[ℂ] V)
    (hs : d.comp s = d.comp (A d).subtype) (i : Fin p) :
    originalInsertionLiftedBasis0 d bH0 bA s hs (Fin.castAdd r i) = (bH0 i : V) := by
  simp only [originalInsertionLiftedBasis0, Module.Basis.map_apply,
    orderedSumBasis_castAdd, LinearEquiv.trans_apply, upperShear_apply, map_zero, add_zero]
  change (bH0 i : V) + (0 : V) = _
  exact add_zero _

theorem originalInsertionLiftedBasis0_right (s : A d →ₗ[ℂ] V)
    (hs : d.comp s = d.comp (A d).subtype) (i : Fin r) :
    originalInsertionLiftedBasis0 d bH0 bA s hs (Fin.natAdd p i) = s (bA i) := by
  simp only [originalInsertionLiftedBasis0, Module.Basis.map_apply,
    orderedSumBasis_natAdd, LinearEquiv.trans_apply, upperShear_apply, zero_add]
  change (s (bA i) - (bA i : V)) + (bA i : V) = _
  exact sub_add_cancel _ _

theorem originalInsertionLiftedBasis1_left (t : H1 d →ₗ[ℂ] W)
    (ht : (B d).mkQ.comp t = (B d).mkQ.comp (H1 d).subtype) (i : Fin q) :
    originalInsertionLiftedBasis1 d bH1 bB t ht (Fin.castAdd r i) = t (bH1 i) := by
  simp only [originalInsertionLiftedBasis1, Module.Basis.map_apply,
    orderedSumBasis_castAdd, LinearEquiv.trans_apply, lowerShear_apply, zero_add]
  change (t (bH1 i) - (bH1 i : W)) + (bH1 i : W) = _
  exact sub_add_cancel _ _

theorem originalInsertionLiftedBasis1_right (t : H1 d →ₗ[ℂ] W)
    (ht : (B d).mkQ.comp t = (B d).mkQ.comp (H1 d).subtype) (i : Fin r) :
    originalInsertionLiftedBasis1 d bH1 bB t ht (Fin.natAdd q i) = (bB i : W) := by
  simp only [originalInsertionLiftedBasis1, Module.Basis.map_apply,
    orderedSumBasis_natAdd, LinearEquiv.trans_apply, lowerShear_apply, map_zero, add_zero]
  change (bB i : W) + (0 : W) = _
  exact add_zero _

/-- Both lift corrections have determinant one as actual exterior maps. -/
theorem originalInsertion_liftedGenerator (s : A d →ₗ[ℂ] V)
    (hs : d.comp s = d.comp (A d).subtype) (t : H1 d →ₗ[ℂ] W)
    (ht : (B d).mkQ.comp t = (B d).mkQ.comp (H1 d).subtype) :
    detLineVector (originalInsertionLiftedBasis0 d bH0 bA s hs)
      (originalInsertionLiftedBasis1 d bH1 bB t ht) =
    detLineVector (originalInsertionAdaptedBasis0 d bH0 bA)
      (originalInsertionAdaptedBasis1 d bH1 bB) := by
  unfold originalInsertionLiftedBasis0 originalInsertionLiftedBasis1
    originalInsertionAdaptedBasis0 originalInsertionAdaptedBasis1
  rw [← detLineMap_detLineVector, detLineMap_trans]
  rw [LinearEquiv.trans_apply]
  have he : detLineMap (n := p+r) (m := q+r)
      (upperShear (originalInsertionSourceCorrection d s hs))
      (lowerShear (originalInsertionTargetCorrection d t ht)) =
      LinearEquiv.refl ℂ _ := by
    simp only [detLineMap, exteriorMapEquiv_upperShear bH0 bA,
      originalInsertion_exterior_lowerShear bH1 bB,
      LinearEquiv.refl_symm, LinearEquiv.dualMap_refl, TensorProduct.congr_refl_refl]
  rw [he, LinearEquiv.refl_apply, detLineMap_detLineVector]

/-- Direct evaluation on arbitrary actual lifts, not just harmonic representatives. -/
theorem originalInsertion_cohomology_liftedGenerator (s : A d →ₗ[ℂ] V)
    (hs : d.comp s = d.comp (A d).subtype) (t : H1 d →ₗ[ℂ] W)
    (ht : (B d).mkQ.comp t = (B d).mkQ.comp (H1 d).subtype) :
    cohomologyDeterminantEquiv d bH0 bH1 bA bB
      (detLineVector (originalInsertionLiftedBasis0 d bH0 bA s hs)
        (originalInsertionLiftedBasis1 d bH1 bB t ht)) =
      differentialDeterminant bA bB (dA d) •
        detLineVector bH0 (bH1.map (cokernelHarmonicEquiv d).symm) := by
  rw [originalInsertion_liftedGenerator,
    originalInsertion_cohomology_adaptedGenerator]

section OriginalExtensionBlock
variable {Q : Type*} [AddCommGroup Q] [Module ℂ Q]

/-- Remove only the actual boundary part of the extension block, by the
existing contracting homotopy. Its harmonic connecting component is retained. -/
theorem originalInsertion_extensionBlock_afterShear
    (e : Q →ₗ[ℂ] W) (v : V) (z : Q) :
    (d.coprod e) (upperShear (-(contractingHomotopy d).comp e) (v,z)) =
      d v + harmonicProjection1 d (e z) := by
  change d (v + -(contractingHomotopy d (e z))) + e z = _
  rw [map_add, map_neg]
  have h := differential_contractingHomotopy_add_harmonic d (e z)
  have he : e z - d (contractingHomotopy d (e z)) =
      harmonicProjection1 d (e z) := by
    calc
      _ = (d (contractingHomotopy d (e z)) + harmonicProjection1 d (e z)) -
          d (contractingHomotopy d (e z)) :=
        congrArg (fun w => w - d (contractingHomotopy d (e z))) h.symm
      _ = _ := add_sub_cancel_left _ _
  calc
    _ = d v + (e z - d (contractingHomotopy d (e z))) := by abel
    _ = _ := by rw [he]

/-- The correction is determinant one in the actual cochain product frame. -/
theorem originalInsertion_extensionBlock_shearDeterminant {n : ℕ}
    (bV : Module.Basis (Fin (p+r)) ℂ V) (bQ : Module.Basis (Fin n) ℂ Q)
    (e : Q →ₗ[ℂ] W) :
    exteriorMapEquiv ((p+r)+n) (upperShear (-(contractingHomotopy d).comp e)) =
      LinearEquiv.refl ℂ _ :=
  exteriorMapEquiv_upperShear bV bQ _
end OriginalExtensionBlock

end ArithCoh.Faltings.RiemannRochConstruction
