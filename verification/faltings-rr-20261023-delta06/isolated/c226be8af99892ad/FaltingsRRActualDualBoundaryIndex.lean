import FaltingsRRActualBoundaryFlagHaar
import FaltingsRRVerticalAmbientDualNormalForm
import RequestProject.Faltings.ActualArithmeticChiGenericBoundary
import RequestProject.Faltings.ActualArithmeticChiCanonicalSections
import RequestProject.SerreLambda.IntegralDualDeterminant

/- 
Actual O_K boundary inclusion and its ordinary O_K dual. All generic maps,
bases, determinant lattices and mixed-coordinate maps are retained literally.
The dual determinant lattice is the inverse supplied by IntegralDualDeterminant;
the two covolume factors have the same rank and the same plain Haar measure.
No Z-dual / trace / codifferent replacement is made.
-/
noncomputable section
set_option autoImplicit false
open NumberField Module
open ArithCoh ArithCoh.DRR ArithCoh.SerreLambda ArithCoh.Faltings.ActualRR
open scoped TensorProduct nonZeroDivisors Classical

namespace ArithCoh.Faltings.RiemannRochConstruction
open ActualBoundaryFlag

variable {K : Type} [Field K] [NumberField K]
  {P0 P1 : Type} [AddCommGroup P0] [Module (𝓞 K) P0]
  [AddCommGroup P1] [Module (𝓞 K) P1]
  [Module.Finite (𝓞 K) P1] [Module.Projective (𝓞 K) P1]
  (d : P0 →ₗ[𝓞 K] P1)

private instance boundaryAmbient_torsionFree : Module.IsTorsionFree (𝓞 K) P1 :=
  (Submodule.isTorsionFree_iff_torsion_eq_bot).mpr Module.Flat.torsion_eq_bot

private instance actualBoundaryRange_projective :
    Module.Projective (𝓞 K) (LinearMap.range d) := by
  letI : Module.FinitePresentation (𝓞 K) (LinearMap.range d) :=
    Module.finitePresentation_of_finite (𝓞 K) _
  exact Module.Flat.projective_of_finitePresentation

private instance actualBoundarySaturation_projective :
    Module.Projective (𝓞 K) (saturatedBoundaries d) := by
  letI : Module.FinitePresentation (𝓞 K) (saturatedBoundaries d) :=
    Module.finitePresentation_of_finite (𝓞 K) _
  exact Module.Flat.projective_of_finitePresentation

/-- Integral-dual base change is natural for the LITERAL boundary inclusion.
The proof tests the extended forms on the actual tensors, not a square matrix. -/
theorem actualBoundary_dualChart_natural
    (φ : Module.Dual (𝓞 K) (saturatedBoundaries d)) :
    integralDualChart (K := K) (LinearMap.range d)
        ((actualBoundaryInclusion d).dualMap φ) =
      (genericActualBoundaryEquiv d K).dualMap
        (integralDualChart (K := K) (saturatedBoundaries d) φ) := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul k b =>
    change integralDualChart (K := K) (LinearMap.range d)
        ((actualBoundaryInclusion d).dualMap φ) (k ⊗ₜ[𝓞 K] b) =
      integralDualChart (K := K) (saturatedBoundaries d) φ
        (genericActualBoundaryEquiv d K (k ⊗ₜ[𝓞 K] b))
    rw [genericActualBoundaryEquiv_tmul]
    have hb : k ⊗ₜ[𝓞 K] b = k • ((1 : K) ⊗ₜ[𝓞 K] b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have hs : k ⊗ₜ[𝓞 K] actualBoundaryInclusion d b =
        k • ((1 : K) ⊗ₜ[𝓞 K] actualBoundaryInclusion d b) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hb, hs, map_smul, map_smul, integralDualChart_apply, integralDualChart_apply]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Evaluation-normalized generic equivalence of the actual dual inclusion. -/
def actualDualBoundaryGenericEquiv :
    (K ⊗[𝓞 K] Module.Dual (𝓞 K) (saturatedBoundaries d)) ≃ₗ[K]
      K ⊗[𝓞 K] Module.Dual (𝓞 K) (LinearMap.range d) :=
  (integralDualBaseChange (R := 𝓞 K) (K := K) (saturatedBoundaries d)).trans
    ((genericActualBoundaryEquiv d K).dualMap.trans
      (integralDualBaseChange (R := 𝓞 K) (K := K) (LinearMap.range d)).symm)

theorem actualDualBoundaryGenericEquiv_eq_baseChange :
    (actualDualBoundaryGenericEquiv d).toLinearMap =
      (actualBoundaryInclusion d).dualMap.baseChange K := by
  let eB : (K ⊗[𝓞 K] Module.Dual (𝓞 K) (LinearMap.range d)) ≃ₗ[K]
      Module.Dual K (K ⊗[𝓞 K] LinearMap.range d) :=
    integralDualBaseChange (R := 𝓞 K) (K := K) (LinearMap.range d)
  let eS : (K ⊗[𝓞 K] Module.Dual (𝓞 K) (saturatedBoundaries d)) ≃ₗ[K]
      Module.Dual K (K ⊗[𝓞 K] saturatedBoundaries d) :=
    integralDualBaseChange (R := 𝓞 K) (K := K) (saturatedBoundaries d)
  let eG : Module.Dual K (K ⊗[𝓞 K] saturatedBoundaries d) ≃ₗ[K]
      Module.Dual K (K ⊗[𝓞 K] LinearMap.range d) :=
    (genericActualBoundaryEquiv d K).dualMap
  let jStar : (K ⊗[𝓞 K] Module.Dual (𝓞 K) (saturatedBoundaries d)) →ₗ[K]
      K ⊗[𝓞 K] Module.Dual (𝓞 K) (LinearMap.range d) :=
    (actualBoundaryInclusion d).dualMap.baseChange K
  apply LinearMap.ext
  intro z
  apply eB.injective
  change eB (eB.symm (eG (eS z))) = eB (jStar z)
  rw [eB.apply_symm_apply]
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [eS.map_zero, eG.map_zero, jStar.map_zero, eB.map_zero]
  | tmul k φ =>
    have hS : eS (k ⊗ₜ[𝓞 K] φ) =
        k • integralDualChart (K := K) (saturatedBoundaries d) φ :=
      integralDualBaseChange_tmul (saturatedBoundaries d) k φ
    have hj : jStar (k ⊗ₜ[𝓞 K] φ) =
        k ⊗ₜ[𝓞 K] (actualBoundaryInclusion d).dualMap φ :=
      LinearMap.baseChange_tmul (actualBoundaryInclusion d).dualMap k φ
    have hB : eB (k ⊗ₜ[𝓞 K] (actualBoundaryInclusion d).dualMap φ) =
        k • integralDualChart (K := K) (LinearMap.range d)
          ((actualBoundaryInclusion d).dualMap φ) :=
      integralDualBaseChange_tmul (LinearMap.range d) k
        ((actualBoundaryInclusion d).dualMap φ)
    rw [hS, eG.map_smul, hj, hB]
    exact congrArg
      (fun ψ : Module.Dual K (K ⊗[𝓞 K] LinearMap.range d) => k • ψ)
      (actualBoundary_dualChart_natural d φ).symm
  | add x y hx hy =>
    rw [eS.map_add, eG.map_add, jStar.map_add, eB.map_add, hx, hy]

variable (s : IntegralDeterminantData (𝓞 K) K (saturatedBoundaries d))

/-- B uses exactly the S frame pulled through the literal generic inclusion. -/
def actualBoundaryCompatibleDetData :
    IntegralDeterminantData (𝓞 K) K (LinearMap.range d) :=
  IntegralDeterminantData.ofBasis (𝓞 K) K (LinearMap.range d)
    (s.basis.map (genericActualBoundaryEquiv d K).symm)

private theorem actualBoundary_compatible_coordinates (x : LinearMap.range d) :
    s.basis.repr ((1 : K) ⊗ₜ[𝓞 K] actualBoundaryInclusion d x) =
      (actualBoundaryCompatibleDetData d s).basis.repr ((1 : K) ⊗ₜ[𝓞 K] x) := rfl

/-- The actual dual inclusion has the SAME identity coordinate matrix in the
transported dual frames. This is literal integral-dual base-change naturality. -/
theorem actualDualBoundary_compatible_coordinates
    (φ : Module.Dual (𝓞 K) (saturatedBoundaries d)) :
    (actualBoundaryCompatibleDetData d s).dual.basis.repr
        ((1 : K) ⊗ₜ[𝓞 K] (actualBoundaryInclusion d).dualMap φ) =
      s.dual.basis.repr ((1 : K) ⊗ₜ[𝓞 K] φ) := by
  ext i
  change (actualBoundaryCompatibleDetData d s).basis.dualBasis.repr
      (integralDualBaseChange (R := 𝓞 K) (K := K) (LinearMap.range d)
        ((1 : K) ⊗ₜ[𝓞 K] (actualBoundaryInclusion d).dualMap φ)) i =
    s.basis.dualBasis.repr
      (integralDualBaseChange (R := 𝓞 K) (K := K) (saturatedBoundaries d)
        ((1 : K) ⊗ₜ[𝓞 K] φ)) i
  rw [Basis.dualBasis_repr, Basis.dualBasis_repr,
    integralDualBaseChange_tmul, integralDualBaseChange_tmul, one_smul, one_smul,
    actualBoundary_dualChart_natural]
  change integralDualChart (K := K) (saturatedBoundaries d) φ
      (genericActualBoundaryEquiv d K
        ((s.basis.map (genericActualBoundaryEquiv d K).symm) i)) =
    integralDualChart (K := K) (saturatedBoundaries d) φ (s.basis i)
  rw [Basis.map_apply, LinearEquiv.apply_symm_apply]

/-- The identical normalized generic determinant is one in BOTH directions.
The ordinary O_K dual is still the actual map j*, as proved above. -/
theorem actualBoundary_genericDeterminant_one :
    determinantScalar (actualBoundaryCompatibleDetData d s).basis s.basis
      (genericActualBoundaryEquiv d K) = 1 := by
  have h : (actualBoundaryCompatibleDetData d s).basis.map
      (genericActualBoundaryEquiv d K) = s.basis := by
    ext i
    change genericActualBoundaryEquiv d K
      ((genericActualBoundaryEquiv d K).symm (s.basis i)) = s.basis i
    exact LinearEquiv.apply_symm_apply _ _
  rw [← h]
  exact determinantScalar_map_basis _ _

private theorem actualBoundaryInclusion_range_eq :
    LinearMap.range (actualBoundaryInclusion d) = boundariesInsideSaturation d := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact b.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

/-- Finite-index equality for the ACTUAL O_K boundary inclusion and its dual.
Both absolute norms use the same plain Haar normalization and the same rank.
The inverse determinant lattices are the exact ones proved by
integralDualBasis_detIdeal_mul, through IntegralDeterminantData.dual. -/
theorem actualBoundary_dual_card_eq_with_frame
    (s : IntegralDeterminantData (𝓞 K) K (saturatedBoundaries d)) :
    Nat.card (Module.Dual (𝓞 K) (LinearMap.range d) ⧸
      LinearMap.range (actualBoundaryInclusion d).dualMap) =
    Nat.card (saturatedBoundaries d ⧸ boundariesInsideSaturation d) := by
  let b := actualBoundaryCompatibleDetData d s
  have hB := actualMap_card_coker_eq_norm_ratio b.basis s.basis
    (actualBoundaryInclusion d) (actualBoundary_compatible_coordinates d s)
  rw [ofBasis_lattice_eq (LinearMap.range d) b,
    ofBasis_lattice_eq (saturatedBoundaries d) s] at hB
  have hD := actualMap_card_coker_eq_norm_ratio s.dual.basis b.dual.basis
    (actualBoundaryInclusion d).dualMap (actualDualBoundary_compatible_coordinates d s)
  rw [ofBasis_lattice_eq (Module.Dual (𝓞 K) (saturatedBoundaries d)) s.dual,
    ofBasis_lattice_eq (Module.Dual (𝓞 K) (LinearMap.range d)) b.dual,
    IntegralDeterminantData.dual_lattice, IntegralDeterminantData.dual_lattice,
    latticeNorm_inv, latticeNorm_inv, inv_div_inv] at hD
  have hcard : (Nat.card (Module.Dual (𝓞 K) (LinearMap.range d) ⧸
      LinearMap.range (actualBoundaryInclusion d).dualMap) : ℝ) =
      (Nat.card (saturatedBoundaries d ⧸ boundariesInsideSaturation d) : ℝ) := by
    rw [hD, ← hB, actualBoundaryInclusion_range_eq]
  exact_mod_cast hcard

/-- No supplied determinant frame remains in the boundary-index conclusion. -/
theorem actualBoundary_dual_card_eq :
    Nat.card (Module.Dual (𝓞 K) (LinearMap.range d) ⧸
      LinearMap.range (actualBoundaryInclusion d).dualMap) =
    Nat.card (saturatedBoundaries d ⧸ boundariesInsideSaturation d) := by
  let s := IntegralDeterminantData.ofBasis (𝓞 K) K (saturatedBoundaries d)
    ((canBasis (𝓞 K) K (saturatedBoundaries d)).reindex (Fintype.equivFin _))
  exact actualBoundary_dual_card_eq_with_frame d s

/-- Integral UCT CARDINALITY for the actual negative-transpose model, with
its original torsion carrier. This follows from the explicit normal-form
cokernel equivalence and the O_K-dual boundary-index equality just proved. -/
theorem actualAmbientDualH1Torsion_card :
    Nat.card (integralH1Torsion (DRR.dualD d)) = Nat.card (integralH1Torsion d) :=
  (actualAmbientDualH1Torsion_card_eq_dualBoundaryIndex d).trans
    ((actualBoundary_dual_card_eq d).trans (torsion_card_eq_boundary_index d).symm)

end ArithCoh.Faltings.RiemannRochConstruction
