import FaltingsChiInsertion.FaltingsRRActualCompatibleExtensionRows

/-! CHECKED COMPONENT SOURCE. Read the existing cohomology determinant on
actual kernel/image and image/full-cokernel sections. This is an application
of the existing lifted-generator contraction, not a replacement contraction. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.InsertionMaps ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (d : V →ₗ[ℂ] W) {p k r : ℕ}
  (a : Module.Basis (Fin p) ℂ (H0 d))
  (c : Module.Basis (Fin k) ℂ (leftH1 d))
  (b : Module.Basis (Fin r) ℂ (B d))

def sourceBasis (s : (sourceRow d).Section) : Module.Basis (Fin (p+r)) ℂ V :=
  (orderedSumBasis a b).map ((sourceRow d).split s)

def targetBasis (t : (targetRow d).Section) : Module.Basis (Fin (k+r)) ℂ W :=
  (orderedSumBasis c b).map
    ((LinearEquiv.prodComm ℂ (leftH1 d) (B d)).trans ((targetRow d).split t))

def contraction : DetLine (p+r) (k+r) V W ≃ₗ[ℂ]
    DetLine p k (H0 d) (leftH1 d) :=
  cohomologyDeterminantEquiv d a (c.map (cokernelHarmonicEquiv d))
    (b.map (dA d).symm) b

/- Exact quotient and boundary lifts are allowed; harmonic representatives
are only used inside the already existing contraction proof. -/
omit [FiniteDimensional ℂ W] in
theorem contraction_sections (s : (sourceRow d).Section) (t : (targetRow d).Section) :
    contraction d a c b (detLineVector (sourceBasis d a b s) (targetBasis d c b t)) =
      detLineVector a c := by
  let sA : A d →ₗ[ℂ] V := s.val.comp (dA d).toLinearMap
  have hsA : d.comp sA = d.comp (A d).subtype := by
    apply LinearMap.ext
    intro z
    exact congrArg Subtype.val (LinearMap.congr_fun s.property (dA d z))
  let tH : H1 d →ₗ[ℂ] W := t.val.comp (cokernelHarmonicEquiv d).symm.toLinearMap
  have htH : (B d).mkQ.comp tH = (B d).mkQ.comp (H1 d).subtype := by
    apply LinearMap.ext
    intro z
    exact LinearMap.congr_fun t.property ((cokernelHarmonicEquiv d).symm z)
  have h0 : originalInsertionLiftedBasis0 d a (b.map (dA d).symm) sA hsA =
      sourceBasis d a b s := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [originalInsertionLiftedBasis0_left]
      simp only [sourceBasis, Module.Basis.map_apply, orderedSumBasis_castAdd,
        ExactRow.split_apply, map_zero, add_zero]
      rfl
    · rw [originalInsertionLiftedBasis0_right]
      simp only [sourceBasis, Module.Basis.map_apply, orderedSumBasis_natAdd,
        ExactRow.split_apply, map_zero, zero_add, sA, LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  have h1 : originalInsertionLiftedBasis1 d (c.map (cokernelHarmonicEquiv d)) b tH htH =
      targetBasis d c b t := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [originalInsertionLiftedBasis1_left]
      simp only [targetBasis, Module.Basis.map_apply, orderedSumBasis_castAdd,
        LinearEquiv.trans_apply, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
        ExactRow.split_apply,
        map_zero, zero_add, tH, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
    · rw [originalInsertionLiftedBasis1_right]
      simp only [targetBasis, Module.Basis.map_apply, orderedSumBasis_natAdd,
        LinearEquiv.trans_apply, LinearEquiv.prodComm_apply, Prod.swap_prod_mk,
        ExactRow.split_apply,
        map_zero, add_zero]
      rfl
  have hc : (c.map (cokernelHarmonicEquiv d)).map (cokernelHarmonicEquiv d).symm = c := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    exact (cokernelHarmonicEquiv d).symm_apply_apply _
  have hd : differentialDeterminant (b.map (dA d).symm) b (dA d) = 1 := by
    change b.det (fun i => dA d ((dA d).symm (b i))) = 1
    simp only [LinearEquiv.apply_symm_apply, Module.Basis.det_self]
  have hh := originalInsertion_cohomology_liftedGenerator d a
    (c.map (cokernelHarmonicEquiv d)) (b.map (dA d).symm) b sA hsA tH htH
  rw [h0, h1, hc, hd, one_smul] at hh
  exact hh

/- The same actual contraction on every determinant vector, in the exact
section-adapted frames. No scalar comparison is an input. -/
omit [FiniteDimensional ℂ W] in
theorem contraction_sections_coordinate (s : (sourceRow d).Section)
    (t : (targetRow d).Section) (x : DetLine (p+r) (k+r) V W) :
    contraction d a c b x =
      detLineCoordinate (sourceBasis d a b s) (targetBasis d c b t) x •
        detLineVector a c := by
  conv_lhs => rw [← detLineVector_reconstruct
    (sourceBasis d a b s) (targetBasis d c b t) x]
  rw [map_smul, contraction_sections]

end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
