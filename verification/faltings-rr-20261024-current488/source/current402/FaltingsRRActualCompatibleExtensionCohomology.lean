import FaltingsRRActualCompatibleProductL2
import FaltingsRRActualCompatibleExtensionFrameScalars

/-! CHECKED COMPONENT SOURCE. The actual compatible-extension cochain
insertion followed by the EXISTING cohomology determinant is the EXISTING
imageFiveTermInsertion, with its explicit Koszul sign. No comparison scalar
or square is assumed, and neither full H1 is discarded. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.InsertionMaps ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension

section DegreeOnly
variable {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {n m : ℕ}

def lineDegree (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W) :
    DetLine n m V W ≃ₗ[ℂ] CohomologyLine V W :=
  TensorProduct.congr (exteriorDegreeCongr V (basisLength_eq_finrank a))
    (exteriorDegreeCongr W (basisLength_eq_finrank b)).symm.dualMap

def topCoordinate (a : Module.Basis (Fin n) ℂ V) : TopExterior V ≃ₗ[ℂ] ℂ :=
  (exteriorDegreeCongr V (basisLength_eq_finrank a)).symm.trans (detCoordinate a)

def topLineVector (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W) :
    CohomologyLine V W := lineDegree a b (detLineVector a b)

def topLineCoordinate (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W) :
    CohomologyLine V W ≃ₗ[ℂ] ℂ := (lineDegree a b).symm.trans (detLineCoordinate a b)

@[simp] theorem topCoordinate_topDetVector (a : Module.Basis (Fin n) ℂ V) :
    topCoordinate a (topDetVector a) = 1 := by
  simp only [topCoordinate, topDetVector, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, detCoordinate_detVector]

 theorem topLineVector_tmul (a : Module.Basis (Fin n) ℂ V)
    (b : Module.Basis (Fin m) ℂ W) :
    topLineVector a b = topDetVector a ⊗ₜ[ℂ] (topCoordinate b).toLinearMap := rfl

 theorem topLineVector_spans (a : Module.Basis (Fin n) ℂ V)
    (b : Module.Basis (Fin m) ℂ W) (x : CohomologyLine V W) :
    topLineCoordinate a b x • topLineVector a b = x := by
  apply (lineDegree a b).symm.injective
  simp only [map_smul, topLineVector, LinearEquiv.symm_apply_apply,
    topLineCoordinate, LinearEquiv.trans_apply, detLineVector_reconstruct]

 theorem topLineVector_change {n' m' : ℕ}
    (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W)
    (a' : Module.Basis (Fin n') ℂ V) (b' : Module.Basis (Fin m') ℂ W)
    (hn : n'=n) (hm : m'=m) :
    topLineVector a' b' =
      (a.det (a'.reindex (finCongr hn)) * (b'.reindex (finCongr hm)).det b) •
        topLineVector a b := by
  subst n' m'
  simp only [finCongr_refl, Module.Basis.reindex_refl]
  have hdegree : lineDegree a' b' = lineDegree a b := rfl
  apply (topLineCoordinate a b).injective
  simp only [topLineCoordinate, topLineVector, hdegree, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, map_smul, detLineVector,
    detLineCoordinate_apply_tmul, detCoordinate_apply_detVector,
    LinearEquiv.coe_coe, smul_eq_mul, Module.Basis.det_self, mul_one]

end DegreeOnly

section ActualContraction
variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (d : V →ₗ[ℂ] W) {p k r : ℕ}
  (a : Module.Basis (Fin p) ℂ (H0 d))
  (c : Module.Basis (Fin k) ℂ (leftH1 d))
  (b : Module.Basis (Fin r) ℂ (B d))

/-- Only exterior-degree equalities surround the existing contraction. -/
def contractionInFrames : CohomologyLine V W ≃ₗ[ℂ] CohomologyLine (H0 d) (leftH1 d) :=
  (lineDegree (sourceBasis d a b (sourceRow d).chooseSection)
    (targetBasis d c b (targetRow d).chooseSection)).symm.trans
      ((contraction d a c b).trans (lineDegree a c))

 theorem contractionInFrames_independent {p' k' r' : ℕ}
    (a' : Module.Basis (Fin p') ℂ (H0 d))
    (c' : Module.Basis (Fin k') ℂ (leftH1 d))
    (b' : Module.Basis (Fin r') ℂ (B d)) :
    contractionInFrames d a c b = contractionInFrames d a' c' b' := by
  have hp : p' = p := (basisLength_eq_finrank a').trans (basisLength_eq_finrank a).symm
  have hk : k' = k := (basisLength_eq_finrank c').trans (basisLength_eq_finrank c).symm
  have hr : r' = r := (basisLength_eq_finrank b').trans (basisLength_eq_finrank b).symm
  subst p' k' r'
  have hcore : contraction d a c b = contraction d a' c' b' :=
    cohomologyDeterminantEquiv_basis_independent d a a'
      (c.map (cokernelHarmonicEquiv d)) (c'.map (cokernelHarmonicEquiv d))
      (b.map (dA d).symm) (b'.map (dA d).symm) b b'
  exact congrArg
    (fun F : DetLine (p+r) (k+r) V W ≃ₗ[ℂ] DetLine p k (H0 d) (leftH1 d) =>
      (lineDegree (sourceBasis d a b (sourceRow d).chooseSection)
        (targetBasis d c b (targetRow d).chooseSection)).symm.trans
          (F.trans (lineDegree a c))) hcore

/-- The fixed actual H0/full-H1 determinant contraction, with no basis
choice left in its public signature. -/
def cohomologyContraction : CohomologyLine V W ≃ₗ[ℂ] CohomologyLine (H0 d) (leftH1 d) :=
  contractionInFrames d (Module.finBasis ℂ (H0 d))
    (Module.finBasis ℂ (leftH1 d)) (Module.finBasis ℂ (B d))

 theorem cohomologyContraction_sections
    (s : (sourceRow d).Section) (t : (targetRow d).Section) :
    cohomologyContraction d (topLineVector (sourceBasis d a b s) (targetBasis d c b t)) =
      topLineVector a c := by
  rw [cohomologyContraction, contractionInFrames_independent d _ _ _ a c b]
  have hdegree : lineDegree (sourceBasis d a b s) (targetBasis d c b t) =
      lineDegree (sourceBasis d a b (sourceRow d).chooseSection)
        (targetBasis d c b (targetRow d).chooseSection) := rfl
  simp only [contractionInFrames, topLineVector, LinearEquiv.trans_apply,
    hdegree, LinearEquiv.symm_apply_apply]
  exact congrArg (lineDegree a c) (contraction_sections d a c b s t)
end ActualContraction

section CochainInsertion
variable {V W Q : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]

def cochainRow : ExactRow ℂ V (V × Q) Q where
  i := LinearMap.inl ℂ V Q
  q := LinearMap.snd ℂ V Q
  injective := by intro x y h; exact congrArg Prod.fst h
  surjective := by intro z; exact ⟨(0,z),rfl⟩
  exact := by
    rintro ⟨x,z⟩
    constructor
    · intro hz; exact ⟨x, Prod.ext rfl hz.symm⟩
    · rintro ⟨y,hy⟩; exact (congrArg Prod.snd hy).symm

def cochainSection : (cochainRow (V := V) (Q := Q)).Section :=
  ⟨LinearMap.inr ℂ V Q, rfl⟩

def ordinaryCochainInsertion :
    (CohomologyLine V W ⊗[ℂ] TopExterior Q) ≃ₗ[ℂ] CohomologyLine (V × Q) W :=
  (TensorProduct.assoc ℂ (TopExterior V) (Module.Dual ℂ (TopExterior W)) (TopExterior Q)).trans
    ((TensorProduct.congr (LinearEquiv.refl ℂ (TopExterior V))
      (TensorProduct.comm ℂ (Module.Dual ℂ (TopExterior W)) (TopExterior Q))).trans
      ((TensorProduct.assoc ℂ (TopExterior V) (TopExterior Q)
        (Module.Dual ℂ (TopExterior W))).symm.trans
        (TensorProduct.congr (rowExterior (cochainRow (V := V) (Q := Q)))
          (LinearEquiv.refl ℂ (Module.Dual ℂ (TopExterior W))))))

/-- The actual crossing sign of the compatible integral insertion is
retained before taking any norm. Its two term rows are inl/snd and id/0. -/
def cochainInsertion :
    (CohomologyLine V W ⊗[ℂ] TopExterior Q) ≃ₗ[ℂ] CohomologyLine (V × Q) W :=
  ordinaryCochainInsertion.trans (LinearEquiv.smulOfNeZero ℂ (CohomologyLine (V × Q) W)
    ((-1 : ℂ)^(Module.finrank ℂ W * Module.finrank ℂ Q))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

 theorem cochainInsertion_generator {n m t : ℕ}
    (a : Module.Basis (Fin n) ℂ V) (b : Module.Basis (Fin m) ℂ W)
    (c : Module.Basis (Fin t) ℂ Q) :
    cochainInsertion (topLineVector a b ⊗ₜ[ℂ] topDetVector c) =
      (-1 : ℂ)^(m*t) • topLineVector (orderedSumBasis a c) b := by
  have hrW := basisLength_eq_finrank b
  have hrQ := basisLength_eq_finrank c
  simp only [cochainInsertion, ordinaryCochainInsertion, topLineVector_tmul,
    LinearEquiv.trans_apply, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
    TensorProduct.comm_tmul, LinearEquiv.refl_apply, TensorProduct.assoc_symm_tmul,
    ← hrW, ← hrQ]
  rw [rowExterior_topDetVector _ a c (cochainSection (V := V) (Q := Q))]
  have hb : (orderedSumBasis a c).map
      ((cochainRow (V := V) (Q := Q)).split cochainSection) = orderedSumBasis a c := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rw [Module.Basis.map_apply, ExactRow.split_apply]
    apply Prod.ext
    · change ((orderedSumBasis a c) i).1 + 0 = ((orderedSumBasis a c) i).1
      exact add_zero _
    · change 0 + ((orderedSumBasis a c) i).2 = ((orderedSumBasis a c) i).2
      exact zero_add _
  rw [hb]
  rfl
end CochainInsertion

section SixTermApplication
open scoped ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleProductL2
variable {V W Q : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [FiniteDimensional ℂ Q]
  (d : V →ₗ[ℂ] W) (e : Q →ₗ[ℂ] W)
  {p u v k r : ℕ}
  (a : Module.Basis (Fin p) ℂ (H0 d))
  (bu : Module.Basis (Fin u) ℂ (U d e))
  (bj : Module.Basis (Fin v) ℂ (J d e))
  (ck : Module.Basis (Fin k) ℂ (middleH1 d e))
  (b : Module.Basis (Fin r) ℂ (B d))

 theorem insertion_adapted_generator :
    insertion d e
      (topLineVector a (leftCokernelBasis d e bj ck) ⊗ₜ[ℂ]
        topDetVector (quotientBasis d e bu bj)) =
      topLineVector (middleKernelBasis d e a bu) ck := by
  have hdual :
      (topCoordinate (leftCokernelBasis d e bj ck)).toLinearMap.comp
        ((rowExterior (lastRow d e)).toLinearMap.comp
          (TensorProduct.mk ℂ (TopExterior (J d e)) (TopExterior (middleH1 d e))
            (topDetVector bj))) = (topCoordinate ck).toLinearMap := by
    apply topDetVector_linearMap_ext ck
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.mk_apply, rowExterior_topDetVector _ bj ck (lastRow d e).chooseSection,
      topCoordinate_topDetVector]
  have hh := fiveTermExteriorMap_tmul (rowExterior (firstRow d e))
    (rowExterior (middleRow d e)) (rowExterior (lastRow d e))
    (topDetVector a) (topCoordinate (leftCokernelBasis d e bj ck)).toLinearMap
    (topDetVector bu) (topDetVector bj)
  rw [rowExterior_topDetVector _ bu bj (middleRow d e).chooseSection,
    rowExterior_topDetVector _ a bu (firstRow d e).chooseSection, hdual] at hh
  exact hh

 theorem cohomologyContraction_product_generator :
    cohomologyContraction (middleDifferential d e)
      (topLineVector (productBasis0 d e a bu bj b) (leftBasis1 d e bj ck b)) =
      ((-1 : ℂ)^(r*u) * (-1 : ℂ)^(v*(k+r))) •
        topLineVector (middleKernelBasis d e a bu) ck := by
  rw [topLineVector_change
    (middleBasis0 d e a bu bj b) (middleBasis1 d e bj ck b)
    (productBasis0 d e a bu bj b) (leftBasis1 d e bj ck b)
    (by omega) (by omega)]
  rw [source_frame_scalar, target_frame_scalar, map_smul,
    cohomologyContraction_sections (middleDifferential d e)
      (middleKernelBasis d e a bu) ck (middleBoundaryBasis d e bj b)
      (middleBoundarySection d e) (middleCokernelSection d e)]

/-- Equality on every vector, for the SAME compatible extension block.
The RHS uses the actual imageFiveTermInsertion and both full H1 quotients.
The only surviving scalar is the explicitly calculated Koszul sign. -/
theorem originalCompatibleExtension_cohomology
    (x : CohomologyLine V W ⊗[ℂ] TopExterior Q) :
    cohomologyContraction (middleDifferential d e) (cochainInsertion x) =
      (-1 : ℂ)^(Module.finrank ℂ (U d e) * Module.finrank ℂ (leftH1 d) +
        Module.finrank ℂ (J d e)) •
      insertion d e ((TensorProduct.congr (cohomologyContraction d)
        (LinearEquiv.refl ℂ (TopExterior Q))) x) := by
  let a := Module.finBasis ℂ (H0 d)
  let bu := Module.finBasis ℂ (U d e)
  let bj := Module.finBasis ℂ (J d e)
  let ck := Module.finBasis ℂ (middleH1 d e)
  let b := Module.finBasis ℂ (B d)
  have hC := (basisLength_eq_finrank (leftCokernelBasis d e bj ck)).symm
  have hg :
      cohomologyContraction (middleDifferential d e)
        (cochainInsertion (topLineVector (leftBasis0 d a b) (leftBasis1 d e bj ck b) ⊗ₜ[ℂ]
          topDetVector (quotientBasis d e bu bj))) =
      (-1 : ℂ)^(Module.finrank ℂ (U d e) * Module.finrank ℂ (leftH1 d) +
        Module.finrank ℂ (J d e)) •
        insertion d e (TensorProduct.congr (cohomologyContraction d)
          (LinearEquiv.refl ℂ (TopExterior Q))
            (topLineVector (leftBasis0 d a b) (leftBasis1 d e bj ck b) ⊗ₜ[ℂ]
              topDetVector (quotientBasis d e bu bj))) := by
    rw [cochainInsertion_generator, map_smul,
      cohomologyContraction_product_generator d e a bu bj ck b,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply,
      cohomologyContraction_sections d a (leftCokernelBasis d e bj ck) b
        (sourceRow d).chooseSection (targetRow d).chooseSection,
      insertion_adapted_generator, smul_smul, compatible_sign, hC]
  have he :
      (cohomologyContraction (middleDifferential d e)).toLinearMap.comp
        (cochainInsertion (V := V) (W := W) (Q := Q)).toLinearMap =
      ((-1 : ℂ)^(Module.finrank ℂ (U d e) * Module.finrank ℂ (leftH1 d) +
        Module.finrank ℂ (J d e))) •
        ((insertion d e).toLinearMap.comp
          (TensorProduct.congr (cohomologyContraction d)
            (LinearEquiv.refl ℂ (TopExterior Q))).toLinearMap) := by
    apply TensorProduct.ext'
    intro z t
    obtain ⟨c, hc⟩ := topDetVector_spans (quotientBasis d e bu bj) t
    rw [← hc, ← topLineVector_spans (leftBasis0 d a b) (leftBasis1 d e bj ck b) z]
    simp only [TensorProduct.smul_tmul_smul, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, map_smul, LinearMap.smul_apply]
    rw [hg]
  exact LinearMap.congr_fun he x

end SixTermApplication
end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
