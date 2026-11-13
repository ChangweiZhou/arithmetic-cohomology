import FaltingsChiInsertion.FaltingsRRActualCompatibleProductL2
import FaltingsChiInsertion.FaltingsRRActualCompatibleExtensionFrameScalars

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

/- Only exterior-degree equalities surround the existing contraction. -/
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

/- The fixed actual H0/full-H1 determinant contraction, with no basis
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

/- The actual crossing sign of the compatible integral insertion is
retained before taking any norm. Its two term rows are inl/snd and id/0. -/
def cochainInsertion :
    (CohomologyLine V W ⊗[ℂ] TopExterior Q) ≃ₗ[ℂ] CohomologyLine (V × Q) W :=
  ordinaryCochainInsertion.trans (LinearEquiv.smulOfNeZero ℂ (CohomologyLine (V × Q) W)
    ((-1 : ℂ)^(Module.finrank ℂ W * Module.finrank ℂ Q))
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

omit [FiniteDimensional ℂ W] in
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


end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
