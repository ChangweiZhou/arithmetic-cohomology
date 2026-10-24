import FaltingsRRActualCompatibleProductL2
import FaltingsRRActualCompatibleExtensionContraction
import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiltration
import RequestProject.SerreLambda.IntegralDeterminantCoordinatesCore

/-! CHECKED COMPONENT SOURCE. The two permutations of the SAME original
compatible extension frames. The determinant-one corrections keep the
original quotient lifts and the full connecting block. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.InsertionMaps ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension

section Orders
variable {X Y Z T : Type*}
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] [AddCommGroup T] [Module ℂ T]

def exchangeMiddle : ((X × Y) × (Z × T)) ≃ₗ[ℂ] ((X × Z) × (Y × T)) :=
  (LinearEquiv.prodAssoc ℂ (X × Y) Z T).symm.trans
    (((lastTwoSwap (R := ℂ) (A := X) (B := Y) (C := Z)).prodCongr
      (LinearEquiv.refl ℂ T)).trans (LinearEquiv.prodAssoc ℂ (X × Z) Y T))

@[simp] theorem exchangeMiddle_apply (x : X) (y : Y) (z : Z) (t : T) :
    exchangeMiddle ((x,y),(z,t)) = ((x,z),(y,t)) := rfl

 theorem exchangeMiddle_determinant {a b c d : ℕ}
    (x : Module.Basis (Fin a) ℂ X) (y : Module.Basis (Fin b) ℂ Y)
    (z : Module.Basis (Fin c) ℂ Z) (t : Module.Basis (Fin d) ℂ T) :
    determinantScalar ((finProdBasis (finProdBasis x y) (finProdBasis z t)).reindex
      (finCongr (show (a+b)+(c+d)=(a+c)+(b+d) by omega)))
      (finProdBasis (finProdBasis x z) (finProdBasis y t)) exchangeMiddle =
      (-1 : ℂ)^(b*c) := by
  unfold exchangeMiddle
  rw [determinantScalar_fin_trans
      (finProdBasis (finProdBasis x y) (finProdBasis z t))
      (finProdBasis (finProdBasis (finProdBasis x y) z) t)
      (finProdBasis (finProdBasis x z) (finProdBasis y t))
      (Nat.add_assoc (a+b) c d).symm (by omega),
    determinantScalar_fin_trans
      (finProdBasis (finProdBasis (finProdBasis x y) z) t)
      (finProdBasis (finProdBasis (finProdBasis x z) y) t)
      (finProdBasis (finProdBasis x z) (finProdBasis y t))
      (congrArg (· + d) (Nat.add_right_comm a b c)) (Nat.add_assoc (a+c) b d),
    determinantScalar_fin_assoc_symm, determinantScalar_fin_assoc,
    determinantScalar_fin_prod _ t _ t (Nat.add_right_comm a b c) rfl,
    determinantScalar_fin_lastTwoSwap]
  simp only [determinantScalar_refl_basis, finCongr_refl,
    Module.Basis.reindex_refl, Module.Basis.det_self, mul_one, one_mul]

def rotateFirst : ((X × Y) × Z) ≃ₗ[ℂ] (Y × (Z × X)) :=
  (LinearEquiv.prodAssoc ℂ X Y Z).trans
    ((LinearEquiv.prodComm ℂ X (Y × Z)).trans (LinearEquiv.prodAssoc ℂ Y Z X))

@[simp] theorem rotateFirst_apply (x : X) (y : Y) (z : Z) :
    rotateFirst ((x,y),z) = (y,(z,x)) := rfl

 theorem rotateFirst_determinant {a b c : ℕ}
    (x : Module.Basis (Fin a) ℂ X) (y : Module.Basis (Fin b) ℂ Y)
    (z : Module.Basis (Fin c) ℂ Z) :
    determinantScalar ((finProdBasis (finProdBasis x y) z).reindex
      (finCongr (show (a+b)+c=b+(c+a) by omega)))
      (finProdBasis y (finProdBasis z x)) rotateFirst = (-1 : ℂ)^(a*(b+c)) := by
  unfold rotateFirst
  rw [determinantScalar_fin_trans
      (finProdBasis (finProdBasis x y) z) (finProdBasis x (finProdBasis y z))
      (finProdBasis y (finProdBasis z x)) (Nat.add_assoc a b c) (by omega),
    determinantScalar_fin_trans
      (finProdBasis x (finProdBasis y z)) (finProdBasis (finProdBasis y z) x)
      (finProdBasis y (finProdBasis z x)) (Nat.add_comm a (b+c))
      (Nat.add_assoc b c a),
    determinantScalar_fin_assoc, determinantScalar_fin_assoc,
    determinantScalar_finProdBasis_prodComm]
  simp only [one_mul, mul_one]
end Orders

section ActualFrames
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

abbrev quotientBasis := (orderedSumBasis bu bj).map ((middleRow d e).split (middleRow d e).chooseSection)
abbrev leftCokernelBasis := (orderedSumBasis bj ck).map ((lastRow d e).split (lastRow d e).chooseSection)
abbrev middleKernelBasis := (orderedSumBasis a bu).map ((firstRow d e).split (firstRow d e).chooseSection)
abbrev middleBoundaryBasis := (orderedSumBasis b bj).map (boundaryEquiv d e)
abbrev leftBasis0 := sourceBasis d a b (sourceRow d).chooseSection
abbrev leftBasis1 := targetBasis d (leftCokernelBasis d e bj ck) b (targetRow d).chooseSection
abbrev productBasis0 := orderedSumBasis (leftBasis0 d a b) (quotientBasis d e bu bj)
abbrev middleBasis0 := sourceBasis (middleDifferential d e)
  (middleKernelBasis d e a bu) (middleBoundaryBasis d e bj b) (middleBoundarySection d e)
abbrev middleBasis1 := targetBasis (middleDifferential d e) ck
  (middleBoundaryBasis d e bj b) (middleCokernelSection d e)

def sourceLiftCorrection : Q →ₗ[ℂ] V :=
  (LinearMap.fst ℂ V Q).comp ((H0 (middleDifferential d e)).subtype.comp
    ((firstRow d e).chooseSection.val.comp
      ((LinearMap.fst ℂ (U d e) (J d e)).comp
        ((middleRow d e).split (middleRow d e).chooseSection).symm.toLinearMap)))

def oldSourceCoordinates : ((H0 d × B d) × (U d e × J d e)) ≃ₗ[ℂ] (V × Q) :=
  ((sourceRow d).split (sourceRow d).chooseSection).prodCongr
    ((middleRow d e).split (middleRow d e).chooseSection)
def newSourceCoordinates : ((H0 d × U d e) × (B d × J d e)) ≃ₗ[ℂ] (V × Q) :=
  (((firstRow d e).split (firstRow d e).chooseSection).prodCongr (boundaryEquiv d e)).trans
    ((sourceRow (middleDifferential d e)).split (middleBoundarySection d e))

 theorem sourceCoordinates_correction :
    exchangeMiddle.trans (newSourceCoordinates d e) =
      (oldSourceCoordinates d e).trans (upperShear (sourceLiftCorrection d e)) := by
  apply LinearEquiv.ext
  rintro ⟨⟨x,t⟩,⟨z,j⟩⟩
  have hz : ((firstRow d e).chooseSection.val z).val.2 = z.val :=
    congrArg Subtype.val
      (LinearMap.congr_fun (firstRow d e).chooseSection.property z)
  simp only [exchangeMiddle_apply, newSourceCoordinates, oldSourceCoordinates,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, ExactRow.split_apply,
    middleBoundarySection, LinearMap.comp_apply, LinearMap.prodMap_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    upperShear_apply, sourceLiftCorrection]
  have hmid := ((middleRow d e).split (middleRow d e).chooseSection).symm_apply_apply (z,j)
  simp only [ExactRow.split_apply] at hmid
  simp only [LinearEquiv.coe_coe, hmid, LinearMap.fst_apply]
  apply Prod.ext
  · change (x.val + ((firstRow d e).chooseSection.val z).val.1) +
      (sourceRow d).chooseSection.val t =
      (x.val + (sourceRow d).chooseSection.val t) +
        ((firstRow d e).chooseSection.val z).val.1
    abel
  · change (0 + ((firstRow d e).chooseSection.val z).val.2) +
      (middleRow d e).chooseSection.val j =
      z.val + (middleRow d e).chooseSection.val j
    rw [zero_add, hz]

/-- The original extension lift differs from the original full-H1 lift by
an actual old boundary. The correction is not set to zero. -/
def targetLiftCorrection : J d e →ₗ[ℂ] B d :=
  (e.comp (middleRow d e).chooseSection.val -
    (targetRow d).chooseSection.val.comp (J d e).subtype).codRestrict _ (by
      intro j
      apply (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).mp
      change (LinearMap.range d).mkQ
        (e ((middleRow d e).chooseSection.val j) -
          (targetRow d).chooseSection.val j.val) = 0
      rw [map_sub, sub_eq_zero]
      exact (congrArg Subtype.val
        (LinearMap.congr_fun (middleRow d e).chooseSection.property j)).trans
          (LinearMap.congr_fun (targetRow d).chooseSection.property j.val).symm)

def oldTargetCoordinates : ((J d e × middleH1 d e) × B d) ≃ₗ[ℂ] W :=
  (((lastRow d e).split (lastRow d e).chooseSection).prodCongr
    (LinearEquiv.refl ℂ (B d))).trans
      ((LinearEquiv.prodComm ℂ (leftH1 d) (B d)).trans
        ((targetRow d).split (targetRow d).chooseSection))
def newTargetCoordinates : (middleH1 d e × (B d × J d e)) ≃ₗ[ℂ] W :=
  ((LinearEquiv.refl ℂ (middleH1 d e)).prodCongr (boundaryEquiv d e)).trans
    ((LinearEquiv.prodComm ℂ (middleH1 d e) (B (middleDifferential d e))).trans
      ((targetRow (middleDifferential d e)).split (middleCokernelSection d e)))

 theorem targetCoordinates_correction :
    rotateFirst.trans (newTargetCoordinates d e) =
      (lowerShear ((targetLiftCorrection d e).comp
        (LinearMap.fst ℂ (J d e) (middleH1 d e)))).trans (oldTargetCoordinates d e) := by
  apply LinearEquiv.ext
  rintro ⟨⟨j,z⟩,b⟩
  simp only [rotateFirst_apply, newTargetCoordinates, oldTargetCoordinates,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply,
    LinearEquiv.prodComm_apply, Prod.swap_prod_mk, ExactRow.split_apply, lowerShear_apply,
    middleCokernelSection, boundaryEquiv, boundaryMap,
    LinearEquiv.ofBijective_apply, LinearMap.codRestrict_apply,
    LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.fst_apply,
    targetLiftCorrection, LinearMap.sub_apply, map_add, Submodule.coe_add]
  change b.val + e ((middleRow d e).chooseSection.val j) +
      (targetRow d).chooseSection.val ((lastRow d e).chooseSection.val z) =
    (b.val + (e ((middleRow d e).chooseSection.val j) -
      (targetRow d).chooseSection.val j.val)) +
      ((targetRow d).chooseSection.val j.val +
        (targetRow d).chooseSection.val ((lastRow d e).chooseSection.val z))
  abel

end ActualFrames
end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
