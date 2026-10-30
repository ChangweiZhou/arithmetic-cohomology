import FaltingsChiInsertion.FaltingsRRActualCompatibleExtensionOrders

/-! CHECKED COMPONENT SOURCE. Actual section-adapted cochain determinants.
The two signs are computed from the literal block orders; both nonzero
extension corrections have determinant one. -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open ArithCoh ArithCoh.SerreLambda ArithCoh.FiniteHermitian
open ArithCoh.DRR.InsertionMaps ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension

private theorem orderedBasis_map
    {X Y X' Y' : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X'] [Module ℂ X']
    [AddCommGroup Y'] [Module ℂ Y'] {m n : ℕ}
    (a : Module.Basis (Fin m) ℂ X) (b : Module.Basis (Fin n) ℂ Y)
    (F : X ≃ₗ[ℂ] X') (G : Y ≃ₗ[ℂ] Y') :
    orderedSumBasis (a.map F) (b.map G) = (orderedSumBasis a b).map (F.prodCongr G) := by
  apply Module.Basis.eq_of_apply_eq
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [orderedSumBasis_castAdd, orderedSumBasis_natAdd, Module.Basis.map_apply,
      LinearEquiv.prodCongr_apply, map_zero]

private theorem determinantScalar_mapped
    {X Y X' Y' : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup X'] [Module ℂ X']
    [AddCommGroup Y'] [Module ℂ Y'] {m n : ℕ}
    (a : Module.Basis (Fin m) ℂ X) (b : Module.Basis (Fin n) ℂ Y)
    (hmn : m=n) (F : X ≃ₗ[ℂ] X') (G : Y ≃ₗ[ℂ] Y') (H : X' ≃ₗ[ℂ] Y') :
    determinantScalar ((a.map F).reindex (finCongr hmn)) (b.map G) H =
      determinantScalar (a.reindex (finCongr hmn)) b ((F.trans H).trans G.symm) := by
  unfold determinantScalar
  rw [Module.Basis.det_map]
  congr 1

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

omit [FiniteDimensional ℂ W] in
 theorem productBasis0_coordinates :
    productBasis0 d e a bu bj b =
      (orderedSumBasis (orderedSumBasis a b) (orderedSumBasis bu bj)).map
        (oldSourceCoordinates d e) := by
  unfold productBasis0 leftBasis0 sourceBasis quotientBasis oldSourceCoordinates
  exact orderedBasis_map _ _ _ _

omit [FiniteDimensional ℂ W] in
 theorem middleBasis0_coordinates :
    middleBasis0 d e a bu bj b =
      (orderedSumBasis (orderedSumBasis a bu) (orderedSumBasis b bj)).map
        (newSourceCoordinates d e) := by
  unfold middleBasis0 sourceBasis middleKernelBasis middleBoundaryBasis newSourceCoordinates
  rw [orderedBasis_map]
  apply Module.Basis.eq_of_apply_eq
  intro i
  rfl

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ Q] in
 theorem leftBasis1_coordinates :
    leftBasis1 d e bj ck b =
      (orderedSumBasis (orderedSumBasis bj ck) b).map (oldTargetCoordinates d e) := by
  unfold leftBasis1 targetBasis leftCokernelBasis oldTargetCoordinates
  have hb : b.map (LinearEquiv.refl ℂ (B d)) = b := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rfl
  rw [← hb, orderedBasis_map]
  apply Module.Basis.eq_of_apply_eq
  intro i
  rfl

 theorem middleBasis1_coordinates :
    middleBasis1 d e bj ck b =
      (orderedSumBasis ck (orderedSumBasis b bj)).map (newTargetCoordinates d e) := by
  unfold middleBasis1 targetBasis middleBoundaryBasis newTargetCoordinates
  have hc : ck.map (LinearEquiv.refl ℂ (middleH1 d e)) = ck := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rfl
  rw [← hc, orderedBasis_map]
  apply Module.Basis.eq_of_apply_eq
  intro i
  rfl

/- Moving the old boundary lifts past the quotient-kernel lifts is the
actual degree-zero determinant (-1)^(r*u). -/
omit [FiniteDimensional ℂ W] in
theorem source_frame_scalar :
    (middleBasis0 d e a bu bj b).det
      ((productBasis0 d e a bu bj b).reindex
        (finCongr (show (p+r)+(u+v)=(p+u)+(r+v) by omega))) = (-1 : ℂ)^(r*u) := by
  let P := (productBasis0 d e a bu bj b).reindex
    (finCongr (show (p+r)+(u+v)=(p+u)+(r+v) by omega))
  let B := middleBasis0 d e a bu bj b
  let S := upperShear (sourceLiftCorrection d e)
  have hS : determinantScalar P P S = 1 := by
    rw [determinantScalar_reindex]
    change determinantScalar (finProdBasis (leftBasis0 d a b) (quotientBasis d e bu bj))
      (finProdBasis (leftBasis0 d a b) (quotientBasis d e bu bj)) S = 1
    simp only [finProdBasis, determinantScalar_reindex]
    exact determinantScalar_upperShear (leftBasis0 d a b) (quotientBasis d e bu bj)
      (sourceLiftCorrection d e)
  have hBS : determinantScalar P B S = (-1 : ℂ)^(r*u) := by
    dsimp only [P, B, S]
    rw [productBasis0_coordinates, middleBasis0_coordinates, determinantScalar_mapped]
    have hc : ((oldSourceCoordinates d e).trans (upperShear (sourceLiftCorrection d e))).trans
        (newSourceCoordinates d e).symm = exchangeMiddle := by
      apply LinearEquiv.ext
      intro x
      have h := LinearEquiv.congr_fun (sourceCoordinates_correction d e) x
      exact (congrArg (newSourceCoordinates d e).symm h.symm).trans
        ((newSourceCoordinates d e).symm_apply_apply _)
    rw [hc]
    exact exchangeMiddle_determinant a b bu bj
  have ht := determinantScalar_trans P P B S (LinearEquiv.refl ℂ (V × Q))
  rw [LinearEquiv.trans_refl, hS, mul_one] at ht
  exact ht.symm.trans hBS

/- Moving the original connecting image past the full middle H1 and old
boundaries is the actual degree-one determinant (-1)^(v*(k+r)). -/
theorem target_frame_scalar :
    ((leftBasis1 d e bj ck b).reindex
      (finCongr (show (v+k)+r=k+(r+v) by omega))).det
        (middleBasis1 d e bj ck b) = (-1 : ℂ)^(v*(k+r)) := by
  let X := (orderedSumBasis (orderedSumBasis bj ck) b).reindex
    (finCongr (show (v+k)+r=k+(r+v) by omega))
  let Y := orderedSumBasis ck (orderedSumBasis b bj)
  let L := lowerShear ((targetLiftCorrection d e).comp
    (LinearMap.fst ℂ (J d e) (middleH1 d e)))
  have hL : determinantScalar X X L = 1 := by
    rw [determinantScalar_reindex]
    change determinantScalar (finProdBasis (finProdBasis bj ck) b)
      (finProdBasis (finProdBasis bj ck) b) L = 1
    simp only [finProdBasis, determinantScalar_reindex]
    exact determinantScalar_lowerShear (finProdBasis bj ck) b
      ((targetLiftCorrection d e).comp (LinearMap.fst ℂ (J d e) (middleH1 d e)))
  have hT : determinantScalar X Y
      ((oldTargetCoordinates d e).trans (newTargetCoordinates d e).symm) =
      (-1 : ℂ)^(v*(k+r)) := by
    have hc : (L.trans (oldTargetCoordinates d e)).trans
        (newTargetCoordinates d e).symm = rotateFirst := by
      apply LinearEquiv.ext
      intro x
      have h := LinearEquiv.congr_fun (targetCoordinates_correction d e) x
      exact (congrArg (newTargetCoordinates d e).symm h.symm).trans
        ((newTargetCoordinates d e).symm_apply_apply _)
    have ht := determinantScalar_trans X X Y L
      ((oldTargetCoordinates d e).trans (newTargetCoordinates d e).symm)
    rw [← LinearEquiv.trans_assoc, hc, hL, mul_one] at ht
    exact ht.symm.trans (rotateFirst_determinant bj ck b)
  let A := (leftBasis1 d e bj ck b).reindex
    (finCongr (show (v+k)+r=k+(r+v) by omega))
  let B := middleBasis1 d e bj ck b
  have hBA : B.det A = (-1 : ℂ)^(v*(k+r)) := by
    change determinantScalar A B (LinearEquiv.refl ℂ W) = _
    dsimp only [A, B]
    rw [leftBasis1_coordinates, middleBasis1_coordinates, determinantScalar_mapped]
    simpa only [LinearEquiv.trans_refl] using hT
  have hm := Module.Basis.det_mul_det A B A
  rw [hBA, Module.Basis.det_self] at hm
  have hs : (-1 : ℂ)^(v*(k+r)) * (-1 : ℂ)^(v*(k+r)) = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul _).neg_one_pow
  apply mul_right_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact hm.trans hs.symm

/- All three original crossing/reordering signs reduce to the explicit
cohomology sign, not an unspecified unit or determinant ratio. -/
theorem compatible_sign (u v k r : ℕ) :
    (-1 : ℂ)^((v+k+r)*(u+v)) *
      ((-1 : ℂ)^(r*u) * (-1 : ℂ)^(v*(k+r))) =
      (-1 : ℂ)^(u*(v+k)+v) := by
  have he : Even (((v+k+r)*(u+v)+(r*u+v*(k+r)))+(u*(v+k)+v)) := by
    convert (Nat.even_mul_succ_self v).add (even_two_mul (u*(v+k)+r*u+k*v+r*v)) using 1; ring
  have hh : (-1 : ℂ)^(((v+k+r)*(u+v)+(r*u+v*(k+r)))+(u*(v+k)+v)) = 1 :=
    he.neg_one_pow
  have hs : (-1 : ℂ)^(u*(v+k)+v) * (-1 : ℂ)^(u*(v+k)+v) = 1 := by
    rw [← pow_add, ← two_mul]
    exact (even_two_mul _).neg_one_pow
  apply mul_right_cancel₀ (pow_ne_zero (u*(v+k)+v) (neg_ne_zero.mpr one_ne_zero))
  simpa only [pow_add, mul_assoc] using hh.trans hs.symm

end ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
