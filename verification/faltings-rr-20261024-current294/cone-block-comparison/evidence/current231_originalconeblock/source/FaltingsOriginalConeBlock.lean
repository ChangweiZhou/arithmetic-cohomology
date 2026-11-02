import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiltration

/-! The concrete four-block matrix of the original normalized cone split.
The actual off-diagonal blocks are kept and removed only by a proved shear.
This is not yet an identification with the scalar extension of the geometric map. -/
noncomputable section
set_option autoImplicit false
open ArithCoh.SerreLambda ArithCoh.Archimedean.ComplexPointInsertion
namespace ArithCoh.Faltings.RiemannRochConstruction

section ConeBlocks
variable {H A J B : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup J] [Module ℂ J] [AddCommGroup B] [Module ℂ B]

/-- The literal permutation [H,A,J,B] → [H,B,J,A]. -/
def originalConeBlockReverse : ((H × A) × (J × B)) ≃ₗ[ℂ] ((H × B) × (J × A)) :=
  (LinearEquiv.prodProdProdComm ℂ H A J B).trans
    (((LinearEquiv.refl ℂ (H × J)).prodCongr (LinearEquiv.prodComm ℂ A B)).trans
      (LinearEquiv.prodProdProdComm ℂ H J B A))

@[simp] theorem originalConeBlockReverse_apply (h : H) (a : A) (j : J) (b : B) :
    originalConeBlockReverse ((h,a),(j,b)) = ((h,b),(j,a)) := rfl

/-- Exact determinant of the three block exchanges, reusing the accepted signs. -/
theorem originalConeBlockReverse_determinant {h r k s : ℕ}
    (bH : Module.Basis (Fin h) ℂ H) (bA : Module.Basis (Fin r) ℂ A)
    (bJ : Module.Basis (Fin k) ℂ J) (bB : Module.Basis (Fin s) ℂ B) :
    determinantScalar
      ((finProdBasis (finProdBasis bH bA) (finProdBasis bJ bB)).reindex
        (finCongr (show (h+r)+(k+s) = (h+s)+(k+r) by omega)))
      (finProdBasis (finProdBasis bH bB) (finProdBasis bJ bA))
      originalConeBlockReverse = (-1 : ℂ) ^ (r*k+r*s+k*s) := by
  rw [originalConeBlockReverse,
    determinantScalar_fin_trans
      (finProdBasis (finProdBasis bH bA) (finProdBasis bJ bB))
      (finProdBasis (finProdBasis bH bJ) (finProdBasis bA bB))
      (finProdBasis (finProdBasis bH bB) (finProdBasis bJ bA))
      (middleFourDimension h r k s)
      ((congrArg ((h+k)+·) (Nat.add_comm r s)).trans
        (middleFourDimension h k s r)),
    determinantScalar_fin_trans
      (finProdBasis (finProdBasis bH bJ) (finProdBasis bA bB))
      (finProdBasis (finProdBasis bH bJ) (finProdBasis bB bA))
      (finProdBasis (finProdBasis bH bB) (finProdBasis bJ bA))
      (congrArg ((h+k)+·) (Nat.add_comm r s))
      (middleFourDimension h k s r),
    determinantScalar_fin_middleFourSwap,
    determinantScalar_fin_middleFourSwap,
    determinantScalar_fin_prod (finProdBasis bH bJ) (finProdBasis bA bB)
      (finProdBasis bH bJ) (finProdBasis bB bA) rfl (Nat.add_comm r s),
    determinantScalar_finProdBasis_prodComm]
  simp only [finCongr_refl, Module.Basis.reindex_refl, determinantScalar_refl, one_mul,
    pow_add]
  ring
end ConeBlocks

section ActualOffDiagonal
variable {H A J B H' A' J' B' : Type*}
  [AddCommGroup H] [Module ℂ H] [AddCommGroup A] [Module ℂ A]
  [AddCommGroup J] [Module ℂ J] [AddCommGroup B] [Module ℂ B]
  [AddCommGroup H'] [Module ℂ H'] [AddCommGroup A'] [Module ℂ A']
  [AddCommGroup J'] [Module ℂ J'] [AddCommGroup B'] [Module ℂ B']
  (F0 : H ≃ₗ[ℂ] H') (F1 : J ≃ₗ[ℂ] J')
  (DP : A ≃ₗ[ℂ] B) (DQ : A' ≃ₗ[ℂ] B')
  (L : A →ₗ[ℂ] H') (X : A →ₗ[ℂ] A') (M : J →ₗ[ℂ] B')

/-- The actual three off-diagonal blocks, now written as one determinant-one shear. -/
def originalConeOffDiagonal : (J × B) →ₗ[ℂ] (H' × A') :=
  ((-L.comp DP.symm.toLinearMap).comp (LinearMap.snd ℂ J B)).prod
    ((-X.comp DP.symm.toLinearMap).comp (LinearMap.snd ℂ J B) -
      (DQ.symm.toLinearMap.comp M).comp (LinearMap.fst ℂ J B))

/-- The original ordered cone matrix in harmonic coordinates, including L,X,M. -/
def originalConeBlockEquiv : ((H × A) × (J' × B')) ≃ₗ[ℂ] ((H' × A') × (J × B)) :=
  originalConeBlockReverse.trans
    (((F0.prodCongr DQ.symm).prodCongr
      (F1.symm.prodCongr (DP.trans (LinearEquiv.neg ℂ)))).trans
        (upperShear (originalConeOffDiagonal DP DQ L X M)))

/-- This is the actual triangular cone splitting, not its diagonal replacement. -/
theorem originalConeBlockEquiv_apply (h : H) (a : A) (j : J') (b : B') :
    originalConeBlockEquiv F0 F1 DP DQ L X M ((h,a),(j,b)) =
      ((F0 h + L a, X a + DQ.symm (b - M (F1.symm j))),
        (F1.symm j, -DP a)) := by
  change
    ((F0 h + -(L (DP.symm (-(DP a)))),
      DQ.symm b + (-(X (DP.symm (-(DP a)))) - DQ.symm (M (F1.symm j)))),
      (F1.symm j, -(DP a))) = _
  simp only [map_neg, LinearEquiv.symm_apply_apply, neg_neg, map_sub]
  congr 2 <;> abel

/-- Exact diagonal product of the actual cone splitting, after its three exchanges. -/
theorem originalConeBlockEquiv_determinant {h k r s : ℕ}
    (bH : Module.Basis (Fin h) ℂ H) (bH' : Module.Basis (Fin h) ℂ H')
    (bJ : Module.Basis (Fin k) ℂ J) (bJ' : Module.Basis (Fin k) ℂ J')
    (bA : Module.Basis (Fin r) ℂ A) (bB : Module.Basis (Fin r) ℂ B)
    (bA' : Module.Basis (Fin s) ℂ A') (bB' : Module.Basis (Fin s) ℂ B') :
    determinantScalar
      ((finProdBasis (finProdBasis bH bA) (finProdBasis bJ' bB')).reindex
        (finCongr (show (h+r)+(k+s) = (h+s)+(k+r) by omega)))
      (finProdBasis (finProdBasis bH' bA') (finProdBasis bJ bB))
      (originalConeBlockEquiv F0 F1 DP DQ L X M) =
      ((determinantScalar bH bH' F0 * determinantScalar bB' bA' DQ.symm) *
        (determinantScalar bJ' bJ F1.symm *
          ((-1 : ℂ)^r * determinantScalar bA bB DP))) *
        (-1 : ℂ)^(r*k+r*s+k*s) := by
  rw [originalConeBlockEquiv,
    determinantScalar_fin_trans
      (finProdBasis (finProdBasis bH bA) (finProdBasis bJ' bB'))
      (finProdBasis (finProdBasis bH bB') (finProdBasis bJ' bA))
      (finProdBasis (finProdBasis bH' bA') (finProdBasis bJ bB))
      (show (h+r)+(k+s) = (h+s)+(k+r) by omega) rfl,
    originalConeBlockReverse_determinant]
  simp only [finCongr_refl, Module.Basis.reindex_refl]
  rw [determinantScalar_trans _
    (finProdBasis (finProdBasis bH' bA') (finProdBasis bJ bB))]
  rw [finProdBasis, determinantScalar_reindex, determinantScalar_upperShear, one_mul]
  simp only [finProdBasis, determinantScalar_reindex, determinantScalar_prod]
  rw [determinantScalar_trans bA bB bB, determinantScalar_neg]

/-- The accepted normalized cone exponent cancels exactly, before taking norms. -/
theorem originalCone_normalization_sign (k r s : ℕ) :
    (-1 : ℂ)^((k+r)*(k+s+1)) *
      ((-1 : ℂ)^r * (-1 : ℂ)^(r*k+r*s+k*s)) = 1 := by
  rw [← pow_add, ← pow_add]
  have he : Even ((k+r)*(k+s+1)+(r+(r*k+r*s+k*s))) := by
    have hn : (k+r)*(k+s+1)+(r+(r*k+r*s+k*s)) =
        k*(k+1) + 2*(k*r+k*s+r*s+r) := by ring
    rw [hn]
    exact (Nat.even_mul_succ_self k).add (even_two.mul_right _)
  exact he.neg_one_pow
end ActualOffDiagonal
end ArithCoh.Faltings.RiemannRochConstruction
