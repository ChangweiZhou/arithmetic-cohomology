import RequestProject.Deligne.IntegralExteriorDeterminant
import RequestProject.Deligne.DetExact
import RequestProject.SerreLambda.IntegralDeterminantComposition

/-! Deligne1.1 exact-sequence determinant map in SAME native integral
coordinates. The exterior exact map supplies the ordered convention and
section independence; existing native block-sign arithmetic is reused. -/
set_option autoImplicit false
noncomputable section
open TensorProduct exteriorPower
namespace ArithCoh.Deligne
open ArithCoh.DRR ArithCoh.SerreLambda
variable {R K A B C : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]
  [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
  [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.Projective R B]
  [AddCommGroup C] [Module R C] [Module.Finite R C] [Module.Projective R C]
  {a c : ℕ} {i : A →ₗ[R] B} {π : B →ₗ[R] C}

/-- The actual native integral exact-sequence determinant equivalence,
normalized by the existing ordered exterior map, not by a scalar choice. -/
def integralExteriorExactEquiv
    (bA : Module.Basis (Fin a) K (K ⊗[R] A))
    (bB : Module.Basis (Fin (a+c)) K (K ⊗[R] B))
    (bC : Module.Basis (Fin c) K (K ⊗[R] C))
    (h : ShortExact i π) (hA : HasRank (R := R) A a) (hC : HasRank (R := R) C c) :
    detIdeal bA (canLattice R K A) ⊗[R] detIdeal bC (canLattice R K C) ≃ₗ[R]
      detIdeal bB (canLattice R K B) :=
  (TensorProduct.congr (integralExteriorDeterminantEquiv bA).symm
    (integralExteriorDeterminantEquiv bC).symm).trans
    ((detMulEquiv h hA hC).trans (integralExteriorDeterminantEquiv bB))

/-- WHOLE exact-sequence comparison square on actual integral exterior
terms. Neither a splitting nor a compatibility diagram is supplied. -/
theorem integralExteriorExactEquiv_square
    (bA : Module.Basis (Fin a) K (K ⊗[R] A))
    (bB : Module.Basis (Fin (a+c)) K (K ⊗[R] B))
    (bC : Module.Basis (Fin c) K (K ⊗[R] C))
    (h : ShortExact i π) (hA : HasRank (R := R) A a) (hC : HasRank (R := R) C c)
    (z : (⋀[R]^a A) ⊗[R] (⋀[R]^c C)) :
    integralExteriorExactEquiv bA bB bC h hA hC
      (TensorProduct.congr (integralExteriorDeterminantEquiv bA)
        (integralExteriorDeterminantEquiv bC) z) =
    integralExteriorDeterminantEquiv bB (detMulEquiv h hA hC z) := by
  change integralExteriorDeterminantEquiv bB (detMulEquiv h hA hC
    ((TensorProduct.congr (integralExteriorDeterminantEquiv bA)
      (integralExteriorDeterminantEquiv bC)).symm
      (TensorProduct.congr (integralExteriorDeterminantEquiv bA)
        (integralExteriorDeterminantEquiv bC) z))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Exact ordered coordinate formula, computed with ANY section of the
original quotient map. Independence is inherited from the SAME detMulEquiv. -/
theorem integralExteriorExactEquiv_wedge
    (bA : Module.Basis (Fin a) K (K ⊗[R] A))
    (bB : Module.Basis (Fin (a+c)) K (K ⊗[R] B))
    (bC : Module.Basis (Fin c) K (K ⊗[R] C))
    (h : ShortExact i π) (hA : HasRank (R := R) A a) (hC : HasRank (R := R) C c)
    (σ : C →ₗ[R] B) (hσ : π ∘ₗ σ = LinearMap.id) (u : Fin a → A) (v : Fin c → C) :
    (integralExteriorExactEquiv bA bB bC h hA hC
      (integralExteriorDeterminantEquiv bA (ιMulti R a u) ⊗ₜ[R]
       integralExteriorDeterminantEquiv bC (ιMulti R c v)) : K) =
      bB.det (fun k => (1 : K) ⊗ₜ[R] Fin.append (i ∘ u) (σ ∘ v) k) := by
  have hs := integralExteriorExactEquiv_square bA bB bC h hA hC
    (ιMulti R a u ⊗ₜ[R] ιMulti R c v)
  rw [TensorProduct.congr_tmul] at hs
  rw [hs, detMulEquiv_apply_eq h hA hC σ hσ, detMul_tmul,
    exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, wedge_ιMulti,
    integralExteriorDeterminantEquiv_wedge]

/-- Ordered native determinant coordinates have the actual permutation
sign, including dependent tuples; no sign is chosen by a caller. -/
theorem integralExteriorCoordinate_permutation {n : ℕ}
    (b : Module.Basis (Fin n) K (K ⊗[R] B)) (v : Fin n → B) (σ : Equiv.Perm (Fin n)) :
    integralExteriorCoordinate b (ιMulti R n (v ∘ σ)) =
      Equiv.Perm.sign σ • integralExteriorCoordinate b (ιMulti R n v) := by
  rw [integralExteriorCoordinate_wedge, integralExteriorCoordinate_wedge]
  exact b.det.map_perm (fun k => (1 : K) ⊗ₜ[R] v k) σ

/-- The SAME native integral wedge comparison has exactly the already
checked Koszul block-exchange sign, with the required Fin cast retained. -/
theorem integralExteriorDeterminantEquiv_blockSwap
    (b : Module.Basis (Fin (a+c)) K (K ⊗[R] B)) (v : Fin (a+c) → B) :
    (integralExteriorDeterminantEquiv b
      (ιMulti R (a+c) (v ∘ ((finAddFlip : Fin (a+c) ≃ Fin (c+a)).trans
        (finCongr (Nat.add_comm c a))))) : K) =
      (-1 : K) ^ (a*c) * (integralExteriorDeterminantEquiv b (ιMulti R (a+c) v) : K) := by
  rw [integralExteriorDeterminantEquiv_coe, integralExteriorDeterminantEquiv_coe,
    integralExteriorCoordinate_permutation, sign_finAddFlip_cast]
  simp [Units.smul_def, zsmul_eq_mul]

end ArithCoh.Deligne
