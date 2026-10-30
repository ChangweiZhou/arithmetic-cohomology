module

public import RequestProject.DRR.InsertionMaps.ExtensionKernelCone

/-!
# Arbitrary integral frames in the finite-kernel comparison

The mixed cone factorization is related to the original supplied determinant
frames using the actual short exact row splittings. No special product frame
or free integral generator is imposed on either finite middle model.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v
namespace ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison
open SerreLambda AcyclicModel

section Rows
variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  {A0 A1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dC : C0 →ₗ[R] C1}
  (M : FiniteProjectiveModel R dA)

/-- The product-row section is an actual integral map. -/
def productSection : (finiteRow0 (dC := dC) M).Section :=
  ⟨LinearMap.inr R M.P0 (TwoTermH0 dC), by ext q; rfl⟩

theorem productSplit :
    (finiteRow0 (dC := dC) M).split (productSection M) =
      LinearEquiv.refl R (M.P0 × TwoTermH0 dC) := by
  apply LinearEquiv.ext
  rintro ⟨a,q⟩
  rw [ExactRow.split_apply]
  change (a,0) + (0,q) = (a,q)
  simp

theorem genericProductSplit :
    genericRowSplit (K := K) ((finiteRow0 (dC := dC) M).split (productSection M)) =
      (TensorProduct.prodRight R K K M.P0 (TwoTermH0 dC)).symm := by
  rw [productSplit]
  simp [genericRowSplit,baseChangeEquiv_refl]

/-- Zero is the literal section of the empty degree-one quotient. -/
def emptySection : (finiteRow1 M).Section :=
  ⟨0, by apply LinearMap.ext; intro q; exact Subsingleton.elim _ _⟩

variable [FaithfulSMul R K]

/-- The unchanged degree-one row contributes one in any supplied frame. -/
theorem emptyRowScalar_one (p1 : IntegralDeterminantData R K M.P1) :
    rowScalar p1 p1 (zeroDeterminantData (R := R) (K := K))
      (finiteRow1 M) (emptySection M) = 1 := by
  unfold rowScalar determinantScalar
  have h : (fun i => genericRowSplit (K := K) ((finiteRow1 M).split (emptySection M))
      (((finProdBasis p1.basis (zeroDeterminantData (R := R) (K := K)).basis).reindex
        (finCongr (rowRankEquality p1 p1 (zeroDeterminantData (R := R) (K := K))
          (finiteRow1 M) (emptySection M)))) i)) = p1.basis := by
    funext i
    have hi : (finCongr (rowRankEquality p1 p1 (zeroDeterminantData (R := R) (K := K))
        (finiteRow1 M) (emptySection M))).symm i = Fin.castAdd 0 i := Fin.ext rfl
    simp only [Module.Basis.reindex_apply,hi]
    have hb : finProdBasis p1.basis (zeroDeterminantData (R := R) (K := K)).basis
        (Fin.castAdd 0 i) = (p1.basis i,0) := finProdBasis_castAdd _ _ i
    rw [hb]
    have hv (z : K ⊗[R] M.P1) :
        genericRowSplit (K := K) ((finiteRow1 M).split (emptySection M)) (z,0) = z := by
      induction z using TensorProduct.induction_on with
      | zero => exact map_zero _
      | tmul k a =>
        have hz : (0 : K ⊗[R] PUnit.{u+1}) = k ⊗ₜ[R] (0 : PUnit.{u+1}) :=
          (TensorProduct.tmul_zero (R := R) (N := PUnit.{u+1}) k).symm
        rw [hz,genericRowSplit_tmul,ExactRow.split_apply]
        change k ⊗ₜ[R] (a + 0) = k ⊗ₜ[R] a
        rw [add_zero]
      | add x y hx hy =>
        have hz : ((x+y,0) : (K ⊗[R] M.P1) × (K ⊗[R] PUnit.{u+1})) =
            (x,0)+(y,0) := by simp
        rw [hz,map_add,hx,hy]
    exact hv (p1.basis i)
  rw [h,Module.Basis.det_self]

end Rows

section Comparison
variable {R : Type u} {K : Type v}
  [CommRing R] [Field K] [Algebra R K]
  {A0 A1 B0 B1 C0 C1 : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0] [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1} {dB : B0 →ₗ[R] B1} {dC : C0 →ₗ[R] C1}
  {E : ExactTwoTerm dA dB dC} {M P : FiniteProjectiveModel R dA}
  [Module.Projective R (TwoTermH0 dC)] [Subsingleton (TwoTermH1 dC)]
  (L : CompatibleLift E M) (T : CompatibleLift E P)
  (f : TwoTermHom M.d P.d) (H : TwoTermHomotopy (P.toC.comp f) M.toC)
  (hf : IsQuasiIso f) (s : IntegralConeSection f)
  (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K P.P0) (q1 : IntegralDeterminantData R K P.P1)
  (b0 : IntegralDeterminantData R K (M.P0 × TwoTermH0 dC))
  (b0' : IntegralDeterminantData R K (P.P0 × TwoTermH0 dC))
  (c0 : IntegralDeterminantData R K (TwoTermH0 dC))

/-- Passing between grouped and ungrouped cone coordinates uses the actual
product/base-change maps on the same integral modules. -/
theorem coneCoordinate_square :
    (genericTripleEquiv (K := K) (orderedIntegralConeSplit
      (comparison L T f H) (comparison_isQuasiIso L T f H) (coneSection L T f H s))).trans
      ((genericRowSplit (K := K) ((finiteRow0 (dC := dC) P).split (productSection P))).prodCongr
        (LinearEquiv.refl K (K ⊗[R] M.P1))) =
    ((genericRowSplit (K := K) ((finiteRow0 (dC := dC) M).split (productSection M))).prodCongr
      (LinearEquiv.refl K (K ⊗[R] P.P1))).trans
        (genericProdEquiv (K := K) (orderedIntegralConeSplit
          (comparison L T f H) (comparison_isQuasiIso L T f H) (coneSection L T f H s))) := by
  rw [genericProductSplit,genericProductSplit]
  unfold genericTripleEquiv
  ext z <;> simp

/-- The raw cone scalar in arbitrary supplied middle frames. All row and
block-exchange factors are retained as a multiplicative equality. -/
theorem cone_scalar_rows :
    integralConeScalar b0 p1 b0' q1 (comparison L T f H)
      (comparison_isQuasiIso L T f H) (coneSection L T f H s) *
        rowScalar p0 b0 c0 (finiteRow0 (dC := dC) M) (productSection M) =
    rowScalar q0 b0' c0 (finiteRow0 (dC := dC) P) (productSection P) *
      ((-1 : K) ^ (p1.rank * c0.rank) * integralConeScalar p0 p1 q0 q1 f hf s *
        (-1 : K) ^ (c0.rank * q1.rank)) := by
  have hp := rowRankEquality p0 b0 c0 (finiteRow0 (dC := dC) M) (productSection M)
  have hq := rowRankEquality q0 b0' c0 (finiteRow0 (dC := dC) P) (productSection P)
  have hr : (p0.rank + c0.rank) + q1.rank = b0'.rank + p1.rank := by
    have hc := mixedRankEquality f hf s p0 p1 q0 q1 c0
    omega
  have h := congrArg (fun e => determinantScalar
    ((finProdBasis (finProdBasis p0.basis c0.basis) q1.basis).reindex (finCongr hr))
    (finProdBasis b0'.basis p1.basis) e) (coneCoordinate_square L T f H s)
  dsimp only at h
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis p0.basis c0.basis) q1.basis)
    (finProdBasis (finProdBasis q0.basis c0.basis) p1.basis)
    (finProdBasis b0'.basis p1.basis)
    (mixedRankEquality f hf s p0 p1 q0 q1 c0) (congrArg (· + p1.rank) hq),
    determinantScalar_fin_trans
    (finProdBasis (finProdBasis p0.basis c0.basis) q1.basis)
    (finProdBasis b0.basis q1.basis) (finProdBasis b0'.basis p1.basis)
    (congrArg (· + q1.rank) hp)
    (coneRankEquality b0 p1 b0' q1 (comparison L T f H)
      (comparison_isQuasiIso L T f H) (coneSection L T f H s))] at h
  rw [determinantScalar_fin_prod (finProdBasis q0.basis c0.basis) p1.basis
    b0'.basis p1.basis hq rfl,
    determinantScalar_fin_prod (finProdBasis p0.basis c0.basis) q1.basis
    b0.basis q1.basis hp rfl,cone_mixed_scalar L T f H hf s p0 p1 q0 q1 c0] at h
  simpa only [finCongr_refl,Module.Basis.reindex_refl,determinantScalar_refl,
    mul_one,integralConeScalar,rowScalar] using h.symm

end Comparison
end ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison
