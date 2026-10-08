module

public import RequestProject.DRR.InsertionMaps.ExtensionKernelComparison
public import RequestProject.DRR.InsertionMaps.TermIsomorphism

/-!
# The actual cone of the finite-kernel extension comparison

The cone section is built from the original kernel comparison section.
Its splitting is the kernel cone plus the preserved quotient cycles, two
ordered block exchanges and an integral determinant-one shear. The mixed
generic-coordinate determinant records both exchange signs explicitly.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct
universe u v
namespace ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison
open SerreLambda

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

/-- Retain the original integral cone section, with zero quotient coordinate. -/
def coneSection : IntegralConeSection (comparison L T f H) :=
  ⟨((LinearMap.fst R M.P1 P.P0 ∘ₗ s.1).prod
    ((LinearMap.snd R M.P1 P.P0 ∘ₗ s.1).prod (0 : P.P1 →ₗ[R] TwoTermH0 dC))), by
    ext a
    have hs := LinearMap.congr_fun s.2 a
    change f.f1 (s.1 a).1 + P.d (s.1 a).2 = a at hs
    change f.f1 (s.1 a).1 + (P.d (s.1 a).2 + T.block 0) = a
    rw [map_zero,add_zero]
    exact hs⟩

/-- The off-diagonal data is an integral shear on the ordered kernel cone. -/
def coneOutputShear : ((P.P0 × M.P1) × TwoTermH0 dC) ≃ₗ[R]
    (P.P0 × M.P1) × TwoTermH0 dC :=
  upperShear ((correction L T f H).prod (-L.block))

/-- Actual cone factorization, before generic fibres and determinant classes. -/
theorem cone_factor :
    orderedIntegralConeSplit (comparison L T f H) (comparison_isQuasiIso L T f H)
      (coneSection L T f H s) =
    lastTwoSwap.trans
      (((orderedIntegralConeSplit f hf s).prodCongr
        (LinearEquiv.refl R (TwoTermH0 dC))).trans
          ((coneOutputShear L T f H).trans lastTwoSwap)) := by
  apply LinearEquiv.ext
  rintro ⟨⟨a,q⟩,b⟩
  simp [orderedIntegralConeSplit,integralConeSplit_apply,coneSection,coneOutputShear,
    upperShear,lastTwoSwap_apply,comparison,CompatibleLift.differential,coneIn,
    sub_eq_add_neg,add_assoc,add_left_comm,add_comm]
  rfl

variable (p0 : IntegralDeterminantData R K M.P0) (p1 : IntegralDeterminantData R K M.P1)
  (q0 : IntegralDeterminantData R K P.P0) (q1 : IntegralDeterminantData R K P.P1)
  (c0 : IntegralDeterminantData R K (TwoTermH0 dC))

include f hf s in
/-- Rank equality uses the actual kernel cone equivalence. -/
theorem mixedRankEquality :
    (p0.rank + c0.rank) + q1.rank = (q0.rank + c0.rank) + p1.rank := by
  have h := coneRankEquality p0 p1 q0 q1 f hf s
  omega

/-- Both quotient/kernel block exchanges survive in the mixed cone scalar. -/
theorem cone_mixed_scalar :
    determinantScalar
      ((finProdBasis (finProdBasis p0.basis c0.basis) q1.basis).reindex
        (finCongr (mixedRankEquality f hf s p0 p1 q0 q1 c0)))
      (finProdBasis (finProdBasis q0.basis c0.basis) p1.basis)
      (genericTripleEquiv (K := K) (orderedIntegralConeSplit
        (comparison L T f H) (comparison_isQuasiIso L T f H) (coneSection L T f H s))) =
      (-1 : K) ^ (p1.rank * c0.rank) * integralConeScalar p0 p1 q0 q1 f hf s *
        (-1 : K) ^ (c0.rank * q1.rank) := by
  rw [cone_factor L T f H hf s]
  simp only [genericTripleEquiv_trans,genericTripleEquiv_prodCongr,
    genericTripleEquiv_lastTwoSwap,baseChangeEquiv_refl]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis p0.basis c0.basis) q1.basis)
    (finProdBasis (finProdBasis p0.basis q1.basis) c0.basis)
    (finProdBasis (finProdBasis q0.basis c0.basis) p1.basis)
    (Nat.add_right_comm p0.rank c0.rank q1.rank)
    (by have h := coneRankEquality p0 p1 q0 q1 f hf s; omega)]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis p0.basis q1.basis) c0.basis)
    (finProdBasis (finProdBasis q0.basis p1.basis) c0.basis)
    (finProdBasis (finProdBasis q0.basis c0.basis) p1.basis)
    (congrArg (· + c0.rank) (coneRankEquality p0 p1 q0 q1 f hf s))
    (Nat.add_right_comm q0.rank p1.rank c0.rank)]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis q0.basis p1.basis) c0.basis)
    (finProdBasis (finProdBasis q0.basis p1.basis) c0.basis)
    (finProdBasis (finProdBasis q0.basis c0.basis) p1.basis)
    rfl (Nat.add_right_comm q0.rank p1.rank c0.rank)]
  rw [determinantScalar_fin_lastTwoSwap,determinantScalar_fin_lastTwoSwap,
    determinantScalar_fin_prod (finProdBasis p0.basis q1.basis) c0.basis
      (finProdBasis q0.basis p1.basis) c0.basis
      (coneRankEquality p0 p1 q0 q1 f hf s) rfl]
  have hu : determinantScalar (finProdBasis (finProdBasis q0.basis p1.basis) c0.basis)
      (finProdBasis (finProdBasis q0.basis p1.basis) c0.basis)
      (genericTripleEquiv (K := K) (coneOutputShear L T f H)) = 1 := by
    rw [coneOutputShear,genericTripleEquiv_upperShear,finProdBasis,
      determinantScalar_reindex,determinantScalar_upperShear]
  simp only [finCongr_refl,Module.Basis.reindex_refl,hu,determinantScalar_refl,
    mul_one,one_mul,integralConeScalar]

end ArithCoh.DRR.InsertionMaps.ExtensionModel.KernelComparison
