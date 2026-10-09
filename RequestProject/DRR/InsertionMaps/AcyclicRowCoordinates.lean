module

public import RequestProject.DRR.AcyclicFrameTransport

/-!
# Actual product-row and geometric-row determinant coordinates

A genuine geometric exact row and its integral section define the middle
term map. Its arbitrary-frame determinant times the finite product-row
scalar equals the original geometric row scalar. This is the coordinate
bridge needed by the acyclic geometric insertion comparison.
-/

@[expose] public section
noncomputable section
universe u v
set_option maxHeartbeats 800000

namespace ArithCoh.DRR.InsertionMaps
open SerreLambda AcyclicModel ExtensionModel

section Frame
variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K]
  {Q D : Type u} [AddCommGroup Q] [Module R Q] [AddCommGroup D] [Module R D]
  (γ : Q ≃ₗ[R] D) (c : IntegralDeterminantData R K D)

/-- The generic determinant in genuinely pulled-back quotient frames is one. -/
theorem pullbackDeterminantScalar :
    determinantScalar (c.pullback γ).basis c.basis (baseChangeEquiv (K := K) γ) = 1 := by
  have h := degreeZeroConeScalar_frames γ (c.pullback γ) c
  rw [degreeZeroConeScalar] at h
  simpa only [IntegralDeterminantData.pullback_rank,finCongr_refl,
    Module.Basis.reindex_refl] using h.symm

end Frame

section Row
variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K]
  {A0 A1 C0 C1 B D : Type u}
  [AddCommGroup A0] [Module R A0] [AddCommGroup A1] [Module R A1]
  [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
  [AddCommGroup B] [Module R B] [AddCommGroup D] [Module R D]
  {dA : A0 →ₗ[R] A1} {dC : C0 →ₗ[R] C1}
  (M : FiniteProjectiveModel R dA) (G : ExactRow R M.P0 B D)
  (γ : TwoTermH0 dC ≃ₗ[R] D) (s : G.Section)

/-- The middle term map is constructed from the actual row section. -/
def acyclicRowSplit : (M.P0 × TwoTermH0 dC) ≃ₗ[R] B :=
  ((LinearEquiv.refl R M.P0).prodCongr γ).trans (G.split s)

theorem acyclicRowSplit_injection :
    (acyclicRowSplit M G γ s).toLinearMap ∘ₗ (finiteRow0 (dC := dC) M).i =
      G.i ∘ₗ (LinearEquiv.refl R M.P0).toLinearMap := by
  apply LinearMap.ext
  intro a
  simp [acyclicRowSplit,finiteRow0]

theorem acyclicRowSplit_quotient :
    G.q ∘ₗ (acyclicRowSplit M G γ s).toLinearMap =
      γ.toLinearMap ∘ₗ (finiteRow0 (dC := dC) M).q := by
  apply LinearMap.ext
  rintro ⟨a,q⟩
  change G.q (G.split s (a,γ q)) = γ q
  exact G.quotient_split s (a,γ q)

theorem acyclicRowSplit_section :
    transportedSection (finiteRow0 (dC := dC) M) G
      (acyclicRowSplit M G γ s) γ (acyclicRowSplit_quotient M G γ s)
      (KernelComparison.productSection M) = s := by
  apply Subtype.ext
  apply LinearMap.ext
  intro d
  simp [transportedSection,KernelComparison.productSection,acyclicRowSplit]

/-- Compute the actual middle transport and product-row insertion together,
in arbitrary supplied middle determinant frames. -/
theorem acyclicRowSplit_scalar
    (a : IntegralDeterminantData R K M.P0)
    (m : IntegralDeterminantData R K (M.P0 × TwoTermH0 dC))
    (b : IntegralDeterminantData R K B) (c : IntegralDeterminantData R K D) :
    determinantScalar (m.basis.reindex
      (finCongr (degreeZeroRank (acyclicRowSplit M G γ s) m b))) b.basis
        (baseChangeEquiv (K := K) (acyclicRowSplit M G γ s)) *
      rowScalar a m (c.pullback γ) (finiteRow0 (dC := dC) M)
        (KernelComparison.productSection M) = rowScalar a b c G s := by
  have hn := genericSplit_naturality (K := K) (finiteRow0 (dC := dC) M) G
    (LinearEquiv.refl R M.P0) (acyclicRowSplit M G γ s) γ
    (acyclicRowSplit_injection M G γ s) (acyclicRowSplit_quotient M G γ s)
    (KernelComparison.productSection M)
  rw [acyclicRowSplit_section] at hn
  have hp := rowRankEquality a m (c.pullback γ) (finiteRow0 (dC := dC) M)
    (KernelComparison.productSection M)
  have hb := degreeZeroRank (acyclicRowSplit M G γ s) m b
  have hg := rowRankEquality a b c G s
  have h := congrArg (fun e => determinantScalar
    ((finProdBasis a.basis (c.pullback γ).basis).reindex (finCongr hg)) b.basis e) hn
  dsimp only at h
  rw [determinantScalar_fin_trans (finProdBasis a.basis (c.pullback γ).basis)
    m.basis b.basis hp hb,
    determinantScalar_fin_trans (finProdBasis a.basis (c.pullback γ).basis)
    (finProdBasis a.basis c.basis) b.basis rfl hg,
    baseChangeEquiv_refl,
    determinantScalar_fin_prod a.basis (c.pullback γ).basis a.basis c.basis rfl rfl] at h
  simp only [finCongr_refl,Module.Basis.reindex_refl,determinantScalar_refl,one_mul] at h
  rw [pullbackDeterminantScalar γ c,mul_one] at h
  exact h

end Row
end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.AcyclicModel
open SerreLambda InsertionMaps

variable {R : Type u} {K : Type v} [CommRing R] [Field K] [Algebra R K]
  [FaithfulSMul R K]
  {A B : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- The degree-zero coordinate calculation applies to an actual chain map
whose zero differentials and two term maps have been proved independently. -/
theorem degreeZeroTransport_coordinate_hom
    {dA : A →ₗ[R] PUnit.{u + 1}} {dB : B →ₗ[R] PUnit.{u + 1}}
    (hA : dA = 0) (hB : dB = 0)
    (e : A ≃ₗ[R] B) (f : TwoTermHom dA dB) (hf : IsQuasiIso f)
    (h0 : f.f0 = e.toLinearMap) (h1 : f.f1 = LinearMap.id)
    (a : IntegralDeterminantData R K A) (b : IntegralDeterminantData R K B)
    (x : LambdaLine a.lattice (zeroDeterminantData (R := R) (K := K)).lattice) :
    (concentratedLambdaEquiv b.lattice
      (twoTermDetTransport a (zeroDeterminantData (R := R) (K := K))
        b (zeroDeterminantData (R := R) (K := K)) f hf x) : K) =
    determinantScalar (a.basis.reindex (finCongr (degreeZeroRank e a b))) b.basis
      (baseChangeEquiv (K := K) e) * (concentratedLambdaEquiv a.lattice x : K) := by
  subst dA dB
  have h : f = termIsoHom (dP := (0 : A →ₗ[R] PUnit.{u + 1}))
      (dQ := (0 : B →ₗ[R] PUnit.{u + 1})) e (LinearEquiv.refl R _) (by simp) := by
    apply TwoTermHom.ext'
    · exact h0
    · exact h1
  subst f
  exact degreeZeroTransport_coordinate_frames e a b x

end ArithCoh.DRR.AcyclicModel
