import FaltingsRROriginalSerrePointFactorization
import FaltingsRROriginalSerreDualCoefficient

/-! SOURCE ONLY / UNCOMPILED. The actual official SERRE_lambda coefficient
on the original complex H0 and FULL H1 determinant generators. Pairing0
is H1(Serre L) -> dual H0(L), and pairing1 is H0(Serre L) -> dual H1(L).
No chosen comparison scalar, pairing normalization, metric identity, or
rank-only replacement is assumed. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open scoped Classical TensorProduct
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.FiniteHermitian ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Faltings.RiemannRochConstruction.OriginalCompatibleExtension
local macro "serrePointCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualArithmeticPointDeterminant04
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalSerre_coordinate_transport
    {V W V' W' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup V'] [Module ℂ V']
    [AddCommGroup W'] [Module ℂ W'] {n m : ℕ}
    (a : Basis (Fin n) ℂ V) (b : Basis (Fin m) ℂ W)
    (a' : Basis (Fin n) ℂ V') (b' : Basis (Fin m) ℂ W')
    (e0 : V ≃ₗ[ℂ] V') (e1 : W ≃ₗ[ℂ] W')
    (h0 : a.map e0 = a') (h1 : b.map e1 = b')
    (x : CohomologyLine V W) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    topLineCoordinate a' b' (cohomologyExteriorTransport e0 e1 x) =
      topLineCoordinate a b x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  conv_lhs => rw [← topLineVector_spans a b x]
  rw [map_smul, topLineVector_transport, h0, h1, map_smul]
  simp only [topLineCoordinate, topLineVector, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, detLineCoordinate_detLineVector, smul_eq_mul, mul_one]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "S" => arithmeticSerreTarget C L hL
local notation "hS" => arithmeticSerreTarget_locallyRankOne C L hL
local notation "M" => commonCechFiniteModel C₀ L hL
local notation "N" => arithmeticSerreTargetFiniteModel C L hL
local notation "p₀" => integralDeterminantData (𝓞 K) K (M).P0
local notation "p₁" => integralDeterminantData (𝓞 K) K (M).P1
local notation "V₀" => complexTerm (R := 𝓞 K) (K := K) (M).P0
local notation "V₁" => complexTerm (R := 𝓞 K) (K := K) (M).P1
local notation "D₀" => complexTerm (R := 𝓞 K) (K := K) (Module.Dual (𝓞 K) (M).P1)
local notation "D₁" => complexTerm (R := 𝓞 K) (K := K) (Module.Dual (𝓞 K) (M).P0)
local notation "dP" => complexDifferential (K := K) (M).d
local notation "dD" => complexDifferential (K := K) (DRR.dualD (M).d)
local instance : InnerProductSpace.Core ℂ V₀ :=
  (serrePointCore% originalFiniteCoordinateCore) (complexTermBasis p₀)
local instance : InnerProductSpace.Core ℂ V₁ :=
  (serrePointCore% originalFiniteCoordinateCore) (complexTermBasis p₁)
local instance : InnerProductSpace.Core ℂ D₀ :=
  (serrePointCore% originalFiniteCoordinateCore) (complexTermBasis (p₁).dual)
local instance : InnerProductSpace.Core ℂ D₁ :=
  (serrePointCore% originalFiniteCoordinateCore) (complexTermBasis (p₀).dual)
local instance : NormedAddCommGroup V₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup V₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup D₀ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : NormedAddCommGroup D₁ := InnerProductSpace.Core.toNormedAddCommGroup
local instance : InnerProductSpace ℂ V₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ V₁ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ D₀ := InnerProductSpace.ofCore _
local instance : InnerProductSpace ℂ D₁ := InnerProductSpace.ofCore _
local notation "eL₀" => originalRRFiniteModelPointH0 C₀ L hL M σ
local notation "eL₁" => originalRRFiniteModelPointH1 C₀ L hL M σ
local notation "eS₀" => originalRRFiniteModelPointH0 C₀ S hS N σ
local notation "eS₁" => originalRRFiniteModelPointH1 C₀ S hS N σ
local notation "H[" F "," q "]" => pointH C₀ σ (complexLine C₀ σ F) q

/-- Actual SERRE_lambda in arbitrary original cohomology frames. The full
H1 denominator is retained, and the only discarded scalars are the explicit
rank and negative-transpose signs, whose complex norms are one. -/
theorem originalPointSerreLambda_coefficient_norm {p q : ℕ}
    (bL0 : Basis (Fin p) ℂ H[L,0]) (bL1 : Basis (Fin q) ℂ H[L,1])
    (bS0 : Basis (Fin q) ℂ H[S,0]) (bS1 : Basis (Fin p) ℂ H[S,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ‖topLineCoordinate bS0 bS1
      (originalPointSerreLambda C L hL σ (topLineVector bL0 bL1))‖ =
    ‖(originalPairingMatrix (originalPointSerrePairing0 C L hL σ).toLinearMap
        bS1 bL0).det‖ /
      ‖(originalPairingMatrix (originalPointSerrePairing1 C L hL σ).toLinearMap
        bS0 bL1).det‖ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let t0 := LinearEquiv.ofBijective (originalS3BComplexTrace C L hL σ).H0map
    (originalS3BComplexTrace_isQuasiIso C L hL σ).1
  let t1 := LinearEquiv.ofBijective (originalS3BComplexTrace C L hL σ).H1map
    (originalS3BComplexTrace_isQuasiIso C L hL σ).2
  let u0 := LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H0map
    (originalS3BComplexInverse_isQuasiIso C L hL σ).1
  let u1 := LinearEquiv.ofBijective (originalS3BComplexInverse C L hL σ).H1map
    (originalS3BComplexInverse_isQuasiIso C L hL σ).2
  have hu0 : u0 = t0.symm := originalS3BComplexInverse_H0 C L hL σ
  have hu1 : u1 = t1.symm := originalS3BComplexInverse_H1 C L hL σ
  let a : Basis (Fin p) ℂ (H0 dP) := bL0.map (eL₀).symm
  let cQ : Basis (Fin q) ℂ (TwoTermH1 dP) := bL1.map (eL₁).symm
  let c : Basis (Fin q) ℂ (H1 dP) := cQ.map (cokernelHarmonicEquiv dP)
  let da : Basis (Fin q) ℂ (H0 dD) := bS0.map ((eS₀).symm.trans t0)
  let dcQ : Basis (Fin p) ℂ (TwoTermH1 dD) := bS1.map ((eS₁).symm.trans t1)
  let dc : Basis (Fin p) ℂ (H1 dD) := dcQ.map (cokernelHarmonicEquiv dD)
  have hc : c.map (cokernelHarmonicEquiv dP).symm = cQ := by
    apply Basis.eq_of_apply_eq
    intro i
    exact (cokernelHarmonicEquiv dP).symm_apply_apply _
  have hdc : dc.map (cokernelHarmonicEquiv dD).symm = dcQ := by
    apply Basis.eq_of_apply_eq
    intro i
    exact (cokernelHarmonicEquiv dD).symm_apply_apply _
  let pA := Module.finBasis ℂ (A dP)
  let pB := pA.map (dA dP)
  let dA' := Module.finBasis ℂ (A dD)
  let dB' := dA'.map (dA dD)
  have hr : Module.finrank ℂ (A dD) = Module.finrank ℂ (A dP) := by
    have h := Fintype.card_congr
      (((originalInsertionAdaptedBasis1 dD dc dB').map
        (originalComplexDualTerm σ (M).P0)).indexEquiv
        (originalInsertionAdaptedBasis0 dP a pA).dualBasis)
    simp only [Fintype.card_fin] at h
    omega
  let dA0 := dA'.reindex (finCongr hr)
  let dB := dA0.map (dA dD)
  have hdual := originalSerreDual_cohomology_coefficient_norm dP dD
    (genericDifferentialRank (K := K) (M).d)
    (complexTermBasis p₀) (complexTermBasis p₁)
    (complexTermBasis (p₁).dual) (complexTermBasis (p₀).dual)
    (originalComplexDualTerm σ (M).P1) (originalComplexDualTerm σ (M).P0)
    (originalComplexDualTerm_basis σ p₁) (originalComplexDualTerm_basis σ p₀)
    (originalComplexDualTerm_dualD_evaluation σ (M).d)
    a c pA pB da dc dA0 dB
  change ‖topLineCoordinate da (dc.map (cokernelHarmonicEquiv dD).symm)
    (originalSerreModelCohomologyDual C L hL σ
      (topLineVector a (c.map (cokernelHarmonicEquiv dP).symm)))‖ = _ at hdual
  rw [hc, hdc] at hdual
  have hP0 : originalSerreHarmonicPair0 dP dD (originalComplexDualTerm σ (M).P0) a dc =
      originalPairingMatrix (originalPointSerrePairing0 C L hL σ).toLinearMap bS1 bL0 := by
    ext i j
    change originalComplexDualTerm σ (M).P0
      (cokernelHarmonicEquiv dD (t1 ((eS₁).symm (bS1 i))) : D₁)
      ((eL₀).symm (bL0 j) : V₀) =
      originalComplexDualH1 σ (M).d (t1 ((eS₁).symm (bS1 i))) ((eL₀).symm (bL0 j))
    rw [← originalComplexDualH1_evaluation,
      ← cokernelHarmonicEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  have hP1 : originalSerreHarmonicPair1 dP dD (originalComplexDualTerm σ (M).P1) c da =
      originalPairingMatrix (originalPointSerrePairing1 C L hL σ).toLinearMap bS0 bL1 := by
    ext i j
    change originalComplexDualTerm σ (M).P1 (t0 ((eS₀).symm (bS0 i)) : D₀)
      (cokernelHarmonicEquiv dP ((eL₁).symm (bL1 j)) : V₁) =
      originalComplexDualH0 σ (M).d (t0 ((eS₀).symm (bS0 i))) ((eL₁).symm (bL1 j))
    rw [← originalComplexDualH0_evaluation,
      ← cokernelHarmonicEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  rw [hP0, hP1] at hdual
  have htarget0 : da.map (u0.trans eS₀) = bS0 := by
    apply Basis.eq_of_apply_eq
    intro i
    simp only [da, Basis.map_apply, LinearEquiv.trans_apply, hu0,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  have htarget1 : dcQ.map (u1.trans eS₁) = bS1 := by
    apply Basis.eq_of_apply_eq
    intro i
    simp only [dcQ, Basis.map_apply, LinearEquiv.trans_apply, hu1,
      LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  rw [originalPointSerreLambda_factorization]
  simp only [LinearEquiv.trans_apply]
  rw [topLineVector_transport]
  change ‖topLineCoordinate bS0 bS1
    (cohomologyExteriorTransport (u0.trans eS₀) (u1.trans eS₁)
      (originalSerreModelCohomologyDual C L hL σ (topLineVector a cQ)))‖ = _
  rw [originalSerre_coordinate_transport da dcQ bS0 bS1
    (u0.trans eS₀) (u1.trans eS₁) htarget0 htarget1]
  exact hdual

end ArithCoh.Faltings.RiemannRochConstruction
