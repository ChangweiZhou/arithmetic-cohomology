module

public import RequestProject.SerreLambda.IntegralDualDeterminantNaturality
public import RequestProject.SerreLambda.IntegralDualLatticeCoordinates

/-!
# Quasi-isomorphism naturality of the actual integral reversed-dual line map

This file compares the retained generic fibre of the integral dual cone with
inverse transposition, then descends the exact normalized scalar identity to
the tensor of integral determinant lattices and ordinary duals.
-/

@[expose] public section
noncomputable section
open scoped TensorProduct

namespace ArithCoh.SerreLambda
open DRR

section GenericDual
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {A B C D : Type*}
  [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
  [AddCommGroup B] [Module R B] [Module.Finite R B] [Module.Projective R B]
  [AddCommGroup C] [Module R C] [Module.Finite R C] [Module.Projective R C]
  [AddCommGroup D] [Module R D] [Module.Finite R D] [Module.Projective R D]

/-- Extending an integral form evaluates linearly on every pure tensor. -/
theorem integralDualChart_tmul_evaluation
    (l : K) (φ : Module.Dual R A) (x : A) :
    integralDualChart (K := K) A φ (l ⊗ₜ[R] x) =
      l * algebraMap R K (φ x) := by
  simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    integralDualChart_apply] using
    (integralDualChart (K := K) A φ).map_smul l (1 ⊗ₜ[R] x)

/-- Both tensor coefficients appear in the extended integral evaluation
pairing, with the structural map applied only to the integral value. -/
theorem integralDualBaseChange_tmul_evaluation
    (k l : K) (φ : Module.Dual R A) (x : A) :
    integralDualBaseChange (R := R) (K := K) A (k ⊗ₜ[R] φ) (l ⊗ₜ[R] x) =
      k * l * algebraMap R K (φ x) := by
  rw [integralDualBaseChange_tmul]
  have h : integralDualChart (K := K) A φ (l ⊗ₜ[R] x) =
      l * algebraMap R K (φ x) := by
    simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      integralDualChart_apply] using
      (integralDualChart (K := K) A φ).map_smul l (1 ⊗ₜ[R] x)
  simp only [LinearMap.smul_apply, smul_eq_mul, h, mul_assoc]

@[simp] theorem genericProdEquiv_symm (e : (A × B) ≃ₗ[R] C × D) :
    genericProdEquiv (K := K) e.symm = (genericProdEquiv (K := K) e).symm := rfl

/-- The generic fibre of the actual integral inverse transpose is the
ordinary field inverse transpose, through the evaluation-normalized charts. -/
theorem genericProdEquiv_reversedDualProd
    (e : (A × B) ≃ₗ[R] C × D) :
    (genericProdEquiv (K := K) (reversedDualProd e)).trans
        ((integralDualBaseChange (R := R) (K := K) D).prodCongr
          (integralDualBaseChange (R := R) (K := K) C)) =
      ((integralDualBaseChange (R := R) (K := K) B).prodCongr
        (integralDualBaseChange (R := R) (K := K) A)).trans
        (reversedDualProd (genericProdEquiv (K := K) e)) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k φ
    apply Prod.ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro l d
      have he := genericProdEquiv_tmul (K := K) e.symm l (0 : C) d
      simp only [genericProdEquiv_symm, TensorProduct.tmul_zero] at he
      have hd := genericProdEquiv_tmul (K := K) (reversedDualProd e) k φ (0 : Module.Dual R A)
      simp only [TensorProduct.tmul_zero] at hd
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_zero]
      rw [hd, reversedDualProd_fst, he]
      simp [integralDualBaseChange_tmul_evaluation, integralDualChart_tmul_evaluation, reversedDualProd_fst]
    · apply TensorProduct.AlgebraTensorModule.ext
      intro l c
      have he := genericProdEquiv_tmul (K := K) e.symm l c (0 : D)
      simp only [genericProdEquiv_symm, TensorProduct.tmul_zero] at he
      have hd := genericProdEquiv_tmul (K := K) (reversedDualProd e) k φ (0 : Module.Dual R A)
      simp only [TensorProduct.tmul_zero] at hd
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_zero]
      rw [hd, reversedDualProd_snd, he]
      simp [integralDualBaseChange_tmul_evaluation, integralDualChart_tmul_evaluation, reversedDualProd_snd]
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k ψ
    apply Prod.ext
    · apply TensorProduct.AlgebraTensorModule.ext
      intro l d
      have he := genericProdEquiv_tmul (K := K) e.symm l (0 : C) d
      simp only [genericProdEquiv_symm, TensorProduct.tmul_zero] at he
      have hd := genericProdEquiv_tmul (K := K) (reversedDualProd e) k (0 : Module.Dual R B) ψ
      simp only [TensorProduct.tmul_zero] at hd
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_zero]
      rw [hd, reversedDualProd_fst, he]
      simp [integralDualBaseChange_tmul_evaluation, integralDualChart_tmul_evaluation, reversedDualProd_fst]
    · apply TensorProduct.AlgebraTensorModule.ext
      intro l c
      have he := genericProdEquiv_tmul (K := K) e.symm l c (0 : D)
      simp only [genericProdEquiv_symm, TensorProduct.tmul_zero] at he
      have hd := genericProdEquiv_tmul (K := K) (reversedDualProd e) k (0 : Module.Dual R B) ψ
      simp only [TensorProduct.tmul_zero] at hd
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
        LinearEquiv.prodCongr_apply, LinearMap.inl_apply, LinearMap.inr_apply, map_zero]
      rw [hd, reversedDualProd_snd, he]
      simp [integralDualBaseChange_tmul_evaluation, integralDualChart_tmul_evaluation, reversedDualProd_snd]

/-- Product bases of the actual integral duals become the ordinary product
of field-dual bases through the fixed generic comparison. -/
theorem integralDualBasis_finProdBasis_map {m n : ℕ}
    (a : Module.Basis (Fin m) K (K ⊗[R] A))
    (b : Module.Basis (Fin n) K (K ⊗[R] B)) :
    (finProdBasis (integralDualBasis a) (integralDualBasis b)).map
      ((integralDualBaseChange (R := R) (K := K) A).prodCongr
        (integralDualBaseChange (R := R) (K := K) B)) =
      finProdBasis a.dualBasis b.dualBasis := by
  apply DFunLike.ext
  intro i
  induction i using Fin.addCases <;>
    simp [integralDualBasis, finProdBasis_castAdd, finProdBasis_natAdd]

end GenericDual

section IntegralConeScalars
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [Module.Finite R P0] [Module.Projective R P0]
  [AddCommGroup P1] [Module R P1] [Module.Finite R P1] [Module.Projective R P1]
  [AddCommGroup Q0] [Module R Q0] [Module.Finite R Q0] [Module.Projective R Q0]
  [AddCommGroup Q1] [Module R Q1] [Module.Finite R Q1] [Module.Projective R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

variable (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

/-- The scalar of the actual dual integral cone is the scalar of the field
inverse transpose in the evaluation dual bases. -/
theorem integralConeScalar_dual_coordinates
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f) :
    integralConeScalar q1.dual q0.dual p1.dual p0.dual
        (dualHom f) (dualHom_isQuasiIso f hf) (dualConeSection f hf s) =
      determinantScalar
        ((finProdBasis q1.basis.dualBasis p0.basis.dualBasis).reindex
          (finCongr (coneRankEquality q1.dual q0.dual p1.dual p0.dual
            (dualHom f) (dualHom_isQuasiIso f hf) (dualConeSection f hf s))))
        (finProdBasis p1.basis.dualBasis q0.basis.dualBasis)
        (reversedDualProd
          (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s))) := by
  let u := (integralDualBaseChange (R := R) (K := K) Q1).prodCongr
    (integralDualBaseChange (R := R) (K := K) P0)
  let v := (integralDualBaseChange (R := R) (K := K) P1).prodCongr
    (integralDualBaseChange (R := R) (K := K) Q0)
  let h := coneRankEquality q1.dual q0.dual p1.dual p0.dual
    (dualHom f) (dualHom_isQuasiIso f hf) (dualConeSection f hf s)
  let a := (finProdBasis q1.dual.basis p0.dual.basis).reindex (finCongr h)
  let b := finProdBasis p1.dual.basis q0.dual.basis
  let e := genericProdEquiv (K := K) (reversedDualProd (orderedIntegralConeSplit f hf s))
  have ha : a.map u =
      (finProdBasis q1.basis.dualBasis p0.basis.dualBasis).reindex (finCongr h) := by
    have hb := integralDualBasis_finProdBasis_map q1.basis p0.basis
    apply DFunLike.ext
    intro i
    simpa only [a, Module.Basis.map_apply, Module.Basis.reindex_apply] using
      congrArg (fun b => b ((finCongr h).symm i)) hb
  have hb : b.map v = finProdBasis p1.basis.dualBasis q0.basis.dualBasis :=
    integralDualBasis_finProdBasis_map p1.basis q0.basis
  have he : (u.symm.trans e).trans v =
      reversedDualProd (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s)) := by
    apply LinearEquiv.ext
    intro x
    have hh := congrArg (fun w => w (u.symm x))
      (genericProdEquiv_reversedDualProd (orderedIntegralConeSplit f hf s))
    simpa only [u, v, e, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hh
  unfold integralConeScalar
  rw [orderedIntegralConeSplit_dual f hf (dualHom_isQuasiIso f hf) s]
  change determinantScalar a b e = _
  rw [← determinantScalar_map_conjugate a b u v e, ha, hb, he]

/-- The actual raw dual and original cone scalars multiply to the two
explicit Koszul block-exchange signs. -/
theorem integralConeScalar_dual_mul
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) (t : IntegralConeSection (dualHom f)) :
    integralConeScalar q1.dual q0.dual p1.dual p0.dual
        (dualHom f) (dualHom_isQuasiIso f hf) t *
      integralConeScalar p0 p1 q0 q1 f hf s =
        (-1 : K) ^ (p0.rank * q1.rank + q0.rank * p1.rank) := by
  rw [integralConeScalar_section_independent q1.dual q0.dual p1.dual p0.dual
    (dualHom f) (dualHom_isQuasiIso f hf) (dualConeSection f hf s) t,
    integralConeScalar_dual_coordinates p0 p1 q0 q1 f hf s]
  exact determinantScalar_fin_reversedDualProd_mul p0.basis q1.basis q0.basis p1.basis
    (coneRankEquality p0 p1 q0 q1 f hf s)
    (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s))

/-- Both normalized transport scalars have product equal to the product of
the two differential-rank corrections. No determinant-natural map is assumed. -/
theorem integralConeScalar_dual_normalized_mul
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) (t : IntegralConeSection (dualHom f)) :
    ((-1 : K) ^ (q0.rank * (p0.rank + 1)) *
      integralConeScalar q1.dual q0.dual p1.dual p0.dual
        (dualHom f) (dualHom_isQuasiIso f hf) t) *
      ((-1 : K) ^ (p1.rank * (q1.rank + 1)) *
        integralConeScalar p0 p1 q0 q1 f hf s) =
      (-1 : K) ^ genericDifferentialRank (K := K) dP *
        (-1 : K) ^ genericDifferentialRank (K := K) dQ := by
  calc
    _ = ((-1 : K) ^ (q0.rank * (p0.rank + 1)) *
        (-1 : K) ^ (p1.rank * (q1.rank + 1))) *
      (integralConeScalar q1.dual q0.dual p1.dual p0.dual
          (dualHom f) (dualHom_isQuasiIso f hf) t *
        integralConeScalar p0 p1 q0 q1 f hf s) := by ring
    _ = _ := by
      rw [integralConeScalar_dual_mul p0 p1 q0 q1 f hf s t, ← pow_add, ← pow_add, ← pow_add]
      have hs := dualCone_normalization_sign (K := K) p0.rank p1.rank q0.rank q1.rank
        (genericDifferentialRank (K := K) dP) (genericDifferentialRank (K := K) dQ)
        (coneRankEquality p0 p1 q0 q1 f hf s)
        (genericDifferentialRank_quasiIso p0 q0 f hf)
      convert hs using 2 <;> omega

end IntegralConeScalars

section LineNaturality
variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [Module.Finite R P0] [Module.Projective R P0]
  [AddCommGroup P1] [Module R P1] [Module.Finite R P1] [Module.Projective R P1]
  [AddCommGroup Q0] [Module R Q0] [Module.Finite R Q0] [Module.Projective R Q0]
  [AddCommGroup Q1] [Module R Q1] [Module.Finite R Q1] [Module.Projective R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The actual reversal map has the computed differential-rank sign in the
literal lattice coordinate, by integral evaluation and bidual evaluation. -/
theorem integralDualDeterminant_coordinate
    (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
    (d : P0 →ₗ[R] P1) (x : IntegralLambdaLine p0 p1 d) :
    (lambdaLatticeEquiv p1.dual.lattice p0.dual.lattice
      (integralDualDeterminant p0 p1 d x) : K) =
      (-1 : K) ^ genericDifferentialRank (K := K) d *
        (lambdaLatticeEquiv p0.lattice p1.lattice x : K) := by
  change (lambdaLatticeEquiv p1.lattice⁻¹ p0.lattice⁻¹
    (((-1 : R) ^ genericDifferentialRank (K := K) d) •
      lambdaReversalDualRaw p0.lattice p1.lattice x) : K) = _
  rw [map_smul]
  change (((-1 : R) ^ genericDifferentialRank (K := K) d) •
    (lambdaLatticeEquiv p1.lattice⁻¹ p0.lattice⁻¹
      (lambdaReversalDualRaw p0.lattice p1.lattice x) : K)) = _
  rw [Algebra.smul_def, map_pow, map_neg, map_one, lambdaReversalDualRaw_coordinate]

variable (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

/-- The complete integral duality square, proved from the actual dual cone
and both evaluation-normalized line maps. It holds for every pair of
integral cone sections. -/
theorem integralDualDeterminant_naturality_with_sections
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) (t : IntegralConeSection (dualHom f)) :
    ((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).trans
        (integralDualDeterminant q0 q1 dQ)).trans
      (integralTwoTermDeterminantTransport q1.dual q0.dual p1.dual p0.dual
        (dualHom f) (dualHom_isQuasiIso f hf) t) =
      integralDualDeterminant p0 p1 dP := by
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv p1.dual.lattice p0.dual.lattice).injective
  apply Subtype.ext
  simp only [LinearEquiv.trans_apply]
  rw [integralTwoTermDeterminantTransport_coordinate,
    integralDualDeterminant_coordinate, integralTwoTermDeterminantTransport_coordinate,
    integralDualDeterminant_coordinate]
  let c := (-1 : K) ^ (p1.rank * (q1.rank + 1)) *
    integralConeScalar p0 p1 q0 q1 f hf s
  let dc := (-1 : K) ^ (q0.rank * (p0.rank + 1)) *
    integralConeScalar q1.dual q0.dual p1.dual p0.dual
      (dualHom f) (dualHom_isQuasiIso f hf) t
  let sp := (-1 : K) ^ genericDifferentialRank (K := K) dP
  let sq := (-1 : K) ^ genericDifferentialRank (K := K) dQ
  let z : K := lambdaLatticeEquiv p0.lattice p1.lattice x
  have hn : dc * c = sp * sq :=
    integralConeScalar_dual_normalized_mul p0 p1 q0 q1 f hf s t
  have hsq : sq * sq = 1 := by
    dsimp [sq]
    rw [← mul_pow]
    simp
  change dc * (sq * (c * z)) = sp * z
  calc
    _ = (dc * c) * (sq * z) := by ring
    _ = (sp * sq) * (sq * z) := by rw [hn]
    _ = sp * z := by rw [mul_assoc, ← mul_assoc sq sq z, hsq, one_mul]

/-- Quasi-isomorphism naturality of the actual integral reversal-dual map.
The transport in the reversed direction is inverted because ordinary duality
is contravariant. All four maps are genuine integral linear equivalences. -/
theorem integralDualDeterminant_naturality
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    (twoTermDetTransport p0 p1 q0 q1 f hf).trans
        (integralDualDeterminant q0 q1 dQ) =
      (integralDualDeterminant p0 p1 dP).trans
        (twoTermDetTransport q1.dual q0.dual p1.dual p0.dual
          (dualHom f) (dualHom_isQuasiIso f hf)).symm := by
  apply LinearEquiv.ext
  intro x
  apply (twoTermDetTransport q1.dual q0.dual p1.dual p0.dual
    (dualHom f) (dualHom_isQuasiIso f hf)).injective
  have h := congrArg (fun e => e x)
    (integralDualDeterminant_naturality_with_sections p0 p1 q0 q1 f hf
      (chooseIntegralConeSection f hf)
      (chooseIntegralConeSection (dualHom f) (dualHom_isQuasiIso f hf)))
  simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using h

end LineNaturality

end ArithCoh.SerreLambda
