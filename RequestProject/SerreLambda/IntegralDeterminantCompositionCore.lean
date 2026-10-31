module

public import RequestProject.SerreLambda.IntegralConeCompositionCore
public import RequestProject.SerreLambda.IntegralConeTransportCore
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin

/-! Exact original graded composition law for actual integral determinant transports. -/

@[expose] public section
noncomputable section
namespace ArithCoh.SerreLambda
open DRR
open scoped TensorProduct

section ConeCompositionScalars

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
  (s0 : IntegralDeterminantData R K S0) (s1 : IntegralDeterminantData R K S1)

include q0 in
/-- Rank equality for the stabilized comparison follows from the two actual
integral cone equivalences. -/
theorem compositionRankEquality
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    (p0.rank + q1.rank) + s1.rank = (s0.rank + p1.rank) + q1.rank := by
  have h₁ := coneRankEquality p0 p1 q0 q1 f hf s
  have h₂ := coneRankEquality q0 q1 s0 s1 g hg t
  omega

/-- The sequential splitting retains both block-exchange signs, as well as
the actual coordinate scalars of the two integral splittings. -/
theorem sequentialConeSplit_scalar
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    determinantScalar
      ((finProdBasis (finProdBasis p0.basis q1.basis) s1.basis).reindex
        (finCongr (compositionRankEquality p0 p1 q0 q1 s0 s1 f g hf hg s t)))
      (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
      (genericTripleEquiv (K := K) (sequentialConeSplit f g hf hg s t)) =
      (-1 : K) ^ (q1.rank * p1.rank) * integralConeScalar q0 q1 s0 s1 g hg t *
        (-1 : K) ^ (p1.rank * s1.rank) * integralConeScalar p0 p1 q0 q1 f hf s := by
  simp only [sequentialConeSplit, genericTripleEquiv_trans,
    genericTripleEquiv_prodCongr, genericTripleEquiv_lastTwoSwap, baseChangeEquiv_refl]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis p0.basis q1.basis) s1.basis)
    (finProdBasis (finProdBasis q0.basis p1.basis) s1.basis)
    (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
    (congrArg (· + s1.rank) (coneRankEquality p0 p1 q0 q1 f hf s))
    (by have h := coneRankEquality q0 q1 s0 s1 g hg t; omega)]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis q0.basis p1.basis) s1.basis)
    (finProdBasis (finProdBasis q0.basis s1.basis) p1.basis)
    (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
    (Nat.add_right_comm q0.rank p1.rank s1.rank)
    (by have h := coneRankEquality q0 q1 s0 s1 g hg t; omega)]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis q0.basis s1.basis) p1.basis)
    (finProdBasis (finProdBasis s0.basis q1.basis) p1.basis)
    (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
    (congrArg (· + p1.rank) (coneRankEquality q0 q1 s0 s1 g hg t))
    (Nat.add_right_comm s0.rank q1.rank p1.rank)]
  rw [determinantScalar_fin_prod
      (finProdBasis p0.basis q1.basis) s1.basis
      (finProdBasis q0.basis p1.basis) s1.basis
      (coneRankEquality p0 p1 q0 q1 f hf s) rfl,
    determinantScalar_fin_prod
      (finProdBasis q0.basis s1.basis) p1.basis
      (finProdBasis s0.basis q1.basis) p1.basis
      (coneRankEquality q0 q1 s0 s1 g hg t) rfl,
    determinantScalar_fin_lastTwoSwap, determinantScalar_fin_lastTwoSwap]
  simp only [finCongr_refl, Module.Basis.reindex_refl, determinantScalar_refl, mul_one]
  rfl

/-- The composite side of the stabilized identity has precisely the sign of
minus the identity on the canceled middle factor. -/
theorem stabilizedCompositeConeSplit_scalar
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    determinantScalar
      ((finProdBasis (finProdBasis p0.basis q1.basis) s1.basis).reindex
        (finCongr (compositionRankEquality p0 p1 q0 q1 s0 s1 f g hf hg s t)))
      (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
      (genericTripleEquiv (K := K)
        (lastTwoSwap.trans
          ((orderedIntegralConeSplit (g.comp f) (hg.comp hf)
            (compositeConeSection f g s t)).prodCongr (LinearEquiv.neg R)))) =
      integralConeScalar p0 p1 s0 s1 (g.comp f) (hg.comp hf)
        (compositeConeSection f g s t) * (-1 : K) ^ q1.rank *
          (-1 : K) ^ (q1.rank * s1.rank) := by
  simp only [genericTripleEquiv_trans, genericTripleEquiv_prodCongr,
    genericTripleEquiv_lastTwoSwap, baseChangeEquiv_neg]
  rw [determinantScalar_fin_trans
    (finProdBasis (finProdBasis p0.basis q1.basis) s1.basis)
    (finProdBasis (finProdBasis p0.basis s1.basis) q1.basis)
    (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
    (Nat.add_right_comm p0.rank q1.rank s1.rank)
    (congrArg (· + q1.rank)
      (coneRankEquality p0 p1 s0 s1 (g.comp f) (hg.comp hf) (compositeConeSection f g s t))),
    determinantScalar_fin_prod
      (finProdBasis p0.basis s1.basis) q1.basis
      (finProdBasis s0.basis p1.basis) q1.basis
      (coneRankEquality p0 p1 s0 s1 (g.comp f) (hg.comp hf) (compositeConeSection f g s t)) rfl,
    determinantScalar_fin_lastTwoSwap]
  simp only [finCongr_refl, Module.Basis.reindex_refl, determinantScalar_neg]
  rfl

/-- The input correction is the base change of an integral upper shear. -/
theorem compositionInputShear_scalar
    (g : TwoTermHom dQ dS) (t : IntegralConeSection g) :
    determinantScalar (finProdBasis (finProdBasis p0.basis q1.basis) s1.basis)
      (finProdBasis (finProdBasis p0.basis q1.basis) s1.basis)
      (genericTripleEquiv (K := K) (compositionInputShear (P0 := P0) g t)) = 1 := by
  rw [compositionInputShear, genericTripleEquiv_upperShear, finProdBasis,
    determinantScalar_reindex, determinantScalar_upperShear]

/-- Both output corrections are integral shears, hence have scalar one. -/
theorem compositionOutputShear_scalar
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS) (s : IntegralConeSection f) :
    determinantScalar (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
      (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)
      (genericTripleEquiv (K := K) (compositionOutputShear f g s)) = 1 := by
  rw [compositionOutputShear, genericTripleEquiv_trans,
    genericTripleEquiv_lowerShear, genericTripleEquiv_upperShear,
    determinantScalar_trans _ (finProdBasis (finProdBasis s0.basis p1.basis) q1.basis)]
  simp only [finProdBasis, determinantScalar_reindex,
    determinantScalar_lowerShear, determinantScalar_upperShear, one_mul]

/-- The exact raw composition identity is obtained by taking determinants of
the retained integral stabilization, including its canceled negative factor. -/
theorem integralConeScalar_comp_signed
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    integralConeScalar p0 p1 s0 s1 (g.comp f) (hg.comp hf)
        (compositeConeSection f g s t) * (-1 : K) ^ (q1.rank * (s1.rank + 1)) =
      (integralConeScalar q0 q1 s0 s1 g hg t * integralConeScalar p0 p1 q0 q1 f hf s) *
        (-1 : K) ^ (p1.rank * (s1.rank + q1.rank)) := by
  let a := finProdBasis (finProdBasis p0.basis q1.basis) s1.basis
  let b := finProdBasis (finProdBasis s0.basis p1.basis) q1.basis
  let h := compositionRankEquality p0 p1 q0 q1 s0 s1 f g hf hg s t
  have he := congrArg
    (fun e => determinantScalar (a.reindex (finCongr h)) b (genericTripleEquiv (K := K) e))
    (sequentialConeSplit_stabilized f g hf hg s t)
  dsimp only at he
  rw [genericTripleEquiv_trans, genericTripleEquiv_trans,
    determinantScalar_fin_trans a b b h rfl,
    determinantScalar_fin_trans a a b rfl h] at he
  simp only [finCongr_refl, Module.Basis.reindex_refl] at he
  dsimp only [a, b, h] at he
  rw [compositionOutputShear_scalar, compositionInputShear_scalar, one_mul, mul_one,
    sequentialConeSplit_scalar p0 p1 q0 q1 s0 s1 f g hf hg s t,
    stabilizedCompositeConeSplit_scalar p0 p1 q0 q1 s0 s1 f g hf hg s t] at he
  simp only [Nat.mul_add, Nat.mul_one, pow_add]
  simpa only [Nat.mul_comm q1.rank p1.rank, mul_assoc, mul_comm, mul_left_comm] using he.symm

/-- The existing graded correction cancels exactly the signs in the genuine
integral stabilization. No new normalization scalar is chosen here. -/
theorem integralConeScalar_normalized_comp
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g)
    (u : IntegralConeSection (g.comp f)) :
    (-1 : K) ^ (p1.rank * (s1.rank + 1)) *
        integralConeScalar p0 p1 s0 s1 (g.comp f) (hg.comp hf) u =
      ((-1 : K) ^ (q1.rank * (s1.rank + 1)) * integralConeScalar q0 q1 s0 s1 g hg t) *
        ((-1 : K) ^ (p1.rank * (q1.rank + 1)) * integralConeScalar p0 p1 q0 q1 f hf s) := by
  rw [integralConeScalar_section_independent p0 p1 s0 s1 (g.comp f) (hg.comp hf)
    (compositeConeSection f g s t) u]
  have he := integralConeScalar_comp_signed p0 p1 q0 q1 s0 s1 f g hf hg s t
  have hparity : (-1 : K) ^ (p1.rank * (s1.rank + 1)) *
      (-1 : K) ^ (p1.rank * (s1.rank + q1.rank)) =
        (-1 : K) ^ (p1.rank * (q1.rank + 1)) := by
    rw [← pow_add]
    have hn : p1.rank * (s1.rank + 1) + p1.rank * (s1.rank + q1.rank) =
        p1.rank * (q1.rank + 1) + 2 * (p1.rank * s1.rank) := by ring
    rw [hn, pow_add, pow_mul (-1 : K) 2 (p1.rank * s1.rank)]
    simp
  have hsquare : (-1 : K) ^ (q1.rank * (s1.rank + 1)) *
      (-1 : K) ^ (q1.rank * (s1.rank + 1)) = 1 := by
    rw [← mul_pow]
    simp
  apply mul_right_cancel₀ (pow_ne_zero (q1.rank * (s1.rank + 1)) (neg_ne_zero.mpr one_ne_zero))
  calc
    _ = (-1 : K) ^ (p1.rank * (s1.rank + 1)) *
        (integralConeScalar p0 p1 s0 s1 (g.comp f) (hg.comp hf)
          (compositeConeSection f g s t) * (-1 : K) ^ (q1.rank * (s1.rank + 1))) := by ring
    _ = (integralConeScalar q0 q1 s0 s1 g hg t * integralConeScalar p0 p1 q0 q1 f hf s) *
        ((-1 : K) ^ (p1.rank * (s1.rank + 1)) *
          (-1 : K) ^ (p1.rank * (s1.rank + q1.rank))) := by rw [he]; ring
    _ = _ := by
      rw [hparity]
      calc
        _ = ((-1 : K) ^ (q1.rank * (s1.rank + 1)) *
            (-1 : K) ^ (q1.rank * (s1.rank + 1))) *
            (integralConeScalar q0 q1 s0 s1 g hg t * integralConeScalar p0 p1 q0 q1 f hf s *
              (-1 : K) ^ (p1.rank * (q1.rank + 1))) := by rw [hsquare, one_mul]
        _ = _ := by ring

end ConeCompositionScalars

section ScalarComposition

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]

/-- Once the coordinate scalars have been computed, their composition is an
actual equality of the tensor determinant-line maps. This lemma retains all
integral lattice relations and does not pass to isomorphism classes. -/
theorem lambdaTransportFromScalar_trans
    (I0 I1 J0 J1 L0 L1 : (Submodule R K)ˣ)
    (c d : K) (hc : c ≠ 0) (hd : d ≠ 0)
    (hIJ : (J0 : Submodule R K) * I1 =
      Submodule.span R {c} * ((I0 : Submodule R K) * J1))
    (hJL : (L0 : Submodule R K) * J1 =
      Submodule.span R {d} * ((J0 : Submodule R K) * L1))
    (hIL : (L0 : Submodule R K) * I1 =
      Submodule.span R {d * c} * ((I0 : Submodule R K) * L1)) :
    lambdaTransportFromScalar I0 I1 L0 L1 (d * c) (mul_ne_zero hd hc) hIL =
      (lambdaTransportFromScalar I0 I1 J0 J1 c hc hIJ).trans
        (lambdaTransportFromScalar J0 J1 L0 L1 d hd hJL) := by
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv L0 L1).injective
  apply Subtype.ext
  change (lambdaLatticeEquiv L0 L1
    (lambdaTransportFromScalar I0 I1 L0 L1 (d * c) (mul_ne_zero hd hc) hIL x) : K) =
    (lambdaLatticeEquiv L0 L1
      (lambdaTransportFromScalar J0 J1 L0 L1 d hd hJL
        (lambdaTransportFromScalar I0 I1 J0 J1 c hc hIJ x)) : K)
  rw [lambdaTransportFromScalar_coordinate, lambdaTransportFromScalar_coordinate,
    lambdaTransportFromScalar_coordinate, mul_assoc]

end ScalarComposition
section NormalizedCoordinates

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The normalized transport acts in the retained lattice coordinates by the
actual cone scalar with the explicit graded correction. -/
theorem integralTwoTermDeterminantTransport_coordinate
    (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
    (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f)
    (x : LambdaLine p0.lattice p1.lattice) :
    (lambdaLatticeEquiv q0.lattice q1.lattice
      (integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s x) : K) =
      ((-1 : K) ^ (p1.rank * (q1.rank + 1)) *
        integralConeScalar p0 p1 q0 q1 f hf s) *
          (lambdaLatticeEquiv p0.lattice p1.lattice x : K) := by
  change (lambdaLatticeEquiv q0.lattice q1.lattice
    (((-1 : R) ^ (p1.rank * (q1.rank + 1))) •
      (lambdaTransportFromScalar p0.lattice p1.lattice q0.lattice q1.lattice
        (integralConeScalar p0 p1 q0 q1 f hf s) _ _ x)) : K) = _
  rw [map_smul]
  change (((-1 : R) ^ (p1.rank * (q1.rank + 1))) •
    (lambdaLatticeEquiv q0.lattice q1.lattice
      (lambdaTransportFromScalar p0.lattice p1.lattice q0.lattice q1.lattice
        (integralConeScalar p0 p1 q0 q1 f hf s) _ _ x) : K)) = _
  rw [Algebra.smul_def, map_pow, map_neg, map_one,
    lambdaTransportFromScalar_coordinate, mul_assoc]

end NormalizedCoordinates
section TransportComposition

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]
  {P0 P1 Q0 Q1 S0 S1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1} {dS : S0 →ₗ[R] S1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)
  (s0 : IntegralDeterminantData R K S0) (s1 : IntegralDeterminantData R K S1)

/-- Genuine quasi-isomorphisms compose as actual normalized integral maps of
tensor determinant lines, independently of all three integral sections. -/
theorem integralTwoTermDeterminantTransport_comp
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g)
    (u : IntegralConeSection (g.comp f)) :
    integralTwoTermDeterminantTransport p0 p1 s0 s1 (g.comp f) (hg.comp hf) u =
      (integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).trans
        (integralTwoTermDeterminantTransport q0 q1 s0 s1 g hg t) := by
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv s0.lattice s1.lattice).injective
  apply Subtype.ext
  change (lambdaLatticeEquiv s0.lattice s1.lattice
    (integralTwoTermDeterminantTransport p0 p1 s0 s1 (g.comp f) (hg.comp hf) u x) : K) =
    (lambdaLatticeEquiv s0.lattice s1.lattice
      (integralTwoTermDeterminantTransport q0 q1 s0 s1 g hg t
        (integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s x)) : K)
  rw [integralTwoTermDeterminantTransport_coordinate,
    integralTwoTermDeterminantTransport_coordinate,
    integralTwoTermDeterminantTransport_coordinate,
    integralConeScalar_normalized_comp p0 p1 q0 q1 s0 s1 f g hf hg s t u, mul_assoc]

/-- Section-free projective transport is functorial on actual quasi-isomorphisms. -/
theorem twoTermDetTransport_comp [Module.Projective R Q1] [Module.Projective R S1]
    (f : TwoTermHom dP dQ) (g : TwoTermHom dQ dS)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) :
    twoTermDetTransport p0 p1 s0 s1 (g.comp f) (hg.comp hf) =
      (twoTermDetTransport p0 p1 q0 q1 f hf).trans
        (twoTermDetTransport q0 q1 s0 s1 g hg) :=
  integralTwoTermDeterminantTransport_comp p0 p1 q0 q1 s0 s1 f g hf hg
    (chooseIntegralConeSection f hf) (chooseIntegralConeSection g hg)
    (chooseIntegralConeSection (g.comp f) (hg.comp hf))

/-- The chosen integral splitting does not affect identity normalization. -/
theorem twoTermDetTransport_id [Module.Projective R P1] (d : P0 →ₗ[R] P1) :
    twoTermDetTransport p0 p1 p0 p1 (TwoTermHom.id d) (isQuasiIso_id d) =
      LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice) :=
  integralTwoTermDeterminantTransport_id p0 p1 d _

/-- Homotopic comparison maps give equal section-free integral line maps. -/
theorem twoTermDetTransport_homotopy [Module.Projective R Q1]
    {f g : TwoTermHom dP dQ} (H : TwoTermHomotopy f g)
    (hf : IsQuasiIso f) (hg : IsQuasiIso g) :
    twoTermDetTransport p0 p1 q0 q1 g hg = twoTermDetTransport p0 p1 q0 q1 f hf :=
  integralTwoTermDeterminantTransport_homotopy p0 p1 q0 q1 H hf hg _ _

end TransportComposition
end ArithCoh.SerreLambda
