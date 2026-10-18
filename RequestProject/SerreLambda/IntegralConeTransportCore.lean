module

public import RequestProject.SerreLambda.IntegralConeSplittingCore
public import Mathlib.LinearAlgebra.Basis.Fin

/-! Exact original normalized determinant transport of genuine integral two-term quasi-isomorphisms. -/

@[expose] public section
noncomputable section
open scoped TensorProduct
namespace ArithCoh.SerreLambda
open DRR

section ConeTransport

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

variable (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

/-- The cone rank equality is deduced from the actual splitting. It is only
used to identify the two ordered `Fin` index types. -/
theorem coneRankEquality (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : p0.rank + q1.rank = q0.rank + p1.rank := by
  let e := genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s)
  have h := Fintype.card_congr ((finProdBasis p0.basis q1.basis).indexEquiv
    ((finProdBasis q0.basis p1.basis).map e.symm))
  simpa using h

/-- The coordinate determinant of the actual integral cone splitting, after
base change and ordered concatenation of the explicitly supplied bases. -/
def integralConeScalar (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : K :=
  determinantScalar
    ((finProdBasis p0.basis q1.basis).reindex
      (finCongr (coneRankEquality p0 p1 q0 q1 f hf s)))
    (finProdBasis q0.basis p1.basis)
    (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s))

/-- The accepted normalized determinant-lattice equivalence, applied directly
to the retained generic fibre of the actual integral cone splitting. -/
def integralConeDeterminantEquiv (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) :
    detIdeal ((finProdBasis p0.basis q1.basis).reindex
      (finCongr (coneRankEquality p0 p1 q0 q1 f hf s)))
      ((canLattice R K P0).prod (canLattice R K Q1)) ≃ₗ[R]
    detIdeal (finProdBasis q0.basis p1.basis)
      ((canLattice R K Q0).prod (canLattice R K P1)) :=
  integralDeterminantEquiv _ _
    (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s)) _ _
    (genericProdEquiv_lattices (orderedIntegralConeSplit f hf s))

@[simp] theorem integralConeDeterminantEquiv_apply
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s : IntegralConeSection f)
    (x : detIdeal ((finProdBasis p0.basis q1.basis).reindex
      (finCongr (coneRankEquality p0 p1 q0 q1 f hf s)))
      ((canLattice R K P0).prod (canLattice R K Q1))) :
    (integralConeDeterminantEquiv p0 p1 q0 q1 f hf s x : K) =
      integralConeScalar p0 p1 q0 q1 f hf s * x := rfl

theorem integralConeScalar_ne_zero (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : integralConeScalar p0 p1 q0 q1 f hf s ≠ 0 :=
  determinantScalar_ne_zero _ _ _

/-- A change of integral section contributes exactly a determinant-one shear. -/
theorem integralConeScalar_section_independent (f : TwoTermHom dP dQ)
    (hf : IsQuasiIso f) (s t : IntegralConeSection f) :
    integralConeScalar p0 p1 q0 q1 f hf t = integralConeScalar p0 p1 q0 q1 f hf s := by
  let b := (finProdBasis p0.basis q1.basis).reindex
    (finCongr (coneRankEquality p0 p1 q0 q1 f hf s))
  change determinantScalar b (finProdBasis q0.basis p1.basis)
      (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf t)) =
    determinantScalar b (finProdBasis q0.basis p1.basis)
      (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s))
  rw [orderedIntegralConeSplit_change f hf s t, genericProdEquiv_trans,
    genericProdEquiv_upperShear, determinantScalar_trans b b]
  have hs : determinantScalar b b
      (upperShear ((integralConeSectionChange f hf s t).baseChange K)) = 1 := by
    rw [determinantScalar_reindex, finProdBasis, determinantScalar_reindex,
      determinantScalar_upperShear]
  rw [hs, mul_one]

/-- The exact determinant-lattice relation, including the computed scalar. -/
theorem integralConeScalar_lattices (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) :
    (q0.lattice : Submodule R K) * p1.lattice =
      Submodule.span R {integralConeScalar p0 p1 q0 q1 f hf s} *
        ((p0.lattice : Submodule R K) * q1.lattice) := by
  let b := (finProdBasis p0.basis q1.basis).reindex
    (finCongr (coneRankEquality p0 p1 q0 q1 f hf s))
  let b' := finProdBasis q0.basis p1.basis
  let e := genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s)
  have h := detIdeal_map_normalized b b' e
    ((canLattice R K P0).prod (canLattice R K Q1))
  rw [genericProdEquiv_lattices] at h
  simpa only [b, b', finProdBasis, detIdeal_reindex, detIdeal_prod,
    ← p0.lattice_eq, ← p1.lattice_eq, ← q0.lattice_eq, ← q1.lattice_eq] using h

/-- In ordered coordinates the identity cone is a lower triangular shear. -/
theorem genericOrderedCone_id (d : P0 →ₗ[R] P1) :
    genericProdEquiv (K := K) (orderedIntegralConeSplit (TwoTermHom.id d)
      (isQuasiIso_id d) (identityConeSection d)) = lowerShear (-(d.baseChange K)) := by
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.prod_ext
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k p
    simpa [lowerShear_apply, TensorProduct.tmul_neg] using genericProdEquiv_tmul (K := K)
      (orderedIntegralConeSplit (TwoTermHom.id d) (isQuasiIso_id d) (identityConeSection d))
      k p (0 : P1)
  · apply TensorProduct.AlgebraTensorModule.ext
    intro k q
    simpa [lowerShear_apply, TensorProduct.tmul_neg] using genericProdEquiv_tmul (K := K)
      (orderedIntegralConeSplit (TwoTermHom.id d) (isQuasiIso_id d) (identityConeSection d))
      k (0 : P0) q

theorem integralConeScalar_id (d : P0 →ₗ[R] P1)
    (s : IntegralConeSection (TwoTermHom.id d)) :
    integralConeScalar p0 p1 p0 p1 (TwoTermHom.id d) (isQuasiIso_id d) s = 1 := by
  rw [integralConeScalar_section_independent p0 p1 p0 p1
    (TwoTermHom.id d) (isQuasiIso_id d) (identityConeSection d) s]
  change determinantScalar ((finProdBasis p0.basis p1.basis).reindex (Equiv.refl _))
    (finProdBasis p0.basis p1.basis)
    (genericProdEquiv (K := K) (orderedIntegralConeSplit (TwoTermHom.id d)
      (isQuasiIso_id d) (identityConeSection d))) = 1
  rw [Module.Basis.reindex_refl, genericOrderedCone_id, finProdBasis,
    determinantScalar_reindex, determinantScalar_lowerShear]

/-- The full chain homotopy, rather than just equality of cohomology maps,
supplies the determinant-one middle-cone shear. -/
theorem integralConeScalar_homotopy {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    integralConeScalar p0 p1 q0 q1 g hg t = integralConeScalar p0 p1 q0 q1 f hf s := by
  rw [integralConeScalar_section_independent p0 p1 q0 q1 g hg (homotopyConeSection H s) t]
  let b := (finProdBasis p0.basis q1.basis).reindex
    (finCongr (coneRankEquality p0 p1 q0 q1 f hf s))
  let b' := finProdBasis q0.basis p1.basis
  change determinantScalar b b'
      (genericProdEquiv (K := K) (orderedIntegralConeSplit g hg (homotopyConeSection H s))) =
    determinantScalar b b'
      (genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s))
  rw [orderedIntegralConeSplit_homotopy H hf hg s, genericProdEquiv_trans,
    genericProdEquiv_upperShear, determinantScalar_trans b b' b']
  have hs : determinantScalar b' b' (upperShear (H.h.baseChange K)) = 1 := by
    dsimp only [b', finProdBasis]
    rw [determinantScalar_reindex, determinantScalar_upperShear]
  rw [hs, one_mul]

variable [FaithfulSMul R K]

/-- The normalized integral determinant-line transport of an actual
quasi-isomorphism, for a supplied integral section. All maps act on the tensor
of actual determinant lattices and their dual modules. -/
def integralTwoTermDeterminantTransport (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  (lambdaTransportFromScalar p0.lattice p1.lattice q0.lattice q1.lattice
    (integralConeScalar p0 p1 q0 q1 f hf s)
    (integralConeScalar_ne_zero p0 p1 q0 q1 f hf s)
    (integralConeScalar_lattices p0 p1 q0 q1 f hf s)).trans
      (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ (p1.rank * (q1.rank + 1))))

/-- Equality of the actual integral linear equivalences, not equality of
Picard classes. -/
theorem integralTwoTermDeterminantTransport_section_independent
    (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) (s t : IntegralConeSection f) :
    integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf t =
      integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s := by
  unfold integralTwoTermDeterminantTransport
  congr 1
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv q0.lattice q1.lattice).injective
  apply Subtype.ext
  simp only [lambdaTransportFromScalar_coordinate,
    integralConeScalar_section_independent p0 p1 q0 q1 f hf s t]

/-- Identity normalization is proved for every differential and every
integral section, including nonzero and contractible differentials. -/
theorem integralTwoTermDeterminantTransport_id (d : P0 →ₗ[R] P1)
    (s : IntegralConeSection (TwoTermHom.id d)) :
    integralTwoTermDeterminantTransport p0 p1 p0 p1 (TwoTermHom.id d)
      (isQuasiIso_id d) s = LinearEquiv.refl R (LambdaLine p0.lattice p1.lattice) := by
  unfold integralTwoTermDeterminantTransport
  have hsign : (-1 : Rˣ) ^ (p1.rank * (p1.rank + 1)) = 1 :=
    (Nat.even_mul_succ_self p1.rank).neg_one_pow
  rw [hsign]
  apply LinearEquiv.ext
  intro x
  change (1 : Rˣ) • (lambdaTransportFromScalar p0.lattice p1.lattice p0.lattice p1.lattice
    (integralConeScalar p0 p1 p0 p1 (TwoTermHom.id d) (isQuasiIso_id d) s) _ _ x) = x
  rw [one_smul]
  apply (lambdaLatticeEquiv p0.lattice p1.lattice).injective
  apply Subtype.ext
  rw [lambdaTransportFromScalar_coordinate, integralConeScalar_id, one_mul]

/-- Homotopic genuine quasi-isomorphisms induce equal normalized integral
determinant-line equivalences, independently of both integral sections. -/
theorem integralTwoTermDeterminantTransport_homotopy {f g : TwoTermHom dP dQ}
    (H : TwoTermHomotopy f g) (hf : IsQuasiIso f) (hg : IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    integralTwoTermDeterminantTransport p0 p1 q0 q1 g hg t =
      integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s := by
  unfold integralTwoTermDeterminantTransport
  congr 1
  apply LinearEquiv.ext
  intro x
  apply (lambdaLatticeEquiv q0.lattice q1.lattice).injective
  apply Subtype.ext
  simp only [lambdaTransportFromScalar_coordinate,
    integralConeScalar_homotopy p0 p1 q0 q1 H hf hg s t]

/-- The section-free map chooses only an integral projective splitting.
The preceding theorem proves that its value is independent of that choice. -/
def twoTermDetTransport (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    [Module.Projective R Q1] :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf (chooseIntegralConeSection f hf)

end ConeTransport

end ArithCoh.SerreLambda
