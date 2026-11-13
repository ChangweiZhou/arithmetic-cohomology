module

public import RequestProject.DRR.ComplexComparison.BaseChange

/-!
# Equality with the finite ordered-cone determinant map

The finite matrix is obtained by embedding every coordinate of the actual S6
ordered integral cone splitting. Mapping its determinant and retaining the
graded correction identifies its determinant-line equivalence with the actual
scalar extension of S6's integral transport. All equalities retain the scalar
and its phase, before taking any Hermitian norm.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open scoped TensorProduct
open ArithCoh.SerreLambda

namespace ArithCoh.DRR.ComplexComparison

variable {R K F : Type*} [CommRing R] [Field K] [Field F]
  [Algebra R K] [Algebra K F]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}
  (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
  (q0 : IntegralDeterminantData R K Q0) (q1 : IntegralDeterminantData R K Q1)

def extensionConeMatrix (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f)
    (s : IntegralConeSection f) : Matrix (Fin (q0.rank + p1.rank)) (Fin (q0.rank + p1.rank)) F :=
  ((finProdBasis q0.basis p1.basis).toMatrix (fun i =>
    genericProdEquiv (K := K) (orderedIntegralConeSplit f hf s)
      (((finProdBasis p0.basis q1.basis).reindex
        (finCongr (coneRankEquality p0 p1 q0 q1 f hf s))) i))).map (algebraMap K F)

theorem extensionConeMatrix_det (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    (extensionConeMatrix (F := F) p0 p1 q0 q1 f hf s).det =
      algebraMap K F (integralConeScalar p0 p1 q0 q1 f hf s) := by
  unfold extensionConeMatrix integralConeScalar determinantScalar
  rw [Module.Basis.det_apply, RingHom.map_det]
  rfl

theorem extensionConeMatrix_det_ne_zero (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    (extensionConeMatrix (F := F) p0 p1 q0 q1 f hf s).det ≠ 0 := by
  rw [extensionConeMatrix_det]
  exact (map_ne_zero (algebraMap K F)).mpr (integralConeScalar_ne_zero p0 p1 q0 q1 f hf s)

def finiteConeScalar (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f)
    (s : IntegralConeSection f) : F :=
  (-1 : F) ^ (p1.rank * (q1.rank + 1)) * (extensionConeMatrix p0 p1 q0 q1 f hf s).det

theorem finiteConeScalar_eq_embedding (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    finiteConeScalar (F := F) p0 p1 q0 q1 f hf s =
      algebraMap K F (normalizedConeScalar p0 p1 q0 q1 f hf s) := by
  simp only [finiteConeScalar, normalizedConeScalar, extensionConeMatrix_det,
    map_mul, map_pow, map_neg, map_one]

theorem finiteConeScalar_ne_zero (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    finiteConeScalar (F := F) p0 p1 q0 q1 f hf s ≠ 0 := by
  rw [finiteConeScalar_eq_embedding]
  exact (map_ne_zero (algebraMap K F)).mpr
    (normalizedConeScalar_ne_zero p0 p1 q0 q1 f hf s)

/-- The finite determinant-line equivalence, including the graded cone sign. -/
def finiteConeDetEquiv (f : ArithCoh.TwoTermHom dP dQ) (hf : ArithCoh.IsQuasiIso f)
    (s : IntegralConeSection f) : F ≃ₗ[F] F :=
  LinearEquiv.smulOfUnit (Units.mk0 (finiteConeScalar p0 p1 q0 q1 f hf s)
    (finiteConeScalar_ne_zero p0 p1 q0 q1 f hf s))

@[simp] theorem finiteConeDetEquiv_apply (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) (z : F) :
    finiteConeDetEquiv p0 p1 q0 q1 f hf s z = finiteConeScalar p0 p1 q0 q1 f hf s * z := rfl

theorem finiteConeDetEquiv_section_independent (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s t : IntegralConeSection f) :
    finiteConeDetEquiv (F := F) p0 p1 q0 q1 f hf s =
      finiteConeDetEquiv p0 p1 q0 q1 f hf t := by
  apply LinearEquiv.ext
  intro z
  simp only [finiteConeDetEquiv_apply, finiteConeScalar_eq_embedding, normalizedConeScalar,
    integralConeScalar_section_independent p0 p1 q0 q1 f hf s t]

/-- Identity normalization retains the graded sign until its evenness is proved. -/
theorem finiteConeDetEquiv_id (s : IntegralConeSection (ArithCoh.TwoTermHom.id dP)) :
    finiteConeDetEquiv (F := F) p0 p1 p0 p1 (ArithCoh.TwoTermHom.id dP)
      (ArithCoh.isQuasiIso_id dP) s = LinearEquiv.refl F F := by
  apply LinearEquiv.ext
  intro z
  rw [finiteConeDetEquiv_apply, finiteConeScalar_eq_embedding, normalizedConeScalar,
    integralConeScalar_id]
  have hs : (-1 : K) ^ (p1.rank * (p1.rank + 1)) = 1 :=
    (Nat.even_mul_succ_self p1.rank).neg_one_pow
  rw [hs, one_mul, map_one, one_mul]
  rfl

theorem finiteConeDetEquiv_homotopy {f g : ArithCoh.TwoTermHom dP dQ}
    (H : ArithCoh.TwoTermHomotopy f g) (hf : ArithCoh.IsQuasiIso f) (hg : ArithCoh.IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g) :
    finiteConeDetEquiv (F := F) p0 p1 q0 q1 f hf s =
      finiteConeDetEquiv p0 p1 q0 q1 g hg t := by
  apply LinearEquiv.ext
  intro z
  simp only [finiteConeDetEquiv_apply, finiteConeScalar_eq_embedding, normalizedConeScalar,
    integralConeScalar_homotopy p0 p1 q0 q1 H hf hg s t]

/-- Composition is equality of actual finite determinant-line equivalences. -/
theorem finiteConeDetEquiv_comp {S0 S1 : Type*}
    [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
    {dS : S0 →ₗ[R] S1}
    (s0 : IntegralDeterminantData R K S0) (s1 : IntegralDeterminantData R K S1)
    (f : ArithCoh.TwoTermHom dP dQ) (g : ArithCoh.TwoTermHom dQ dS)
    (hf : ArithCoh.IsQuasiIso f) (hg : ArithCoh.IsQuasiIso g)
    (s : IntegralConeSection f) (t : IntegralConeSection g)
    (u : IntegralConeSection (g.comp f)) :
    finiteConeDetEquiv (F := F) p0 p1 s0 s1 (g.comp f) (hg.comp hf) u =
      (finiteConeDetEquiv p0 p1 q0 q1 f hf s).trans
        (finiteConeDetEquiv q0 q1 s0 s1 g hg t) := by
  apply LinearEquiv.ext
  intro z
  simp only [LinearEquiv.trans_apply, finiteConeDetEquiv_apply,
    finiteConeScalar_eq_embedding, normalizedConeScalar]
  rw [integralConeScalar_normalized_comp p0 p1 q0 q1 s0 s1 f g hf hg s t u,
    map_mul, mul_assoc]

variable [Algebra R F] [IsScalarTower R K F] [FaithfulSMul R K]

/-- The first shared comparison: equality of actual determinant-line maps. -/
theorem integral_transport_eq_finite_cone (f : ArithCoh.TwoTermHom dP dQ)
    (hf : ArithCoh.IsQuasiIso f) (s : IntegralConeSection f) :
    (((extensionCoordinateIso (F := F) p0.lattice p1.lattice).symm.trans
        ((integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf s).baseChange R F _ _)).trans
      (extensionCoordinateIso q0.lattice q1.lattice)) =
      finiteConeDetEquiv p0 p1 q0 q1 f hf s := by
  have h := extension_transport_equiv (F := F) p0 p1 q0 q1 f hf s
  apply LinearEquiv.ext
  intro z
  have hz := congrArg (fun e => e z) h
  change _ = algebraMap K F (normalizedConeScalar p0 p1 q0 q1 f hf s) * z at hz
  rw [finiteConeDetEquiv_apply, finiteConeScalar_eq_embedding]
  exact hz

end ArithCoh.DRR.ComplexComparison
