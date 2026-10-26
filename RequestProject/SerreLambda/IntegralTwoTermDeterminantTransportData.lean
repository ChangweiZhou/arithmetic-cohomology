module

public import RequestProject.SerreLambda.IntegralDeterminantLineMaps
public import RequestProject.SerreLambda.IntegralDeterminantAlgebraCore
public import RequestProject.Arith.TwoTermQuasiIsoCore
public import RequestProject.DRR.TwoTermConeData
public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.Algebra.Module.PUnit

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
Current endpoint data owner. All selected mathematical declarations are original.
The documentation referring to section independence describes the preserved full
continuation, which is uncompiled and not imported by this data owner.

# Integral cone splittings and normalized determinant transport

The cone equivalence below is constructed over `R`, from an actual two-term
quasi-isomorphism. Its generic fibre is taken only after the integral splitting
has been retained. No scalar is extracted from a Picard-class equality.

We order the middle cone term as `Q⁰ × P¹`. With this order the graded correction
is `(-1)^(rank P¹ * (rank Q¹ + 1))`. For the identity this exponent is even and
the ordered cone equivalence is a determinant-one shear.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.SerreLambda

open DRR

section IntegralCone

variable {R : Type*} [CommRing R]
  {P0 P1 Q0 Q1 : Type*}
  [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [AddCommGroup Q0] [Module R Q0] [AddCommGroup Q1] [Module R Q1]
  {dP : P0 →ₗ[R] P1} {dQ : Q0 →ₗ[R] Q1}

/-- The elementwise cone criterion follows from the actual maps on both
cohomology modules. In particular, no rank-only quasi-isomorphism is used. -/
theorem coneCriterion (f : TwoTermHom dP dQ) (hf : IsQuasiIso f) :
    IsTwoTermQuasiIso dP dQ f.f0 f.f1 where
  comm p := (f.comm_apply p).symm
  inj0 p hp hfp := by
    have h : f.H0map ⟨p, hp⟩ = 0 := Subtype.ext hfp
    exact congrArg Subtype.val (hf.1.1 (h.trans (map_zero f.H0map).symm))
  surj0 q hq := by
    obtain ⟨p, hp⟩ := hf.1.2 ⟨q, hq⟩
    exact ⟨p, p.2, congrArg Subtype.val hp⟩
  inj1 x hx := by
    have h : f.H1map (Submodule.Quotient.mk x) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range dQ)).mpr hx
    exact (Submodule.Quotient.mk_eq_zero (LinearMap.range dP)).mp
      (hf.2.1 (h.trans (map_zero f.H1map).symm))
  surj1 z := by
    obtain ⟨x, hx⟩ := hf.2.2 (Submodule.Quotient.mk z)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨x, ?_⟩
    have h : f.f1 x - z ∈ LinearMap.range dQ := (Submodule.Quotient.eq (LinearMap.range dQ)).mp hx
    simpa only [neg_sub] using (LinearMap.range dQ).neg_mem h

/-- An actual integral section of the cone quotient. -/
abbrev IntegralConeSection (f : TwoTermHom dP dQ) :=
  { s : Q1 →ₗ[R] P1 × Q0 // coneOut dQ f.f1 ∘ₗ s = LinearMap.id }

/-- Projectivity produces the section over `R`, before taking generic fibres. -/
def chooseIntegralConeSection (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    [Module.Projective R Q1] : IntegralConeSection f :=
  ⟨Classical.choose (Module.projective_lifting_property
      (coneOut dQ f.f1) LinearMap.id (coneOut_surjective (coneCriterion f hf))),
    Classical.choose_spec (Module.projective_lifting_property
      (coneOut dQ f.f1) LinearMap.id (coneOut_surjective (coneCriterion f hf)))⟩

/-- The integral inverse cone split, retained as a map rather than discarded
after passing to an equality of Picard classes. -/
def integralConeSplit (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : (P0 × Q1) ≃ₗ[R] P1 × Q0 :=
  (((cone_exact (coneCriterion f hf)).splitSurjectiveEquiv
    (coneIn_injective (coneCriterion f hf))) s).1.symm

@[simp] theorem integralConeSplit_apply (f : TwoTermHom dP dQ)
    (hf : IsQuasiIso f) (s : IntegralConeSection f) (p : P0) (q : Q1) :
    integralConeSplit f hf s (p, q) = coneIn dP f.f0 p + s.1 q := rfl

/-- The middle cone term ordered with the target degree zero first. -/
def orderedIntegralConeSplit (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : (P0 × Q1) ≃ₗ[R] Q0 × P1 :=
  (integralConeSplit f hf s).trans (LinearEquiv.prodComm R P1 Q0)

end IntegralCone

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

theorem integralConeScalar_ne_zero (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    (s : IntegralConeSection f) : integralConeScalar p0 p1 q0 q1 f hf s ≠ 0 :=
  determinantScalar_ne_zero _ _ _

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

/-- The section-free map chooses only an integral projective splitting.
The preceding theorem proves that its value is independent of that choice. -/
def twoTermDetTransport (f : TwoTermHom dP dQ) (hf : IsQuasiIso f)
    [Module.Projective R Q1] :
    LambdaLine p0.lattice p1.lattice ≃ₗ[R] LambdaLine q0.lattice q1.lattice :=
  integralTwoTermDeterminantTransport p0 p1 q0 q1 f hf (chooseIntegralConeSection f hf)

end ConeTransport

end ArithCoh.SerreLambda
