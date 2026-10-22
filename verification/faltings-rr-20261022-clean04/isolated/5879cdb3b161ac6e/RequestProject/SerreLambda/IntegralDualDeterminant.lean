module

public import RequestProject.SerreLambda.IntegralTwoTermDeterminantTransport
public import RequestProject.DRR.ReversedDual
public import RequestProject.DRR.SteinitzDual
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Integral determinant lines of the reversed ordinary dual

The fraction-field dual is identified with the generic fibre of the actual
finite projective `R`-dual by extending forms. The dual-basis reconstruction
identity proves that these extended forms span. The determinant-ideal duality
identity then identifies the literal dual determinant lattice with the inverse
lattice, before passing to any Picard quotient.

The raw map of tensor determinant lines is tensor symmetry followed by
inverse-lattice evaluation and ordinary bidual evaluation. For the actual
negative-transpose complex `DRR.dualD`, the proposed determinant-compatible
map additionally uses `(-1)` to the generic rank of the actual differential.
The zero-differential and split contractible regressions below fix this
correction. Full naturality under arbitrary quasi-isomorphisms is a separate
obligation and is not claimed by this file.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.SerreLambda

open DRR

section ActualDual

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (M : Type*) [AddCommGroup M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- Extend an actual integral form to the generic fibre. -/
def integralDualChart : Module.Dual R M →ₗ[R] Module.Dual K (K ⊗[R] M) :=
  dualChart (TensorProduct.mk R K M 1) (TensorProduct.isBaseChange R M K)

omit [Module.Finite R M] [Module.Projective R M] in
@[simp] theorem integralDualChart_apply (f : Module.Dual R M) (x : M) :
    integralDualChart (K := K) M f (1 ⊗ₜ[R] x) = algebraMap R K (f x) :=
  dualChart_apply _ _ f x

/-- The generic fibre of the actual finite projective dual is the generic
vector-space dual. Its construction uses the integral dual family, including
for a nonfree projective module. -/
def integralDualBaseChange :
    (K ⊗[R] Module.Dual R M) ≃ₗ[K] Module.Dual K (K ⊗[R] M) :=
  (isBaseChange_of_chart (integralDualChart (K := K) M)
    (dualChart_injective _ _) (dualChart_span_eq_top _ _)).equiv

@[simp] theorem integralDualBaseChange_tmul (a : K) (f : Module.Dual R M) :
    integralDualBaseChange (R := R) (K := K) M (a ⊗ₜ[R] f) =
      a • integralDualChart (K := K) M f := by
  exact IsBaseChange.equiv_tmul _ a f

/-- This is an equality of the actual integral lattices in the generic dual. -/
theorem canLattice_map_integralDualBaseChange :
    (canLattice R K (Module.Dual R M)).map
      ((integralDualBaseChange (R := R) (K := K) M).toLinearMap.restrictScalars R) =
        LinearMap.range (integralDualChart (K := K) M) := by
  ext x
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    exact ⟨f, by simp⟩
  · rintro ⟨f, rfl⟩
    exact ⟨_, ⟨f, rfl⟩, by simp⟩

/-- The inverse chart carries extended integral forms back to the canonical
lattice of the actual integral dual. -/
theorem integralDualChart_map_symm :
    (LinearMap.range (integralDualChart (K := K) M)).map
      ((integralDualBaseChange (R := R) (K := K) M).symm.toLinearMap.restrictScalars R) =
        canLattice R K (Module.Dual R M) := by
  rw [← canLattice_map_integralDualBaseChange (R := R) (K := K) M, ← Submodule.map_comp]
  have h :
      ((integralDualBaseChange (R := R) (K := K) M).symm.toLinearMap.restrictScalars R).comp
        ((integralDualBaseChange (R := R) (K := K) M).toLinearMap.restrictScalars R) =
          LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact (integralDualBaseChange (R := R) (K := K) M).symm_apply_apply x
  rw [h, Submodule.map_id]

variable {M}

/-- The basis of the actual dual's generic fibre obtained from the dual basis
by the evaluation-normalized generic-fibre comparison. -/
def integralDualBasis {n : ℕ} (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    Module.Basis (Fin n) K (K ⊗[R] Module.Dual R M) :=
  b.dualBasis.map (integralDualBaseChange (R := R) (K := K) M).symm

/-- Evaluation against the original basis gives the Kronecker pairing. Thus
the generic-fibre dual basis has no unfixed scalar normalization. -/
@[simp] theorem integralDualBasis_evaluation {n : ℕ}
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) (i j : Fin n) :
    integralDualBaseChange (R := R) (K := K) M (integralDualBasis b i) (b j) =
      if i = j then 1 else 0 := by
  rw [integralDualBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    Module.Basis.dualBasis_apply_self]
  simp only [eq_comm]

/-- The determinant-ideal pairing identity for the actual canonical lattice
of the finite projective dual, without quotienting by principal ideals. -/
theorem integralDualBasis_detIdeal_mul {n : ℕ}
    (b : Module.Basis (Fin n) K (K ⊗[R] M)) :
    detIdeal (integralDualBasis b) (canLattice R K (Module.Dual R M)) *
      detIdeal b (canLattice R K M) = 1 := by
  classical
  have htransport :
      detIdeal (integralDualBasis b) (canLattice R K (Module.Dual R M)) =
        detIdeal b.dualBasis (LinearMap.range (integralDualChart (K := K) M)) := by
    rw [← integralDualChart_map_symm (K := K) M]
    exact detIdeal_map_basis b.dualBasis (integralDualBaseChange (R := R) (K := K) M).symm _
  rw [htransport]
  obtain ⟨m, x, f, h⟩ := exists_dual_family (R := R) M
  let j := TensorProduct.mk R K M 1
  have hV : IsBaseChange K j := TensorProduct.isBaseChange R M K
  apply detIdeal_dual_mul b (canLattice R K M)
    (LinearMap.range (integralDualChart (K := K) M))
    (x := fun k => j (x k)) (f := fun k => integralDualChart (K := K) M (f k))
  · rintro _ ⟨φ, rfl⟩ _ ⟨a, rfl⟩
    exact ⟨φ a, (integralDualChart_apply M φ a).symm⟩
  · intro k
    exact LinearMap.mem_range_self j (x k)
  · intro k
    exact LinearMap.mem_range_self _ (f k)
  · exact dualChart_reconstruction j hV x f h

/-- The inverse lattice is the determinant lattice of the actual integral
dual, with the transported dual basis. -/
def IntegralDeterminantData.dual (p : IntegralDeterminantData R K M) :
    IntegralDeterminantData R K (Module.Dual R M) where
  rank := p.rank
  basis := integralDualBasis p.basis
  lattice := p.lattice⁻¹
  lattice_eq := by
    have h : detIdeal (integralDualBasis p.basis)
        (canLattice R K (Module.Dual R M)) * (p.lattice : Submodule R K) = 1 := by
      rw [p.lattice_eq]
      exact integralDualBasis_detIdeal_mul p.basis
    calc
      ((p.lattice⁻¹ : (Submodule R K)ˣ) : Submodule R K) =
          1 * ((p.lattice⁻¹ : (Submodule R K)ˣ) : Submodule R K) := (one_mul _).symm
      _ = (detIdeal (integralDualBasis p.basis)
          (canLattice R K (Module.Dual R M)) * (p.lattice : Submodule R K)) *
            ((p.lattice⁻¹ : (Submodule R K)ˣ) : Submodule R K) := by rw [h]
      _ = detIdeal (integralDualBasis p.basis)
          (canLattice R K (Module.Dual R M)) := by
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]

@[simp] theorem IntegralDeterminantData.dual_lattice
    (p : IntegralDeterminantData R K M) : p.dual.lattice = p.lattice⁻¹ := rfl

/-- The dual determinant lattice is identified with the actual linear dual
of the determinant lattice by multiplication/evaluation. -/
def IntegralDeterminantData.dualEquiv (p : IntegralDeterminantData R K M) :
    p.dual.lattice ≃ₗ[R] Module.Dual R p.lattice :=
  inverseLatticeDual p.lattice

/-- The dual determinant comparison is exactly the canonical integral
multiplication pairing, with no unspecified unit factor. -/
@[simp] theorem IntegralDeterminantData.dualEquiv_evaluation
    (p : IntegralDeterminantData R K M) (y : ↥(p.dual.lattice : Submodule R K)) (x : ↥(p.lattice : Submodule R K)) :
    p.dualEquiv y x = Submodule.tensorInvEquiv p.lattice (x ⊗ₜ[R] y) := rfl

end ActualDual

section Reversal

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [FaithfulSMul R K]

/-- Ordinary bidual evaluation, expressed in the inverse-lattice coordinates
of the dual determinant. -/
def determinantBidualEvaluation (I : (Submodule R K)ˣ) :
    I ≃ₗ[R] Module.Dual R (I⁻¹ : (Submodule R K)ˣ) :=
  (Module.evalEquiv R I).trans (inverseLatticeDual I).dualMap

@[simp] theorem determinantBidualEvaluation_apply (I : (Submodule R K)ˣ)
    (x : ↥(I : Submodule R K)) (y : ↥((I⁻¹ : (Submodule R K)ˣ) : Submodule R K)) :
    determinantBidualEvaluation I x y = inverseLatticeDual I y x := rfl

/-- The ungraded reversal-dual map on tensor determinant lines: interchange
the two tensor factors, identify the first by dual evaluation, and evaluate
the second into its bidual. -/
def lambdaReversalDualRaw (I0 I1 : (Submodule R K)ˣ) :
    LambdaLine I0 I1 ≃ₗ[R] LambdaLine I1⁻¹ I0⁻¹ :=
  (TensorProduct.comm R I0 (Module.Dual R I1)).trans
    (TensorProduct.congr (inverseLatticeDual I1).symm (determinantBidualEvaluation I0))

/-- Pure tensors fix the precise normalization of the ungraded evaluation map. -/
@[simp] theorem lambdaReversalDualRaw_tmul (I0 I1 : (Submodule R K)ˣ)
    (x : ↥(I0 : Submodule R K)) (φ : Module.Dual R I1) :
    lambdaReversalDualRaw I0 I1 (x ⊗ₜ[R] φ) =
      (inverseLatticeDual I1).symm φ ⊗ₜ[R] determinantBidualEvaluation I0 x := by
  simp [lambdaReversalDualRaw]

end Reversal

section Complex

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {P0 P1 : Type*} [AddCommGroup P0] [Module R P0] [AddCommGroup P1] [Module R P1]
  [Module.Finite R P0] [Module.Projective R P0]
  [Module.Finite R P1] [Module.Projective R P1]

/-- The determinant line of the indicated two-term complex with its integral
determinant data. The differential fixes which complex the line belongs to. -/
abbrev IntegralLambdaLine (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (_d : P0 →ₗ[R] P1) :=
  LambdaLine p0.lattice p1.lattice

/-- The actual generic rank of the differential, rather than a sign supplied
as extra data. It counts the contractible summand after generic splitting. -/
def genericDifferentialRank (d : P0 →ₗ[R] P1) : ℕ :=
  Module.finrank K (LinearMap.range (d.baseChange K))

@[simp] theorem genericDifferentialRank_zero :
    genericDifferentialRank (K := K) (0 : P0 →ₗ[R] P1) = 0 := by
  simp [genericDifferentialRank]

/-- The ungraded evaluation map associated to a two-term complex. This map
alone is not compatible with negative-transpose acyclic stabilization. -/
def integralDualDeterminantRaw (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (d : P0 →ₗ[R] P1) :
    IntegralLambdaLine p0 p1 d ≃ₗ[R]
      IntegralLambdaLine p1.dual p0.dual (dualD d) :=
  lambdaReversalDualRaw p0.lattice p1.lattice

/-- The differential-rank corrected reversal-dual map. Its sign is forced by
the split harmonic-plus-acyclic calculation with the zero-differential raw
evaluation map as anchor. General quasi-isomorphism naturality remains a
separate proof obligation. -/
def integralDualDeterminant (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (d : P0 →ₗ[R] P1) :
    IntegralLambdaLine p0 p1 d ≃ₗ[R]
      IntegralLambdaLine p1.dual p0.dual (dualD d) :=
  (integralDualDeterminantRaw p0 p1 d).trans
    (LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ genericDifferentialRank (K := K) d))

@[simp] theorem integralDualDeterminant_apply (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (d : P0 →ₗ[R] P1)
    (x : IntegralLambdaLine p0 p1 d) :
    integralDualDeterminant p0 p1 d x =
      ((-1 : Rˣ) ^ genericDifferentialRank (K := K) d) •
        integralDualDeterminantRaw p0 p1 d x := rfl

@[simp] theorem integralDualDeterminant_tmul (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) (d : P0 →ₗ[R] P1)
    (x : ↥(p0.lattice : Submodule R K)) (φ : Module.Dual R p1.lattice) :
    integralDualDeterminant p0 p1 d (x ⊗ₜ[R] φ) =
      ((-1 : Rˣ) ^ genericDifferentialRank (K := K) d) •
        (p1.dualEquiv.symm φ ⊗ₜ[R] determinantBidualEvaluation p0.lattice x) := by
  rw [integralDualDeterminant_apply]
  congr 1

/-- With zero differential, including complexes concentrated in either
single degree, the fixed ordinary evaluation normalization is unchanged. -/
@[simp] theorem integralDualDeterminant_zero (p0 : IntegralDeterminantData R K P0)
    (p1 : IntegralDeterminantData R K P1) :
    integralDualDeterminant p0 p1 (0 : P0 →ₗ[R] P1) =
      integralDualDeterminantRaw p0 p1 0 := by
  apply LinearEquiv.ext
  intro x
  simp only [integralDualDeterminant_apply, genericDifferentialRank_zero, pow_zero, one_smul]

/-- For an invertible differential, the correction counts the full generic
rank of its target. In particular, a rank-one acyclic pair contributes `-1`. -/
theorem genericDifferentialRank_equiv (p1 : IntegralDeterminantData R K P1)
    (e : P0 ≃ₗ[R] P1) :
    genericDifferentialRank (K := K) e.toLinearMap = p1.rank := by
  have he : e.toLinearMap.baseChange K = (baseChangeEquiv (K := K) e).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro k x
    rfl
  rw [genericDifferentialRank, he, LinearEquiv.range, finrank_top,
    Module.finrank_eq_card_basis p1.basis, Fintype.card_fin]

/-- The corrected actual line map is the negative of raw evaluation on every
rank-one acyclic complex, not merely on a chosen unit differential. -/
theorem integralDualDeterminant_rankOneAcyclic
    (p0 : IntegralDeterminantData R K P0) (p1 : IntegralDeterminantData R K P1)
    (e : P0 ≃ₗ[R] P1) (h1 : p1.rank = 1)
    (x : IntegralLambdaLine p0 p1 e.toLinearMap) :
    integralDualDeterminant p0 p1 e.toLinearMap x =
      -integralDualDeterminantRaw p0 p1 e.toLinearMap x := by
  rw [integralDualDeterminant_apply, genericDifferentialRank_equiv p1 e, h1]
  simp only [pow_one, Units.smul_def, Units.val_neg, Units.val_one]
  change (-1 : R) • integralDualDeterminantRaw p0 p1 e.toLinearMap x =
    -integralDualDeterminantRaw p0 p1 e.toLinearMap x
  exact neg_one_smul R (integralDualDeterminantRaw p0 p1 e.toLinearMap x)

omit [Module.Finite R P1] [Module.Projective R P1] in
/-- The generic comparison uses the actual negative-transpose differential;
its sign is verified by evaluation on integral generators. -/
@[simp] theorem integralDualBaseChange_dualD (d : P0 →ₗ[R] P1)
    (φ : Module.Dual R P1) (x : P0) :
    integralDualBaseChange (R := R) (K := K) P0 (1 ⊗ₜ[R] dualD d φ) (1 ⊗ₜ[R] x) =
      -(algebraMap R K (φ (d x))) := by
  simp

end Complex

section SplitHarmonicRegression

variable (K : Type*) [Field K]

/-- A one-dimensional harmonic degree-zero summand plus one contractible
pair, with ordered degree-zero coordinates `(h,c)`. -/
def harmonicPairProjectionEquiv :
    TwoTermHomotopyEquiv (LinearMap.snd K K K) (0 : K →ₗ[K] PUnit) where
  hom := { f0 := LinearMap.fst K K K, f1 := 0, comm := by ext x <;> simp }
  inv := { f0 := LinearMap.inl K K K, f1 := 0, comm := by ext x <;> simp }
  homInvId := {
    h := -(LinearMap.inr K K K)
    h0 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id] }
  invHomId := {
    h := 0
    h0 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := Subsingleton.elim _ _ }

/-- In dual coordinates the differential is the negative inclusion into the
contractible coordinate. This is the actual negative transpose of `snd`. -/
@[simp] theorem harmonicPair_dualD_evaluation (φ : Module.Dual K K) (h c : K) :
    dualD (LinearMap.snd K K K) φ (h, c) = -φ c := rfl

/-- The dual harmonic projection, expressed in the coordinates certified by
the preceding evaluation identity. Its inverse is the dual of the original
harmonic projection. -/
def harmonicPairDualProjectionEquiv :
    TwoTermHomotopyEquiv (-(LinearMap.inr K K K)) (0 : PUnit →ₗ[K] K) where
  hom := { f0 := 0, f1 := LinearMap.fst K K K, comm := by ext x <;> simp }
  inv := { f0 := 0, f1 := LinearMap.inl K K K, comm := by ext x <;> simp }
  homInvId := {
    h := LinearMap.snd K K K
    h0 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id]
    h1 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id] }
  invHomId := {
    h := 0
    h0 := Subsingleton.elim _ _
    h1 := by ext x <;> simp [TwoTermHom.comp, TwoTermHom.id] }

def harmonicPairProjectionSection :
    IntegralConeSection (harmonicPairProjectionEquiv K).hom :=
  ⟨0, Subsingleton.elim _ _⟩

def harmonicPairDualInclusionSection :
    IntegralConeSection (harmonicPairDualProjectionEquiv K).inv :=
  ⟨(LinearMap.fst K K K).prod (-(LinearMap.snd K K K)), by
    ext x <;> simp [coneOut, harmonicPairDualProjectionEquiv]⟩

def harmonicPairRightBasis : Module.Basis (Fin 2) K ((K × K) × PUnit) :=
  (Module.Basis.finTwoProd K).map (LinearEquiv.prodUnique (R := K)).symm

def harmonicPairLeftBasis : Module.Basis (Fin 2) K (PUnit × (K × K)) :=
  (Module.Basis.finTwoProd K).map (LinearEquiv.uniqueProd (R := K)).symm

/-- The original projection has ordered cone matrix `diag(1,-1)`. -/
theorem harmonicPair_projection_raw :
    determinantScalar (harmonicPairRightBasis K) (Module.Basis.finTwoProd K)
      (orderedIntegralConeSplit (harmonicPairProjectionEquiv K).hom
        (harmonicPairProjectionEquiv K).isQuasiIso (harmonicPairProjectionSection K)) = -1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, harmonicPairRightBasis,
    orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    harmonicPairProjectionEquiv, harmonicPairProjectionSection, LinearEquiv.prodUnique]

/-- The reversed-dual inclusion has ordered cone matrix `[[0,-1],[1,0]]`.
Its determinant is positive; the actual cone normalization makes it negative. -/
theorem harmonicPair_dual_inclusion_raw :
    determinantScalar (harmonicPairLeftBasis K) (Module.Basis.finTwoProd K)
      (orderedIntegralConeSplit (harmonicPairDualProjectionEquiv K).inv
        (harmonicPairDualProjectionEquiv K).symm.isQuasiIso
        (harmonicPairDualInclusionSection K)) = 1 := by
  simp [determinantScalar, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, harmonicPairLeftBasis,
    orderedIntegralConeSplit, integralConeSplit_apply, coneIn,
    harmonicPairDualProjectionEquiv, harmonicPairDualInclusionSection, LinearEquiv.uniqueProd]

/-- The signs here are the exact exponents of the integral transport
construction, for source ranks `(2,1)` and target ranks `(1,0)`. -/
theorem harmonicPair_projection_normalized :
    (-1 : K) ^ (1 * (0 + 1)) *
      determinantScalar (harmonicPairRightBasis K) (Module.Basis.finTwoProd K)
        (orderedIntegralConeSplit (harmonicPairProjectionEquiv K).hom
          (harmonicPairProjectionEquiv K).isQuasiIso (harmonicPairProjectionSection K)) = 1 := by
  rw [harmonicPair_projection_raw]
  simp

/-- The reversed-dual source ranks are `(0,1)` and target ranks `(1,2)`.
Together with the preceding theorem this rules out the rank-product sign. -/
theorem harmonicPair_dual_inclusion_normalized :
    (-1 : K) ^ (1 * (2 + 1)) *
      determinantScalar (harmonicPairLeftBasis K) (Module.Basis.finTwoProd K)
        (orderedIntegralConeSplit (harmonicPairDualProjectionEquiv K).inv
          (harmonicPairDualProjectionEquiv K).symm.isQuasiIso
          (harmonicPairDualInclusionSection K)) = -1 := by
  rw [harmonicPair_dual_inclusion_raw]
  norm_num

/-- The sign used by the corrected map is computed from the actual
surjective differential in this harmonic-plus-acyclic example. -/
theorem genericDifferentialRank_harmonicPair :
    genericDifferentialRank (K := K) (LinearMap.snd K K K) = 1 := by
  have hs : Function.Surjective ((LinearMap.snd K K K).baseChange K) :=
    LinearMap.lTensor_surjective K (fun c => ⟨(0, c), rfl⟩)
  rw [genericDifferentialRank, LinearMap.range_eq_top.mpr hs, finrank_top]
  simp [Module.finrank_tensorProduct]

/-- The explicit scalar duality square for the split harmonic-plus-acyclic
complex. Its right side is the correction from the actual differential. -/
theorem harmonicPair_duality_scalar_square :
    ((-1 : K) ^ (1 * (2 + 1)) *
      determinantScalar (harmonicPairLeftBasis K) (Module.Basis.finTwoProd K)
        (orderedIntegralConeSplit (harmonicPairDualProjectionEquiv K).inv
          (harmonicPairDualProjectionEquiv K).symm.isQuasiIso
          (harmonicPairDualInclusionSection K))) *
    ((-1 : K) ^ (1 * (0 + 1)) *
      determinantScalar (harmonicPairRightBasis K) (Module.Basis.finTwoProd K)
        (orderedIntegralConeSplit (harmonicPairProjectionEquiv K).hom
          (harmonicPairProjectionEquiv K).isQuasiIso (harmonicPairProjectionSection K))) =
    (-1 : K) ^ genericDifferentialRank (K := K) (LinearMap.snd K K K) := by
  rw [harmonicPair_dual_inclusion_normalized, harmonicPair_projection_normalized,
    genericDifferentialRank_harmonicPair]
  simp

end SplitHarmonicRegression

end ArithCoh.SerreLambda
