module

public import RequestProject.FiniteHermitian.HarmonicDecomposition
public import RequestProject.FiniteHermitian.DeterminantMap
public import RequestProject.FiniteHermitian.DeterminantSum

/-!
# Actual finite Hermitian harmonic determinant transport

For an actual finite-dimensional Hermitian differential, the orthogonal
cochain decompositions give actual determinant-line maps. The degree-one
decomposition is reordered by the actual L² product swap, so the harmonic
summand comes first in both degrees. The ordered determinant factorization
then separates the harmonic and acyclic lines. Tensor congruence with the
actual acyclic trivialization, followed by the scalar right unitor, eliminates
the acyclic line.

All coordinate inputs below are bases of the actual kernel, range, and
orthogonal complements. Product orthonormal bases and the actual orthogonal
decompositions construct the cochain orthonormal bases. The generator formula
and transported norm are consequences of these maps; neither is an input.

The ordering uses ordinary complex tensor symmetry. No graded/Koszul
comparison, integral determinant-functor comparison, geometric complex,
or analytic torsion assertion is made.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct

namespace ArithCoh.FiniteHermitian

attribute [local irreducible] detCoordinate detLineCoordinate acyclicTrivialization
  detLineMap detLineSum

section OrderedOrthonormalBases

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] {n m : ℕ}

/-- The actual L² product orthonormal basis, with the first summand first. -/
def orderedOrthonormalSumBasis (e : OrthonormalBasis (Fin n) ℂ E)
    (f : OrthonormalBasis (Fin m) ℂ F) :
    OrthonormalBasis (Fin (n + m)) ℂ (WithLp 2 (E × F)) :=
  (e.prod f).reindex finSumFinEquiv

/-- Forgetting the L² norm wrapper gives the ordered algebraic product basis. -/
theorem orderedOrthonormalSumBasis_ofLp (e : OrthonormalBasis (Fin n) ℂ E)
    (f : OrthonormalBasis (Fin m) ℂ F) (i : Fin (n + m)) :
    WithLp.ofLp (orderedOrthonormalSumBasis e f i) =
      orderedSumBasis e.toBasis f.toBasis i := by
  simp only [orderedOrthonormalSumBasis, OrthonormalBasis.reindex_apply,
    OrthonormalBasis.prod_apply, orderedSumBasis_apply, orderedSumFamily]
  cases finSumFinEquiv.symm i <;> rfl

end OrderedOrthonormalBases

section HarmonicCoordinates

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W]

/-- Reorder the proved range/harmonic decomposition by the actual L² swap. -/
def harmonicTargetDecomposition (d : V →ₗ[ℂ] W) :
    W ≃ₗᵢ[ℂ] WithLp 2 (H1 d × B d) :=
  (targetDecomposition d).trans
    (LinearIsometryEquiv.withLpProdComm 2 ℂ (B d) (H1 d))

/-- Algebraic coordinates underlying the orthogonal source decomposition. -/
def harmonicSourceCoordinates (d : V →ₗ[ℂ] W) : V ≃ₗ[ℂ] (H0 d × A d) :=
  (sourceDecomposition d).toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)

/-- Algebraic target coordinates, with the harmonic summand first. -/
def harmonicTargetCoordinates (d : V →ₗ[ℂ] W) : W ≃ₗ[ℂ] (H1 d × B d) :=
  (harmonicTargetDecomposition d).toLinearEquiv.trans (WithLp.linearEquiv 2 ℂ _)

/-- In harmonic-first coordinates the actual differential is `(h,a) ↦ (0,dA a)`. -/
theorem differential_harmonic_coordinates (d : V →ₗ[ℂ] W)
    (x : WithLp 2 (H0 d × A d)) :
    harmonicTargetDecomposition d (d ((sourceDecomposition d).symm x)) =
      WithLp.toLp 2 ((0 : H1 d), dA d x.snd) := by
  change LinearIsometryEquiv.withLpProdComm 2 ℂ (B d) (H1 d)
      (targetDecomposition d (d ((sourceDecomposition d).symm x))) = _
  rw [differential_coordinates, LinearIsometryEquiv.withLpProdComm_apply]
  rfl

variable {p q r : ℕ}

/-- Source orthonormal cochain basis constructed from the actual orthogonal splitting. -/
def harmonicCochainBasis0 (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d)) :
    OrthonormalBasis (Fin (p + r)) ℂ V :=
  (orderedOrthonormalSumBasis eH0 eA).map (sourceDecomposition d).symm

/-- Target orthonormal cochain basis constructed in harmonic-first order. -/
def harmonicCochainBasis1 (d : V →ₗ[ℂ] W)
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d)) :
    OrthonormalBasis (Fin (q + r)) ℂ W :=
  (orderedOrthonormalSumBasis eH1 eB).map (harmonicTargetDecomposition d).symm

@[simp] theorem harmonicCochainBasis0_map (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d)) :
    (harmonicCochainBasis0 d eH0 eA).toBasis.map (harmonicSourceCoordinates d) =
      orderedSumBasis eH0.toBasis eA.toBasis := by
  apply Module.Basis.eq_of_apply_eq
  intro i
  change WithLp.ofLp (sourceDecomposition d ((sourceDecomposition d).symm
      (orderedOrthonormalSumBasis eH0 eA i))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact orderedOrthonormalSumBasis_ofLp eH0 eA i

@[simp] theorem harmonicCochainBasis1_map (d : V →ₗ[ℂ] W)
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d)) :
    (harmonicCochainBasis1 d eH1 eB).toBasis.map (harmonicTargetCoordinates d) =
      orderedSumBasis eH1.toBasis eB.toBasis := by
  apply Module.Basis.eq_of_apply_eq
  intro i
  change WithLp.ofLp (harmonicTargetDecomposition d
      ((harmonicTargetDecomposition d).symm
        (orderedOrthonormalSumBasis eH1 eB i))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact orderedOrthonormalSumBasis_ofLp eH1 eB i

end HarmonicCoordinates

section ActualTransport

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {p q r : ℕ}

/-- Actual finite harmonic determinant equivalence: orthogonal cochain coordinates,
ordered determinant factorization, actual acyclic contraction, and scalar unitor. -/
def harmonicDeterminantEquiv (d : V →ₗ[ℂ] W)
    (bH0 : Module.Basis (Fin p) ℂ (H0 d))
    (bH1 : Module.Basis (Fin q) ℂ (H1 d))
    (bA : Module.Basis (Fin r) ℂ (A d))
    (bB : Module.Basis (Fin r) ℂ (B d)) :
    DetLine (p + r) (q + r) V W ≃ₗ[ℂ] DetLine p q (H0 d) (H1 d) :=
  (((detLineMap (n := p + r) (m := q + r)
      (harmonicSourceCoordinates d) (harmonicTargetCoordinates d)).trans
    (detLineSum bH0 bH1 bA bB)).trans
    (TensorProduct.congr (LinearEquiv.refl ℂ (DetLine p q (H0 d) (H1 d)))
      (acyclicTrivialization bA bB (dA d)))).trans
    (TensorProduct.rid ℂ (DetLine p q (H0 d) (H1 d)))

/-- The actual map is independent of all four bases used to exhibit its factors. -/
theorem harmonicDeterminantEquiv_basis_independent (d : V →ₗ[ℂ] W)
    (bH0 bH0' : Module.Basis (Fin p) ℂ (H0 d))
    (bH1 bH1' : Module.Basis (Fin q) ℂ (H1 d))
    (bA bA' : Module.Basis (Fin r) ℂ (A d))
    (bB bB' : Module.Basis (Fin r) ℂ (B d)) :
    harmonicDeterminantEquiv d bH0 bH1 bA bB =
      harmonicDeterminantEquiv d bH0' bH1' bA' bB' := by
  exact congrArg₂
    (fun
      (s : DetLine (p + r) (q + r) (H0 d × A d) (H1 d × B d) ≃ₗ[ℂ]
        (DetLine p q (H0 d) (H1 d) ⊗[ℂ] DetLine r r (A d) (B d)))
      (a : DetLine r r (A d) (B d) ≃ₗ[ℂ] ℂ) =>
      (((detLineMap (n := p + r) (m := q + r)
          (harmonicSourceCoordinates d) (harmonicTargetCoordinates d)).trans s).trans
        (TensorProduct.congr (LinearEquiv.refl ℂ (DetLine p q (H0 d) (H1 d)))
          a)).trans (TensorProduct.rid ℂ (DetLine p q (H0 d) (H1 d))))
    (detLineSum_basis_independent bH0 bH0' bH1 bH1' bA bA' bB bB')
    (acyclicTrivialization_basis_independent bA bA' bB bB' (dA d))

/-- The cochain generator is sent to the actual differential determinant times
the harmonic generator. This fixes the direction of the torsion factor. -/
theorem harmonicDeterminantEquiv_detLineVector (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d)) :
    harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis
        (detLineVector (harmonicCochainBasis0 d eH0 eA).toBasis
          (harmonicCochainBasis1 d eH1 eB).toBasis) =
      differentialDeterminant eA.toBasis eB.toBasis (dA d) •
        detLineVector eH0.toBasis eH1.toBasis := by
  simp only [harmonicDeterminantEquiv, LinearEquiv.trans_apply,
    detLineMap_detLineVector, harmonicCochainBasis0_map, harmonicCochainBasis1_map,
    detLineSum_detLineVector, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    acyclicTrivialization_apply, acyclicContraction_detLineVector,
    TensorProduct.rid_tmul]

/-- Full coordinates of the actual map, derived from its value on the generator. -/
theorem harmonicDeterminantEquiv_coordinates (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d))
    (t : DetLine (p + r) (q + r) V W) :
    detLineCoordinate eH0.toBasis eH1.toBasis
        (harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis t) =
      differentialDeterminant eA.toBasis eB.toBasis (dA d) *
        detLineCoordinate (harmonicCochainBasis0 d eH0 eA).toBasis
          (harmonicCochainBasis1 d eH1 eB).toBasis t := by
  calc
    detLineCoordinate eH0.toBasis eH1.toBasis
        (harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis t) =
        detLineCoordinate eH0.toBasis eH1.toBasis
          (harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis
            (detLineCoordinate (harmonicCochainBasis0 d eH0 eA).toBasis
                (harmonicCochainBasis1 d eH1 eB).toBasis t •
              detLineVector (harmonicCochainBasis0 d eH0 eA).toBasis
                (harmonicCochainBasis1 d eH1 eB).toBasis)) :=
      congrArg (fun u => detLineCoordinate eH0.toBasis eH1.toBasis
        (harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis u))
        (detLineVector_reconstruct (harmonicCochainBasis0 d eH0 eA).toBasis
          (harmonicCochainBasis1 d eH1 eB).toBasis t).symm
    _ = differentialDeterminant eA.toBasis eB.toBasis (dA d) *
        detLineCoordinate (harmonicCochainBasis0 d eH0 eA).toBasis
          (harmonicCochainBasis1 d eH1 eB).toBasis t := by
      rw [(harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis
          eA.toBasis eB.toBasis).map_smul,
        harmonicDeterminantEquiv_detLineVector, smul_smul,
        (detLineCoordinate eH0.toBasis eH1.toBasis).map_smul,
        detLineCoordinate_detLineVector, smul_eq_mul, mul_one, mul_comm]

/-- Inverse coordinates force the reciprocal determinant; it is not prescribed. -/
theorem harmonicDeterminantEquiv_symm_coordinates (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d))
    (y : DetLine p q (H0 d) (H1 d)) :
    detLineCoordinate (harmonicCochainBasis0 d eH0 eA).toBasis
        (harmonicCochainBasis1 d eH1 eB).toBasis
        ((harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis).symm y) =
      (differentialDeterminant eA.toBasis eB.toBasis (dA d))⁻¹ *
        detLineCoordinate eH0.toBasis eH1.toBasis y := by
  have h := harmonicDeterminantEquiv_coordinates d eH0 eH1 eA eB
    ((harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis).symm y)
  rw [LinearEquiv.apply_symm_apply] at h
  apply mul_left_cancel₀ (differentialDeterminant_ne_zero eA.toBasis eB.toBasis (dA d))
  rw [← mul_assoc, mul_inv_cancel₀
    (differentialDeterminant_ne_zero eA.toBasis eB.toBasis (dA d)), one_mul]
  exact h.symm

end ActualTransport

section TransportedMetric

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {p q r : ℕ}

/-- Pull back the initial Hermitian cochain determinant norm through the actual
inverse map. The definition contains no scalar correction or norm formula. -/
def transportedHarmonicNorm (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d))
    (y : DetLine p q (H0 d) (H1 d)) : ℝ :=
  detLineNorm (harmonicCochainBasis0 d eH0 eA) (harmonicCochainBasis1 d eH1 eB)
    ((harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis).symm y)

/-- The actual finite harmonic norm formula, derived from inverse coordinates. -/
theorem transportedHarmonicNorm_eq (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d))
    (y : DetLine p q (H0 d) (H1 d)) :
    transportedHarmonicNorm d eH0 eH1 eA eB y =
      ‖differentialDeterminant eA.toBasis eB.toBasis (dA d)‖⁻¹ *
        detLineNorm eH0 eH1 y := by
  simp only [transportedHarmonicNorm, detLineNorm,
    harmonicDeterminantEquiv_symm_coordinates, norm_mul, norm_inv]

/-- The same formula for any orthonormal coordinates of the initial cochain metric. -/
theorem harmonicDeterminantEquiv_inverse_norm (d : V →ₗ[ℂ] W)
    (eH0 : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA : OrthonormalBasis (Fin r) ℂ (A d))
    (eB : OrthonormalBasis (Fin r) ℂ (B d))
    (eV : OrthonormalBasis (Fin (p + r)) ℂ V)
    (eW : OrthonormalBasis (Fin (q + r)) ℂ W)
    (y : DetLine p q (H0 d) (H1 d)) :
    detLineNorm eV eW
        ((harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis).symm y) =
      ‖differentialDeterminant eA.toBasis eB.toBasis (dA d)‖⁻¹ *
        detLineNorm eH0 eH1 y := by
  calc
    detLineNorm eV eW
        ((harmonicDeterminantEquiv d eH0.toBasis eH1.toBasis eA.toBasis eB.toBasis).symm y) =
        transportedHarmonicNorm d eH0 eH1 eA eB y :=
      detLineNorm_basis_independent (harmonicCochainBasis0 d eH0 eA) eV
        (harmonicCochainBasis1 d eH1 eB) eW _
    _ = _ := transportedHarmonicNorm_eq d eH0 eH1 eA eB y

/-- Both the actual map and the pulled-back metric are independent of all
orthonormal coordinate choices on the four actual submodules. -/
theorem transportedHarmonicNorm_basis_independent (d : V →ₗ[ℂ] W)
    (eH0 eH0' : OrthonormalBasis (Fin p) ℂ (H0 d))
    (eH1 eH1' : OrthonormalBasis (Fin q) ℂ (H1 d))
    (eA eA' : OrthonormalBasis (Fin r) ℂ (A d))
    (eB eB' : OrthonormalBasis (Fin r) ℂ (B d))
    (y : DetLine p q (H0 d) (H1 d)) :
    transportedHarmonicNorm d eH0' eH1' eA' eB' y =
      transportedHarmonicNorm d eH0 eH1 eA eB y := by
  unfold transportedHarmonicNorm
  rw [harmonicDeterminantEquiv_basis_independent d eH0'.toBasis eH0.toBasis
    eH1'.toBasis eH1.toBasis eA'.toBasis eA.toBasis eB'.toBasis eB.toBasis]
  exact detLineNorm_basis_independent
    (harmonicCochainBasis0 d eH0 eA) (harmonicCochainBasis0 d eH0' eA')
    (harmonicCochainBasis1 d eH1 eB) (harmonicCochainBasis1 d eH1' eB') _

end TransportedMetric
end ArithCoh.FiniteHermitian

