module

public import RequestProject.FiniteHermitian.DeterminantLine
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Deligne Lemma 1.3 at the level of determinant lines (finite Hermitian model)

Serre duality is a pair of perfect pairings

* `s₀ : H⁰(X,V) × H¹(X,V') → ℂ`,  `s₁ : H¹(X,V) × H⁰(X,V') → ℂ`

(`V' = Hom(V, Ω¹)`). Writing `V₀ = H⁰(V)`, `V₁ = H¹(V)`, `W₀ = H⁰(V')`, `W₁ = H¹(V')`,
`n = h⁰(V) = h¹(V')`, `m = h¹(V) = h⁰(V')`, it induces (1.3.1)

  `det H•(X,V) = ⋀ⁿV₀ ⊗ (⋀ᵐV₁)^∨  ⟶  ⋀ᵐW₀ ⊗ (⋀ⁿW₁)^∨ = det H•(X,V')`.

Here it is constructed (`serreDetMapOfBases`) by sending the generator `detLineVector b₀ b₁`
built from bases `b₀, b₁` of `V₀, V₁` to the generator `detLineVector c₁ c₀` built from the
`s`-dual bases (`s₁(b₁ i, c₁ j) = δᵢⱼ`, `s₀(b₀ i, c₀ j) = δᵢⱼ`, `serreDualBasis`), and proved
to be independent of the bases (`serreDetMapOfBases_basis_independent`): the transition
determinants of a basis and of its `s`-dual basis are equal (`serreDualBasis_det`, a matrix
transpose), so they cancel against the opposite variance of the dual factor. Hence the map is
canonical, i.e. it is Deligne's (1.3.1) (up to the global sign convention for the
identification `det(E^∨) ≅ (det E)^∨`, which does not affect norms).

**Lemma 1.3 (metrics).** If both pairings are *Hermitian Serre pairings*
(`IsHermitianSerrePairing`: `s(u, w) = ⟪φ w, u⟫` for a map `φ` with `⟪φ w, φ w'⟫ = ⟪w', w⟫`),
the `s`-dual of an orthonormal basis is orthonormal (`serreDualBasis_orthonormal`) and (1.3.1)
is an isometry for the L² determinant norms (`serreDetMapOfBases_norm`). If moreover the
regularized determinants agree, it is an isometry for the analytic-torsion norms
`‖·‖_{L²} · det'^{1/2}` (`serreDetMapOfBases_torsionNorm`).

On X_σ, `ForwardDeligneSerreNormalization` proves the `q = 1` hypothesis for the actual
analytic Serre pairing in Deligne's normalization: `s₁ = (1/2πi)∫ α∧β`, `φ₁ = eC⁻¹` with
`⟪eC⁻¹ t', eC⁻¹ t⟫ = ∫ conj(t) t'/H` (`inner_complementaryEquiv_symm`).
`ForwardDeligneSerreSpectral` supplies the `det'` comparison from the spectral core.
-/

@[expose] public noncomputable section

open ArithCoh.FiniteHermitian Module
open scoped InnerProductSpace TensorProduct

namespace ArithCoh.Jorgenson.DeligneSerre

section DualBasis

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {n : ℕ}

/-- The `s`-dual basis: `s (b i) (serreDualBasis s b j) = δᵢⱼ`. -/
def serreDualBasis (s : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) [s.IsPerfPair] (b : Basis (Fin n) ℂ V) :
    Basis (Fin n) ℂ W :=
  b.dualBasis.map s.flip.toPerfPair.symm

variable (s : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) [s.IsPerfPair]

theorem serreDualBasis_pairing (b : Basis (Fin n) ℂ V) (i j : Fin n) :
    s (b i) (serreDualBasis s b j) = if i = j then 1 else 0 := by
  simp only [serreDualBasis, Basis.map_apply, LinearMap.apply_toPerfPair_flip,
    b.dualBasis_apply_self]

/-- Pairing against the dual basis computes coordinates in `b`. -/
theorem pairing_serreDualBasis (b : Basis (Fin n) ℂ V) (v : V) (j : Fin n) :
    s v (serreDualBasis s b j) = b.repr v j := by
  have h : s.flip (serreDualBasis s b j) = b.coord j := by
    refine b.ext fun i => ?_
    rw [LinearMap.flip_apply, serreDualBasis_pairing, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have := LinearMap.congr_fun h v
  simpa using this

/-- Coordinates in the dual basis are computed by pairing with `b`. -/
theorem repr_serreDualBasis (b : Basis (Fin n) ℂ V) (w : W) (j : Fin n) :
    (serreDualBasis s b).repr w j = s (b j) w := by
  have h : (serreDualBasis s b).coord j = s (b j) := by
    refine (serreDualBasis s b).ext fun k => ?_
    rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, serreDualBasis_pairing]
    simp only [eq_comm]
  exact LinearMap.congr_fun h w

/-- The transition determinant of dual bases equals that of the original bases
(the transition matrix is transposed). -/
theorem serreDualBasis_det (b b' : Basis (Fin n) ℂ V) :
    (serreDualBasis s b').det (serreDualBasis s b) = b.det b' := by
  rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp only [Basis.toMatrix_apply, Matrix.transpose_apply, repr_serreDualBasis,
    pairing_serreDualBasis]

end DualBasis

section DetMap

variable {V0 V1 W0 W1 : Type*}
  [AddCommGroup V0] [Module ℂ V0] [AddCommGroup V1] [Module ℂ V1]
  [AddCommGroup W0] [Module ℂ W0] [AddCommGroup W1] [Module ℂ W1] {n m : ℕ}
  (s0 : V0 →ₗ[ℂ] W1 →ₗ[ℂ] ℂ) (s1 : V1 →ₗ[ℂ] W0 →ₗ[ℂ] ℂ) [s0.IsPerfPair] [s1.IsPerfPair]

/-- Deligne's (1.3.1) computed in bases: the generator of `det H•(V)` built from `(b₀, b₁)`
goes to the generator of `det H•(V')` built from the Serre-dual bases. -/
def serreDetMapOfBases (b0 : Basis (Fin n) ℂ V0) (b1 : Basis (Fin m) ℂ V1) :
    DetLine n m V0 V1 →ₗ[ℂ] DetLine m n W0 W1 :=
  ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight
      (detLineVector (serreDualBasis s1 b1) (serreDualBasis s0 b0))) ∘ₗ
    (detLineCoordinate b0 b1).toLinearMap

theorem serreDetMapOfBases_apply (b0 : Basis (Fin n) ℂ V0) (b1 : Basis (Fin m) ℂ V1)
    (t : DetLine n m V0 V1) :
    serreDetMapOfBases s0 s1 b0 b1 t =
      detLineCoordinate b0 b1 t • detLineVector (serreDualBasis s1 b1) (serreDualBasis s0 b0) :=
  rfl

theorem serreDetMapOfBases_detLineVector (b0 : Basis (Fin n) ℂ V0) (b1 : Basis (Fin m) ℂ V1) :
    serreDetMapOfBases s0 s1 b0 b1 (detLineVector b0 b1) =
      detLineVector (serreDualBasis s1 b1) (serreDualBasis s0 b0) := by
  rw [serreDetMapOfBases_apply, detLineCoordinate_detLineVector, one_smul]

/-- **Canonicity of (1.3.1).** The map does not depend on the chosen bases. -/
theorem serreDetMapOfBases_basis_independent (b0 b0' : Basis (Fin n) ℂ V0)
    (b1 b1' : Basis (Fin m) ℂ V1) :
    serreDetMapOfBases s0 s1 b0' b1' = serreDetMapOfBases s0 s1 b0 b1 := by
  apply LinearMap.ext
  intro t
  rw [serreDetMapOfBases_apply, serreDetMapOfBases_apply]
  set c1 := serreDualBasis s1 b1
  set c0 := serreDualBasis s0 b0
  set c1' := serreDualBasis s1 b1'
  set c0' := serreDualBasis s0 b0'
  have hv : detLineVector c1' c0' = (c1.det c1' * c0'.det c0) • detLineVector c1 c0 := by
    conv_lhs => rw [← detLineVector_reconstruct c1 c0 (detLineVector c1' c0')]
    rw [detLineCoordinate_change c1' c1 c0' c0, detLineCoordinate_detLineVector, mul_one]
  have h1 : c1.det c1' = b1'.det b1 := serreDualBasis_det s1 b1' b1
  have h0 : c0'.det c0 = b0.det b0' := serreDualBasis_det s0 b0 b0'
  rw [hv, h1, h0, detLineCoordinate_change b0 b0' b1 b1', smul_smul]
  congr 1
  have e0 : b0'.det b0 * b0.det b0' = 1 := by rw [Basis.det_mul_det, Basis.det_self]
  have e1 : b1.det b1' * b1'.det b1 = 1 := by rw [Basis.det_mul_det, Basis.det_self]
  calc b0'.det b0 * b1.det b1' * detLineCoordinate b0 b1 t * (b1'.det b1 * b0.det b0')
      = (b0'.det b0 * b0.det b0') * (b1.det b1' * b1'.det b1) * detLineCoordinate b0 b1 t := by
        ring
    _ = detLineCoordinate b0 b1 t := by rw [e0, e1, one_mul, one_mul]

/-- (1.3.1) is a linear isomorphism: its inverse is the analogous map for the flipped
pairings (here: it sends a generator to a generator, hence is bijective on lines). -/
theorem serreDetMapOfBases_injective (b0 : Basis (Fin n) ℂ V0) (b1 : Basis (Fin m) ℂ V1) :
    Function.Injective (serreDetMapOfBases s0 s1 b0 b1) := by
  intro t t' h
  rw [serreDetMapOfBases_apply, serreDetMapOfBases_apply] at h
  have h' := congrArg (detLineCoordinate (serreDualBasis s1 b1) (serreDualBasis s0 b0)) h
  simp only [map_smul, detLineCoordinate_detLineVector, smul_eq_mul, mul_one] at h'
  exact (detLineCoordinate b0 b1).injective h'

end DetMap

section Hermitian

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n : ℕ}

/-- A Hermitian Serre pairing: `s(u, w) = ⟪φ w, u⟫` where the (conjugate-linear) Serre partner
map `φ : W → V` carries the metric of `W` to the conjugate of the metric of `V`. In Deligne's
normalization this is exactly the content of "the pre-Hilbert structures are normalized so
that the trace `(1/2πi)∫` is compatible with them". -/
structure IsHermitianSerrePairing (s : V →ₗ[ℂ] W →ₗ[ℂ] ℂ) (φ : W → V) : Prop where
  pairing : ∀ u w, s u w = ⟪φ w, u⟫_ℂ
  isometry : ∀ w w', ⟪φ w, φ w'⟫_ℂ = ⟪w', w⟫_ℂ

variable {s : V →ₗ[ℂ] W →ₗ[ℂ] ℂ} [s.IsPerfPair] {φ : W → V}

/-- The Serre partner of the `s`-dual of an orthonormal basis is the basis itself. -/
theorem IsHermitianSerrePairing.partner_serreDualBasis (h : IsHermitianSerrePairing s φ)
    (b : OrthonormalBasis (Fin n) ℂ V) (j : Fin n) :
    φ (serreDualBasis s b.toBasis j) = b j := by
  rw [← b.sum_repr' (φ (serreDualBasis s b.toBasis j))]
  have hc : ∀ i, ⟪b i, φ (serreDualBasis s b.toBasis j)⟫_ℂ = if j = i then 1 else 0 := by
    intro i
    rw [← inner_conj_symm, ← h.pairing, ← OrthonormalBasis.coe_toBasis,
      serreDualBasis_pairing]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **Serre duality preserves orthonormality**: the `s`-dual of an orthonormal basis is
orthonormal. -/
theorem IsHermitianSerrePairing.serreDualBasis_orthonormal (h : IsHermitianSerrePairing s φ)
    (b : OrthonormalBasis (Fin n) ℂ V) :
    Orthonormal ℂ (serreDualBasis s b.toBasis) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [← h.isometry, h.partner_serreDualBasis b, h.partner_serreDualBasis b,
    orthonormal_iff_ite.mp b.orthonormal j i]
  simp only [eq_comm]

/-- The orthonormal basis given by the `s`-dual of an orthonormal basis. -/
def IsHermitianSerrePairing.dualOrthonormalBasis (h : IsHermitianSerrePairing s φ)
    (b : OrthonormalBasis (Fin n) ℂ V) : OrthonormalBasis (Fin n) ℂ W :=
  (serreDualBasis s b.toBasis).toOrthonormalBasis (h.serreDualBasis_orthonormal b)

@[simp] theorem IsHermitianSerrePairing.dualOrthonormalBasis_toBasis
    (h : IsHermitianSerrePairing s φ) (b : OrthonormalBasis (Fin n) ℂ V) :
    (h.dualOrthonormalBasis b).toBasis = serreDualBasis s b.toBasis :=
  Basis.toBasis_toOrthonormalBasis _ _

end Hermitian

section Isometry

variable {V0 V1 W0 W1 : Type*}
  [NormedAddCommGroup V0] [InnerProductSpace ℂ V0] [NormedAddCommGroup V1] [InnerProductSpace ℂ V1]
  [NormedAddCommGroup W0] [InnerProductSpace ℂ W0] [NormedAddCommGroup W1] [InnerProductSpace ℂ W1]
  {n m : ℕ}
  {s0 : V0 →ₗ[ℂ] W1 →ₗ[ℂ] ℂ} {s1 : V1 →ₗ[ℂ] W0 →ₗ[ℂ] ℂ} [s0.IsPerfPair] [s1.IsPerfPair]
  {φ0 : W1 → V0} {φ1 : W0 → V1}

/-- **Deligne, Lemma 1.3, L² part.** For Hermitian Serre pairings, (1.3.1) is an isometry
for the determinant norms induced by the L² metrics, whatever orthonormal bases are used
to compute the norms and whatever bases are used to write the map. -/
theorem serreDetMapOfBases_norm (h0 : IsHermitianSerrePairing s0 φ0)
    (h1 : IsHermitianSerrePairing s1 φ1)
    (e0 : OrthonormalBasis (Fin n) ℂ V0) (e1 : OrthonormalBasis (Fin m) ℂ V1)
    (f0 : OrthonormalBasis (Fin m) ℂ W0) (f1 : OrthonormalBasis (Fin n) ℂ W1)
    (b0 : Basis (Fin n) ℂ V0) (b1 : Basis (Fin m) ℂ V1) (t : DetLine n m V0 V1) :
    detLineNorm f0 f1 (serreDetMapOfBases s0 s1 b0 b1 t) = detLineNorm e0 e1 t := by
  rw [serreDetMapOfBases_basis_independent s0 s1 e0.toBasis b0 e1.toBasis b1,
    serreDetMapOfBases_apply,
    detLineNorm_basis_independent (h1.dualOrthonormalBasis e1) f0
      (h0.dualOrthonormalBasis e0) f1,
    detLineNorm_smul, ← h1.dualOrthonormalBasis_toBasis e1,
    ← h0.dualOrthonormalBasis_toBasis e0, detLineNorm_detLineVector, mul_one]
  rfl

/-- Deligne's analytic-torsion norm in the finite model: `‖t‖_{L²} · det'^{1/2}`. -/
def torsionNorm {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] {n m : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ V) (f : OrthonormalBasis (Fin m) ℂ W) (detPrime : ℝ)
    (t : DetLine n m V W) : ℝ :=
  detLineNorm e f t * Real.sqrt detPrime

/-- **Deligne, Lemma 1.3.** If the Serre pairings are Hermitian and the regularized
determinants `det'(∂̄*∂̄)` of `V` and `V'` agree, (1.3.1) is an isometry for the
analytic-torsion metrics. -/
theorem serreDetMapOfBases_torsionNorm (h0 : IsHermitianSerrePairing s0 φ0)
    (h1 : IsHermitianSerrePairing s1 φ1)
    (e0 : OrthonormalBasis (Fin n) ℂ V0) (e1 : OrthonormalBasis (Fin m) ℂ V1)
    (f0 : OrthonormalBasis (Fin m) ℂ W0) (f1 : OrthonormalBasis (Fin n) ℂ W1)
    (b0 : Basis (Fin n) ℂ V0) (b1 : Basis (Fin m) ℂ V1) {detV detV' : ℝ}
    (hdet : detV' = detV) (t : DetLine n m V0 V1) :
    torsionNorm f0 f1 detV' (serreDetMapOfBases s0 s1 b0 b1 t) = torsionNorm e0 e1 detV t := by
  unfold torsionNorm
  rw [serreDetMapOfBases_norm h0 h1 e0 e1 f0 f1, hdet]

end Isometry

end ArithCoh.Jorgenson.DeligneSerre
