import ActualTensorHullDeterminant

/-!
# The actual maximal order is a full finite free Z_p lattice

This supplies a genuine integral basis and its Q_p extension for the determinant
normalization in III Remark3.9.5(vii)(Ob3). No canonical generator of the structure
sheaf determinant is postulated: a basis is chosen and its transformation law is
tracked by ActualTensorHullDeterminant.
-/

set_option backward.isDefEq.respectTransparency false

universe u
namespace Iut.SourceFaithful.ActualTensorHullDeterminant

open NumberField Module
open Iut.LocalConstruct

variable {K : Type u} [Field K] [NumberField K] {ι : Type} [Fintype ι]
variable (p : Nat.Primes) (c : ι → Place K)

/-- The genuine structure-sheaf lattice is finitely generated over Z_p. -/
theorem integralLattice_fg : (integralLattice p c).FG := by
  haveI : Module.Finite ℤ_[p] (integralLattice p c) := finite_integralClosure p c
  have h := (Module.Finite.fg_top (R := ℤ_[p]) (M := integralLattice p c)).map
    (integralLattice p c).subtype
  simpa only [Submodule.map_subtype_top] using h

/-- Every tensor vector can be scaled into its actual maximal order. -/
theorem exists_nonzero_smul_mem_integral (x : Packet p c) :
    ∃ q : ℚ_[p], q ≠ 0 ∧ q • x ∈ integral p c := by
  obtain ⟨r, hr, hsub⟩ := exists_closedBall_subset_integral p c
  have hp : ‖((p : ℕ) : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : (p : ℕ).Prime).one_lt)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r / (‖x‖ + 1) by positivity) hp
  let q : ℚ_[p] := ((p : ℕ) : ℚ_[p]) ^ n
  refine ⟨q, pow_ne_zero _ (by exact_mod_cast (Fact.out : (p : ℕ).Prime).ne_zero), hsub ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
  change ‖((p : ℕ) : ℚ_[p]) ^ n‖ * ‖x‖ ≤ r
  rw [norm_pow]
  calc ‖((p : ℕ) : ℚ_[p])‖ ^ n * ‖x‖
      ≤ (r / (‖x‖ + 1)) * (‖x‖ + 1) :=
        mul_le_mul hn.le (by linarith) (norm_nonneg _) (by positivity)
    _ = r := div_mul_cancel₀ r (by positivity)

/-- The actual maximal order spans the entire tensor packet over Q_p. -/
theorem integralLattice_spans :
    Submodule.span ℚ_[p] (integralLattice p c : Set (Packet p c)) = ⊤ := by
  apply Submodule.eq_top_iff'.2
  intro x
  obtain ⟨q, hq, hqx⟩ := exists_nonzero_smul_mem_integral p c x
  have hm := (Submodule.span ℚ_[p] (integralLattice p c : Set (Packet p c))).smul_mem
    q⁻¹ (Submodule.subset_span (show q • x ∈ integralLattice p c from hqx))
  simpa only [smul_smul, inv_mul_cancel₀ hq, one_smul] using hm

noncomputable instance integralLattice_isLattice :
    Submodule.IsLattice ℚ_[p] (integralLattice p c) :=
  ⟨integralLattice_fg p c, integralLattice_spans p c⟩

/-- Actual integral basis index; no finite-rank assumption is added. -/
noncomputable abbrev IntegralBasisIndex :=
  Module.Free.ChooseBasisIndex ℤ_[p] (integralLattice p c)

noncomputable def integralBasis : Basis (IntegralBasisIndex p c) ℤ_[p] (integralLattice p c) :=
  Module.Free.chooseBasis ℤ_[p] (integralLattice p c)

noncomputable def integralBasisExtension : Basis (IntegralBasisIndex p c) ℚ_[p] (Packet p c) :=
  (integralBasis p c).extendOfIsLattice ℚ_[p]

@[simp] theorem integralBasisExtension_apply (i : IntegralBasisIndex p c) :
    integralBasisExtension p c i = (integralBasis p c i).val :=
  Module.Basis.extendOfIsLattice_apply ℚ_[p] (integralBasis p c) i

/-- Integral coordinates become the actual Q_p coordinates under extension. -/
theorem integralBasisExtension_repr (x : integralLattice p c) (i : IntegralBasisIndex p c) :
    (integralBasisExtension p c).repr x.val i =
      ((integralBasis p c).repr x i : ℚ_[p]) := by
  classical
  have hx : ∑ j, (((integralBasis p c).repr x j : ℤ_[p]) : ℚ_[p]) •
      integralBasisExtension p c j = x.val := by
    have h := congrArg (integralLattice p c).subtype ((integralBasis p c).sum_repr x)
    simp only [map_sum, map_smul] at h
    change (∑ j, (((integralBasis p c).repr x j : ℤ_[p]) : ℚ_[p]) •
      (integralBasis p c j).val) = x.val at h
    convert h using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [integralBasisExtension_apply]
  rw [← hx, Module.Basis.repr_sum_self]

/-- The actual determinant of an integral tuple is the embedded Z_p determinant
in the integral basis; this is a statement about genuine lattice elements. -/
theorem integralBasisExtension_det (v : IntegralBasisIndex p c → integralLattice p c) :
    (integralBasisExtension p c).det (fun i => (v i).val) =
      ((integralBasis p c).det v : ℚ_[p]) := by
  classical
  rw [Module.Basis.det_apply, Module.Basis.det_apply]
  have hm : (integralBasisExtension p c).toMatrix (fun i => (v i).val) =
      ((integralBasis p c).toMatrix v).map (algebraMap ℤ_[p] ℚ_[p]) := by
    ext i j
    exact integralBasisExtension_repr p c (v j) i
  rw [hm]
  exact ((algebraMap ℤ_[p] ℚ_[p]).map_det ((integralBasis p c).toMatrix v)).symm

/-- In a true integral basis the structure-sheaf determinant is the standard
Z_p lattice in its determinant line. In another coordinate it transforms by
ActualTensorHullDeterminant.determinantValues_changeBasis. -/
theorem determinant_integral_basis :
    determinantLattice p c (integralBasisExtension p c) (integralLattice p c) =
      Submodule.span ℤ_[p] ({1} : Set ℚ_[p]) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro z ⟨v, rfl⟩
    change (integralBasisExtension p c).det (fun i => (v i).val) ∈
      Submodule.span ℤ_[p] ({1} : Set ℚ_[p])
    rw [integralBasisExtension_det p c v]
    refine Submodule.mem_span_singleton.2 ⟨(integralBasis p c).det v, ?_⟩
    change (((integralBasis p c).det v : ℤ_[p]) : ℚ_[p]) * 1 = _
    exact mul_one _
  · apply Submodule.span_le.2
    rintro z (hz : z ∈ ({1} : Set ℚ_[p]))
    have hz' : z = 1 := Set.mem_singleton_iff.mp hz
    subst z
    apply Submodule.subset_span
    refine ⟨integralBasis p c, ?_⟩
    change (integralBasisExtension p c).det (fun i => (integralBasis p c i).val) = 1
    rw [integralBasisExtension_det p c, Module.Basis.det_self]
    simp

/-- Ob3-1-2: after dividing by the actual structure-sheaf determinant,
the hull determinant line is the principal lattice generated by the true norm. -/
theorem determinant_hull_integral_basis (a : Packet p c) :
    determinantLattice p c (integralBasisExtension p c) (hullLattice p c a) =
      Submodule.span ℤ_[p] ({Algebra.norm ℚ_[p] a} : Set ℚ_[p]) := by
  rw [determinant_hull, determinant_integral_basis, Submodule.map_span]
  simp only [Set.image_singleton, lineMul_apply, mul_one]

end Iut.SourceFaithful.ActualTensorHullDeterminant
