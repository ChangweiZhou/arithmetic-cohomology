import RequestProject.Faltings.OriginalPointNormHaarCoordinates

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-! Continuation of the literal original χ/Haar owner. SOURCE-ONLY.
Only its exact already-elaborated coordinate prefix is imported; the maps,
coordinates and original cohomology carriers are unchanged.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.ProjectiveFiniteness ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open scoped TensorProduct BigOperators nonZeroDivisors

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

-- Syntax-only aliases to the retained coordinate prefix, not new maps.
local macro "originalHaarCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))


private theorem originalHRMixedMap_apply (q : ℕ)
    (x : HR (baseHom C.f) L q) (i : Fin (originalHRRank C L q)) :
    (originalHaarCoordinates% originalHRMixedMap) C L hL q x i =
      mixedEmbedding K (((originalHaarCoordinates% originalHRBasis) C L hL q).repr
        ((1 : K) ⊗ₜ[𝓞 K] x) i) := rfl

private theorem originalHRCoordinateMap_apply (q : ℕ)
    (x : HR (baseHom C.f) L q) (i : Fin (originalHRRank C L q)) :
    (originalHaarCoordinates% originalHRCoordinateMap) C L hL q x i =
      ((originalHaarCoordinates% originalHRBasis) C L hL q).repr
        ((1 : K) ⊗ₜ[𝓞 K] x) i := rfl

/-- The actual mixed map kills precisely the original cohomology torsion. -/
private theorem originalHRMixedMap_ker (q : ℕ) :
    LinearMap.ker ((originalHaarCoordinates% originalHRMixedMap) C L hL q) =
      (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q)).restrictScalars ℤ := by
  ext x
  have hx : (originalHaarCoordinates% originalHRMixedMap) C L hL q x = 0 ↔
      (1 : K) ⊗ₜ[𝓞 K] x = 0 := by
    constructor
    · intro h
      apply ((originalHaarCoordinates% originalHRBasis) C L hL q).repr.injective
      ext i
      apply mixedEmbedding_injective K
      simpa only [originalHRMixedMap_apply, LinearEquiv.map_zero, Finsupp.zero_apply,
        Pi.zero_apply, map_zero] using congrFun h i
    · intro h
      funext i
      change mixedEmbedding K (((originalHaarCoordinates% originalHRBasis) C L hL q).repr
        ((1 : K) ⊗ₜ[𝓞 K] x) i) = 0
      simp only [h, LinearEquiv.map_zero, Finsupp.zero_apply, map_zero]
  change (originalHaarCoordinates% originalHRMixedMap) C L hL q x = 0 ↔
    x ∈ Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q)
  rw [hx, Submodule.mem_torsion_iff]
  simpa only [map_zero, smul_zero] using
    (IsLocalizedModule.eq_iff_exists (𝓞 K)⁰
      (TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) L q) 1)
        (x₁ := x) (x₂ := 0))

/-- A common denominator is derived from finite generation of the actual
cohomology module. It is not assumed as part of its real realization. -/
private theorem originalHRCoordinateDenominator (q : ℕ) :
    ∃ a : (𝓞 K)⁰, ∀ x i, IsLocalization.IsInteger (𝓞 K)
      ((a : 𝓞 K) • (originalHaarCoordinates% originalHRCoordinateMap) C L hL q x i) := by
  classical
  letI := (originalHaarCoordinates% originalHRFinite) C L hL q
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := 𝓞 K)
    (M := HR (baseHom C.f) L q)
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (𝓞 K)⁰
    (fun p : Fin n × Fin (originalHRRank C L q) =>
      (originalHaarCoordinates% originalHRCoordinateMap) C L hL q (s p.1) p.2)
  refine ⟨a, fun x i => ?_⟩
  have hx : x ∈ Submodule.span (𝓞 K) (Set.range s) := by rw [hs]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact ha (j, i)
  | zero => simpa using (IsLocalization.isInteger_zero (R := 𝓞 K) (S := K))
  | add x y _ _ hx hy =>
    simpa only [map_add, Finsupp.add_apply, smul_add] using
      IsLocalization.isInteger_add hx hy
  | smul r x _ hx =>
    simpa only [map_smul, Finsupp.smul_apply, smul_comm (a : 𝓞 K) r] using
      (IsLocalization.isInteger_smul (a := r) hx)

/-- Discreteness of the literal mixed image follows by embedding it into
a finite product of the ordinary integer lattices after clearing that denominator. -/
private theorem originalHRMixedLattice_discrete (q : ℕ) :
    DiscreteTopology ((originalHaarCoordinates% originalHRMixedLattice) C L hL q) := by
  classical
  obtain ⟨a, ha⟩ := originalHRCoordinateDenominator C L hL q
  have haK : algebraMap (𝓞 K) K (a : 𝓞 K) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors a.2
  let u : (mixedEmbedding.mixedSpace K)ˣ :=
    Units.map (mixedEmbedding K).toMonoidHom
      (Units.mk0 (algebraMap (𝓞 K) K (a : 𝓞 K)) haK)
  have hmem (x : (originalHaarCoordinates% originalHRMixedLattice) C L hL q) (i) :
      (u : mixedEmbedding.mixedSpace K) * (x : originalHRMixedSpace C L q) i ∈
        mixedEmbedding.integerLattice K := by
    obtain ⟨y, hy⟩ := x.2
    obtain ⟨r, hr⟩ := ha y i
    refine ⟨r, ?_⟩
    change mixedEmbedding K (algebraMap (𝓞 K) K r) = _
    rw [hr, Algebra.smul_def, map_mul]
    simpa [u, originalHRMixedMap_apply, originalHRCoordinateMap_apply] using
      congrArg ((u : mixedEmbedding.mixedSpace K) * ·) (congrFun hy i)
  let f : (originalHaarCoordinates% originalHRMixedLattice) C L hL q →
      (Fin (originalHRRank C L q) → mixedEmbedding.integerLattice K) :=
    fun x i => ⟨(u : mixedEmbedding.mixedSpace K) * (x : originalHRMixedSpace C L q) i,
      hmem x i⟩
  apply DiscreteTopology.of_continuous_injective (f := f)
  · apply continuous_pi
    intro i
    exact (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _
  · intro x y h
    apply Subtype.ext
    funext i
    exact u.isUnit.mul_left_cancel (congrArg Subtype.val (congrFun h i))


#print axioms originalHRMixedMap_ker
#print axioms originalHRCoordinateDenominator
#print axioms originalHRMixedLattice_discrete

end ArithCoh.Faltings.RiemannRochConstruction
