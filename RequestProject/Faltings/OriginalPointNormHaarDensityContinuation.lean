import RequestProject.Faltings.OriginalPointNormHaarDiscrete
import OriginalPointUpPositivity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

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
open scoped TensorProduct BigOperators nonZeroDivisors Classical

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)

-- Syntax-only aliases to the retained coordinate prefix, not new maps.
local macro "originalHaarCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))


local macro "originalHaarDiscrete%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDiscrete
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))

/-- Fullness is proved from denominators of the actual generic basis vectors.
Each component uses a scaled integer basis, so the argument works in all ranks. -/
private theorem originalHRMixedLattice_span (q : ℕ) :
    Submodule.span ℝ (SetLike.coe ((originalHaarCoordinates% originalHRMixedLattice) C L hL q) : Set (originalHRMixedSpace C L q)) = ⊤ := by
  classical
  let g := TensorProduct.mk (𝓞 K) K (HR (baseHom C.f) L q) 1
  choose z hz using fun i : Fin (originalHRRank C L q) =>
    IsLocalizedModule.surj (𝓞 K)⁰ g ((originalHaarCoordinates% originalHRBasis) C L hL q i)
  let u (i : Fin (originalHRRank C L q)) : (mixedEmbedding.mixedSpace K)ˣ :=
    Units.map (mixedEmbedding K).toMonoidHom
      (Units.mk0 (algebraMap (𝓞 K) K ((z i).2 : 𝓞 K))
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (z i).2.2))
  let b := Pi.basis fun i => (mixedEmbedding.latticeBasis K).map
    ((LinearEquiv.smulOfUnit (M := mixedEmbedding.mixedSpace K) (u i)).restrictScalars ℝ)
  have hcoord (i k : Fin (originalHRRank C L q)) :
      (originalHaarCoordinates% originalHRCoordinateMap) C L hL q (z i).1 k =
        ((z i).2 : 𝓞 K) • (Finsupp.single i (1 : K)) k := by
    have h := congrArg (fun v => ((originalHaarCoordinates% originalHRBasis) C L hL q).repr v k) (hz i)
    change ((originalHaarCoordinates% originalHRBasis) C L hL q).repr
      ((1 : K) ⊗ₜ[𝓞 K] (z i).1) k = _
    calc
      _ = ((originalHaarCoordinates% originalHRBasis) C L hL q).repr
          (((z i).2 : 𝓞 K) • (originalHaarCoordinates% originalHRBasis) C L hL q i) k := by
        simpa only [g, Submonoid.smul_def] using h.symm
      _ = (((z i).2 : 𝓞 K) •
          ((originalHaarCoordinates% originalHRBasis) C L hL q).repr
            ((originalHaarCoordinates% originalHRBasis) C L hL q i)) k :=
        congrArg (fun v => v k)
          ((((originalHaarCoordinates% originalHRBasis) C L hL q).repr.toLinearMap.restrictScalars
            (𝓞 K)).map_smul ((z i).2 : 𝓞 K)
              ((originalHaarCoordinates% originalHRBasis) C L hL q i))
      _ = _ := by rw [Basis.repr_self, Finsupp.smul_apply]
  have hb : Set.range b ⊆ (SetLike.coe ((originalHaarCoordinates% originalHRMixedLattice) C L hL q) : Set (originalHRMixedSpace C L q)) := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨(Module.Free.chooseBasis ℤ (𝓞 K) j) • (z i).1, ?_⟩
    funext k
    change mixedEmbedding K
      ((originalHaarCoordinates% originalHRCoordinateMap) C L hL q
        ((Module.Free.chooseBasis ℤ (𝓞 K) j) • (z i).1) k) = _
    rw [map_smul, Finsupp.smul_apply, hcoord]
    by_cases hik : i = k
    · subst k
      simp [b, u, Pi.basis_apply, Basis.map_apply, Finsupp.single_apply,
        Algebra.smul_def, map_mul, mixedEmbedding.latticeBasis_apply,
        integralBasis_apply, mul_comm]
      -- smulOfUnit is multiplication by this same embedded unit, and
      -- RingOfIntegers.basis is definitionally the retained chooseBasis.
      change mixedEmbedding K (algebraMap (𝓞 K) K ((z i).2 : 𝓞 K)) *
          mixedEmbedding K (algebraMap (𝓞 K) K (Module.Free.chooseBasis ℤ (𝓞 K) j)) =
        (u i : mixedEmbedding.mixedSpace K) *
          mixedEmbedding K (algebraMap (𝓞 K) K (Module.Free.chooseBasis ℤ (𝓞 K) j))
      rfl
    · simp [b, u, Pi.basis_apply, Finsupp.single_apply, hik]
  exact top_le_iff.mp (by
    rw [← b.span_eq]
    exact Submodule.span_mono hb)

private instance originalHRMixedLattice_isDiscrete (q : ℕ) :
    DiscreteTopology ((originalHaarCoordinates% originalHRMixedLattice) C L hL q) :=
  (originalHaarDiscrete% originalHRMixedLattice_discrete) C L hL q

private instance originalHRMixedLattice_isZLattice (q : ℕ) :
    IsZLattice ℝ (E := originalHRMixedSpace C L q)
      ((originalHaarCoordinates% originalHRMixedLattice) C L hL q) where
  span_top := originalHRMixedLattice_span C L hL q

include hL in
/-- Finiteness of actual torsion follows from its nonzero annihilator in O_K,
whose quotient is finite. No torsion cardinality is postulated. -/
private theorem originalHRTorsion_finite (q : ℕ) :
    Finite (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q)) := by
  letI := (originalHaarCoordinates% originalHRFinite) C L hL q
  let T : Type := ↥(Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q))
  let addT : AddCommGroup T := inferInstanceAs
    (AddCommGroup (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q)))
  letI : AddCommGroup T := addT
  let modT : Module (𝓞 K) T := inferInstanceAs
    (Module (𝓞 K) (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L q)))
  letI : Module (𝓞 K) T := modT
  let I := Module.annihilator (𝓞 K) T
  obtain ⟨a, ha, ha0⟩ := Submodule.annihilator_top_inter_nonZeroDivisors
    (Submodule.torsion_isTorsion (R := 𝓞 K) (M := HR (baseHom C.f) L q))
  have hI : I ≠ ⊥ := by
    intro h
    have hmem : a ∈ I := by simpa only [Submodule.annihilator_top] using ha
    rw [h, Ideal.mem_bot] at hmem
    exact (nonZeroDivisors.ne_zero ha0) hmem
  letI : Finite ((𝓞 K) ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let hT := Module.isTorsionBySet_annihilator (𝓞 K) T
  let qmodT : Module ((𝓞 K) ⧸ I) T :=
    @Module.IsTorsionBySet.module (𝓞 K) T inferInstance addT modT I inferInstance hT
  letI : Module ((𝓞 K) ⧸ I) T := qmodT
  letI : @IsScalarTower (𝓞 K) ((𝓞 K) ⧸ I) T
      (inferInstance : SMul (𝓞 K) ((𝓞 K) ⧸ I)) qmodT.toSMul modT.toSMul :=
    @Module.IsTorsionBySet.isScalarTower (𝓞 K) T inferInstance addT modT I inferInstance hT
      (𝓞 K) inferInstance modT.toSMul inferInstance inferInstance
  letI : Module.Finite ((𝓞 K) ⧸ I) T :=
    Module.Finite.of_restrictScalars_finite (𝓞 K) ((𝓞 K) ⧸ I) T
  exact Module.finite_of_finite ((𝓞 K) ⧸ I)

/-- Base-change precisely the same generic basis used for the finite lattice,
then use the checked original point-carrier cohomology map. -/
private def originalHRPointBasis (σ : K →+* ℂ) (q : Fin 2) :
    Basis (Fin (originalHRRank C L q)) ℂ
      (pointH C σ (complexLine C σ L) q) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let e : (ℂ ⊗[𝓞 K] HR (baseHom C.f) L q) ≃ₗ[ℂ]
      pointH C σ (complexLine C σ L) q := by
    refine Fin.cases (motive := fun j : Fin 2 =>
      (ℂ ⊗[𝓞 K] HR (baseHom C.f) L j) ≃ₗ[ℂ]
        pointH C σ (complexLine C σ L) j)
      (arithmeticPointH0 C σ L hL) (fun j => ?_) q
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact arithmeticPointH1 C σ L hL
  exact (((originalHaarCoordinates% originalHRBasis) C L hL q).baseChange ℂ).map
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange
      (𝓞 K) K ℂ ℂ (HR (baseHom C.f) L q)).trans e)

private def originalHRPointTopBasis (σ : K →+* ℂ) (q : Fin 2) :
    Basis (Fin (Module.finrank ℂ (pointH C σ (complexLine C σ L) q))) ℂ
      (pointH C σ (complexLine C σ L) q) :=
  (originalHRPointBasis C L hL σ q).reindex (finCongr (by
    simpa using (Module.finrank_eq_card_basis (originalHRPointBasis C L hL σ q)).symm))

/-- Original pointLambda volume element. Its H1 factor is inverse-dual. -/
private def originalPointVolumeElement (σ : K →+* ℂ) :
    pointLambda C σ (complexLine C σ L) :=
  detLineVector (originalHRPointTopBasis C L hL σ 0)
    (originalHRPointTopBasis C L hL σ 1)

private theorem originalPointVolumeElement_ne_zero (σ : K →+* ℂ) :
    originalPointVolumeElement C L hL σ ≠ 0 := by
  let b0 := originalHRPointTopBasis C L hL σ 0
  let b1 := originalHRPointTopBasis C L hL σ 1
  change detLineVector b0 b1 ≠ 0
  apply (detLineCoordinate b0 b1).map_ne_zero_iff.mp
  rw [detLineCoordinate_detLineVector]
  exact one_ne_zero

/-- The formal Haar density is computed from the norm of this actual element.
The real/complex weights are one/two. There is no prescribed RR value. -/
private def originalPointHaarDensity
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ) : ℝ :=
  ∏ w : InfinitePlace K,
    (ν w (originalPointVolumeElement C L hL w.embedding)) ^ w.mult

private theorem originalPointHaarDensity_pos
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ)
    (hν : ∀ w t, t ≠ 0 → 0 < ν w t) :
    0 < originalPointHaarDensity C L hL ν := by
  apply Finset.prod_pos
  intro w _
  exact pow_pos (hν w _ (originalPointVolumeElement_ne_zero C L hL w.embedding)) _

/-- Trace normalization of the coordinate Haar measure. -/
private def originalHRReferenceHaar (q : ℕ) : Measure (originalHRMixedSpace C L q) :=
  ENNReal.ofReal ((2 : ℝ) ^
    (InfinitePlace.nrComplexPlaces K * originalHRRank C L q)) • volume

/-- One representative of the formal Haar pair. Even rank-zero H0 carries
the computed positive mass; it is not replaced by unit counting measure. -/
private def originalHRZeroHaar
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ) :
    Measure (originalHRMixedSpace C L 0) :=
  ENNReal.ofReal (originalPointHaarDensity C L hL ν) • originalHRReferenceHaar C L 0

/-- The reference measures are genuine Haar measures by the existing scalar
Haar theorem, including in dimension zero. -/
private theorem originalHRReferenceHaar_isAddHaar (q : ℕ) :
    Measure.IsAddHaarMeasure (originalHRReferenceHaar C L q) := by
  letI : Measure.IsAddHaarMeasure
      (volume : Measure (Fin (originalHRRank C L q) → mixedEmbedding.mixedSpace K)) := by
    change Measure.IsAddHaarMeasure (Measure.pi
      (fun _ : Fin (originalHRRank C L q) => (volume : Measure (mixedEmbedding.mixedSpace K))))
    exact @Measure.pi.isAddHaarMeasure
      (Fin (originalHRRank C L q)) (fun _ => mixedEmbedding.mixedSpace K)
      inferInstance (fun _ => inferInstance)
      (fun _ => (volume : Measure (mixedEmbedding.mixedSpace K)))
      (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun _ => inferInstance)
  exact Measure.IsAddHaarMeasure.smul
    (volume : Measure (Fin (originalHRRank C L q) → mixedEmbedding.mixedSpace K))
    (ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (by norm_num : (0 : ℝ) < 2) _))
    ENNReal.ofReal_ne_top

/-- A genuine positive norm on the actual point determinant gives a genuine
Haar representative. The only premise is a norm axiom, not metric compatibility. -/
private theorem originalHRZeroHaar_isAddHaar
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ)
    (hν : ∀ w t, t ≠ 0 → 0 < ν w t) :
    Measure.IsAddHaarMeasure (originalHRZeroHaar C L hL ν) := by
  letI := originalHRReferenceHaar_isAddHaar C L 0
  exact Measure.IsAddHaarMeasure.smul (originalHRReferenceHaar C L 0)
    (ENNReal.ofReal_ne_zero_iff.mpr (originalPointHaarDensity_pos C L hL ν hν))
    ENNReal.ofReal_ne_top

private def originalBaseHaarCovolume : ℝ :=
  ZLattice.covolume (E := mixedEmbedding.mixedSpace K) (mixedEmbedding.idealLattice K
    (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))
    (ENNReal.ofReal ((2 : ℝ) ^ InfinitePlace.nrComplexPlaces K) • volume)

/-- Literal original H0/H1 normalized Haar expression. This definition does
not identify it with the integral model determinant degree. -/
private def originalPointNormHaarChi
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ) : ℝ :=
  -Real.log (ZLattice.covolume (E := originalHRMixedSpace C L 0)
      ((originalHaarCoordinates% originalHRMixedLattice) C L hL 0)
      (originalHRZeroHaar C L hL ν) /
        (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) : ℝ)) +
    Real.log (ZLattice.covolume (E := originalHRMixedSpace C L 1)
      ((originalHaarCoordinates% originalHRMixedLattice) C L hL 1)
      (originalHRReferenceHaar C L 1) /
        (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)) : ℝ)) +
    ((originalHRRank C L 0 : ℝ) - originalHRRank C L 1) *
      Real.log (originalBaseHaarCovolume (K := K))

/-- The same actual cohomology lattices with the coordinate Haar measures,
before a point-determinant norm changes their formal-difference density. -/
private def originalReferenceHaarChi : ℝ :=
  -Real.log (ZLattice.covolume (E := originalHRMixedSpace C L 0)
      ((originalHaarCoordinates% originalHRMixedLattice) C L hL 0)
      (originalHRReferenceHaar C L 0) /
        (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) : ℝ)) +
    Real.log (ZLattice.covolume (E := originalHRMixedSpace C L 1)
      ((originalHaarCoordinates% originalHRMixedLattice) C L hL 1)
      (originalHRReferenceHaar C L 1) /
        (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 1)) : ℝ)) +
    ((originalHRRank C L 0 : ℝ) - originalHRRank C L 1) *
      Real.log (originalBaseHaarCovolume (K := K))

/-- Direct evaluation of the λ-induced density on the actual Haar expression.
The H¹-free lattice and both actual torsion carriers remain unchanged. -/
private theorem originalPointNormHaarChi_density
    (ν : ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ)
    (hν : ∀ w t, t ≠ 0 → 0 < ν w t) :
    originalPointNormHaarChi C L hL ν = originalReferenceHaarChi C L hL -
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log (ν w (originalPointVolumeElement C L hL w.embedding)) := by
  letI := originalHRReferenceHaar_isAddHaar C L 0
  letI := originalHRTorsion_finite C L hL 0
  have ht : (Nat.card (Submodule.torsion (𝓞 K) (HR (baseHom C.f) L 0)) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos.ne' : Nat.card _ ≠ 0)
  have hp := originalPointHaarDensity_pos C L hL ν hν
  have hlog : Real.log (originalPointHaarDensity C L hL ν) =
      ∑ w : InfinitePlace K, (w.mult : ℝ) *
        Real.log (ν w (originalPointVolumeElement C L hL w.embedding)) := by
    rw [originalPointHaarDensity, Real.log_prod]
    · simp only [Real.log_pow]
    · intro w _
      exact pow_ne_zero _ (hν w _ (originalPointVolumeElement_ne_zero C L hL w.embedding)).ne'
  unfold originalPointNormHaarChi originalHRZeroHaar originalReferenceHaarChi
  rw [ActualRR.actualHaarCovolume_smul (E := originalHRMixedSpace C L 0) _ _ _ hp, mul_div_assoc,
    Real.log_mul hp.ne' (div_ne_zero (ZLattice.covolume_ne_zero (E := originalHRMixedSpace C L 0)
      ((originalHaarCoordinates% originalHRMixedLattice) C L hL 0) (originalHRReferenceHaar C L 0)) ht), hlog]
  ring

/-- A literal point-constructed norm on the original complex line. The lower
norm is the previous step (ultimately the chosen base norm); the fibre norm
is the actual geometric input. No insertion-isometry proposition is an input. -/
private def originalConstructedUpNorm
    (p : ∀ w : InfinitePlace K, ComplexRationalPoint C w.embedding)
    (νlower : ∀ w : InfinitePlace K,
      pointLambda C w.embedding
        (ArithCoh.DRR.Divisor.twistDown (p w).val (complexLine C w.embedding L)) → ℝ)
    (κ : ∀ w : InfinitePlace K,
      GeometricComplexPointFibre (complexLine C w.embedding L) (p w).val → ℝ) :
    ∀ w : InfinitePlace K,
      pointLambda C w.embedding (complexLine C w.embedding L) → ℝ := by
  intro w
  letI : FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding L) 0) :=
    (originalHRPointTopBasis C L hL w.embedding 0).finiteDimensional_of_finite
  letI : FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding L) 1) :=
    (originalHRPointTopBasis C L hL w.embedding 1).finiteDimensional_of_finite
  exact pointUpNorm C w.embedding (p w) (complexLine C w.embedding L)
    (complexLine_locallyRankOne C w.embedding L hL) (νlower w) (κ w)

/-- The actual local point-norm construction is fed directly to the Haar
expression. This is not a recurrence defining chi. The recursive input, when
iterated, is a norm on the previous actual determinant line, never a number chi. -/
private def originalConstructedUpHaarChi
    (p : ∀ w : InfinitePlace K, ComplexRationalPoint C w.embedding)
    (νlower : ∀ w : InfinitePlace K,
      pointLambda C w.embedding
        (ArithCoh.DRR.Divisor.twistDown (p w).val (complexLine C w.embedding L)) → ℝ)
    (κ : ∀ w : InfinitePlace K,
      GeometricComplexPointFibre (complexLine C w.embedding L) (p w).val → ℝ) : ℝ :=
  originalPointNormHaarChi C L hL (originalConstructedUpNorm C L hL p νlower κ)

/-- Positivity is inherited from the actual inverse insertion and its nonzero
point-fibre frame. No isometry condition on an independently chosen norm occurs. -/
private theorem originalConstructedUpNorm_pos
    (p : ∀ w : InfinitePlace K, ComplexRationalPoint C w.embedding)
    (νlower : ∀ w : InfinitePlace K,
      pointLambda C w.embedding
        (ArithCoh.DRR.Divisor.twistDown (p w).val (complexLine C w.embedding L)) → ℝ)
    (κ : ∀ w : InfinitePlace K,
      GeometricComplexPointFibre (complexLine C w.embedding L) (p w).val → ℝ)
    (hν : ∀ w t, t ≠ 0 → 0 < νlower w t)
    (hκ : ∀ w v, v ≠ 0 → 0 < κ w v)
    (w : InfinitePlace K)
    (t : pointLambda C w.embedding (complexLine C w.embedding L)) (ht : t ≠ 0) :
    0 < originalConstructedUpNorm C L hL p νlower κ w t := by
  letI : FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding L) 0) :=
    (originalHRPointTopBasis C L hL w.embedding 0).finiteDimensional_of_finite
  letI : FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding L) 1) :=
    (originalHRPointTopBasis C L hL w.embedding 1).finiteDimensional_of_finite
  exact originalPointUpNorm_positive C w.embedding (p w) (complexLine C w.embedding L)
    (complexLine_locallyRankOne C w.embedding L hL) (νlower w) (κ w)
    (hν w) (hκ w) t ht

/-- The actual point-up norm, rather than a postulated metric compatibility,
now gives the density of the original H⁰/H¹ Haar Euler expression. -/
private theorem originalConstructedUpHaarChi_density
    (p : ∀ w : InfinitePlace K, ComplexRationalPoint C w.embedding)
    (νlower : ∀ w : InfinitePlace K,
      pointLambda C w.embedding
        (ArithCoh.DRR.Divisor.twistDown (p w).val (complexLine C w.embedding L)) → ℝ)
    (κ : ∀ w : InfinitePlace K,
      GeometricComplexPointFibre (complexLine C w.embedding L) (p w).val → ℝ)
    (hν : ∀ w t, t ≠ 0 → 0 < νlower w t)
    (hκ : ∀ w v, v ≠ 0 → 0 < κ w v) :
    originalConstructedUpHaarChi C L hL p νlower κ =
      originalReferenceHaarChi C L hL -
        ∑ w : InfinitePlace K, (w.mult : ℝ) *
          Real.log (originalConstructedUpNorm C L hL p νlower κ w
            (originalPointVolumeElement C L hL w.embedding)) :=
  originalPointNormHaarChi_density C L hL _
    (originalConstructedUpNorm_pos C L hL p νlower κ hν hκ)

#print axioms originalPointNormHaarChi_density
#print axioms originalConstructedUpHaarChi_density

end ArithCoh.Faltings.RiemannRochConstruction
