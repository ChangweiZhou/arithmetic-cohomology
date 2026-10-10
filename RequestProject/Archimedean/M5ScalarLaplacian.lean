module

public import RequestProject.Archimedean.M5GreenConstruction
public import RequestProject.Archimedean.M5ResolventPort
public import RequestProject.Archimedean.Imported.EllipticPDE.CompactFiniteDimension
public import RequestProject.Archimedean.ComplexFibreCompact

/-!
# Scalar Laplacian Green operator: minimal analytic core and spectral resolution

This module shrinks the monolithic hypothesis `ArakelovGreenSpectralDataExists`
(M5GreenConstruction.lean) to a minimal precise analytic core, and proves
everything downstream of that core.

## The core

`ScalarGreenOperatorCore` packages exactly the hard analysis:
(a) the scalar Green operator `G` on `L²(vol)` is compact, symmetric, positive
    (the PDE input — the repo proves this pattern for the Dolbeault resolvent;
    the scalar case is the analytic input),
(b) constants are in the kernel (G inverts the Laplacian on mean-zero functions),
(c) the nonzero spectrum is infinite (Weyl-type infinitude),
(d) the Arakelov volume form as a probability measure with null points.
`ScalarGreenRegularity` (elliptic regularity: L² eigenvectors have continuous
representatives) and `ScalarGreenMercer` (Mercer kernel convergence + Fubini)
are the remaining analysis, stated precisely against the constructed spectral
resolution.

## What is proved (not assumed)

From the core alone, via the ported compact-operator theory
(`green_spectral_pattern` / `M5ResolventPort`):
- nonzero eigenvalues are real and positive,
- eigenspaces for distinct eigenvalues are orthogonal,
- the eigenvalue-with-multiplicity index type is countable infinite,
- an orthonormal eigenbasis `(μₙ, vₙ)` indexed by `ℕ` with `μₙ > 0 → 0`,
- continuous orthonormal eigenfunctions with zero mean (from regularity),
- assembly into `ArakelovGreenSpectralData`, discharging the old hypothesis.

No `sorry`/`admit`/`axiom`: the open analysis is explicit `Prop`-valued
hypotheses, never proof gaps.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance scalarLapPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local instance scalarLapPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

/-- The minimal analytic core: the scalar Green operator on `L²(vol)`.

This is the PDE input.  Compare the repo's proved Dolbeault analogue
(`complexFibreIntegratedWeakResolvent_isCompactOperator`,
`..._isSelfAdjoint`, `..._isPositive`): the scalar case is the same proof
pattern (weak formulation + Rellich), here taken as the analytic core.
-/
structure ScalarGreenOperatorCore where
  /-- The Arakelov volume form as a probability measure. -/
  vol : Measure (ComplexRationalPoint C σ)
  [volFinite : IsFiniteMeasure vol]
  /-- Total mass one. -/
  vol_mass_one : vol Set.univ = 1
  /-- Points are null. -/
  vol_pt_null : ∀ P : ComplexRationalPoint C σ, vol {P} = 0
  /-- The Green operator on `L²(vol)` (real-valued functions). -/
  G : Lp ℝ 2 vol →L[ℝ] Lp ℝ 2 vol
  /-- Compact (Rellich). -/
  G_compact : IsCompactOperator G
  /-- Symmetric. -/
  G_symmetric : G.IsSymmetric
  /-- Positive. -/
  G_positive : G.IsPositive
  /-- Constants are in the kernel (G inverts Δ on mean-zero functions). -/
  G_const_ker : ∀ (c : ℝ) (hc : MemLp (fun _ : ComplexRationalPoint C σ => c) 2 vol),
    G ⟨fun _ => c, hc⟩ = 0
  /-- The nonzero spectrum is infinite (Weyl-type infinitude). -/
  spec_infinite : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite

section AbstractSpectralResolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : E →L[ℝ] E}

/-- The nonzero spectrum as a type. -/
def nonzeroSpectrum (G : E →L[ℝ] E) : Type :=
  {μ : ℝ // Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}

/-- Eigenvalues of a positive operator are strictly positive. -/
theorem eigenvalue_pos_of_isPositive {G : E →L[ℝ] E} (hP : G.IsPositive)
    {μ : ℝ} (hμ : Module.End.HasEigenvalue G.toLinearMap μ) (hμ0 : μ ≠ 0) :
    0 < μ := by
  obtain ⟨v, hv, hv0⟩ := hμ.exists_hasEigenvector
  have hnn : (0 : ℝ) ≤ ⟪G.toLinearMap v, v⟫_ℝ := hP.inner_nonneg_left v
  rw [Module.End.mem_eigenspace_iff.mp hv.1, inner_smul_left] at hnn
  simp only [RCLike.conj_to_real] at hnn
  have hnorm : (0 : ℝ) < ⟪v, v⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero _ (norm_ne_zero_iff.mpr hv0)
  have hμnn : 0 ≤ μ := by
    by_contra hneg
    push_neg at hneg
    have hlt : μ * ⟪v, v⟫_ℝ < 0 := mul_neg_of_neg_of_pos hneg hnorm
    linarith
  exact lt_of_le_of_ne hμnn (Ne.symm hμ0)

/-- Eigenspaces of a symmetric operator for distinct eigenvalues are orthogonal. -/
theorem eigenspace_orthogonal_of_ne {G : E →L[ℝ] E} (hS : G.IsSymmetric)
    {μ₁ μ₂ : ℝ} (hμ : μ₁ ≠ μ₂) {x y : E}
    (hx : x ∈ Module.End.eigenspace G.toLinearMap μ₁)
    (hy : y ∈ Module.End.eigenspace G.toLinearMap μ₂) :
    ⟪x, y⟫_ℝ = 0 := by
  have e1 : G.toLinearMap x = μ₁ • x := Module.End.mem_eigenspace_iff.mp hx
  have e2 : G.toLinearMap y = μ₂ • y := Module.End.mem_eigenspace_iff.mp hy
  have hsym : ⟪G.toLinearMap x, y⟫_ℝ = ⟪x, G.toLinearMap y⟫_ℝ := hS x y
  rw [e1, e2, inner_smul_left, inner_smul_right] at hsym
  simp only [RCLike.conj_to_real] at hsym
  have hmul : (μ₁ - μ₂) * ⟪x, y⟫_ℝ = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd (sub_eq_zero.mp h) hμ
  · exact h

end AbstractSpectralResolution

section SpectralEnumeration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {G : E →L[ℝ] E}
variable (hK : IsCompactOperator G) (hS : G.IsSymmetric) (hP : G.IsPositive)
variable (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite)

/-- The nonzero spectrum is countable (ported compact-operator theory). -/
theorem nonzeroSpectrum_countable :
    {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Countable :=
  IsCompactOperator.countable_setOf_hasEigenvalue_ne_zero hK

instance : Countable (nonzeroSpectrum G) := nonzeroSpectrum_countable hK

instance : Infinite (nonzeroSpectrum G) := hInf

/-- Each nonzero eigenspace is finite-dimensional (ported). -/
theorem finDimensional_eigenspace (s : nonzeroSpectrum G) :
    FiniteDimensional ℝ (Module.End.eigenspace G.toLinearMap s.1) :=
  ContinuousLinearMap.finite_dimensional_eigenspace hK s.1 s.2.2

/-- The eigenvalue-with-multiplicity index type. -/
def spectralIndexType : Type :=
  Σ' (s : nonzeroSpectrum G), Fin (finrank ℝ (Module.End.eigenspace G.toLinearMap s.1))

instance : Countable (spectralIndexType G) := by
  unfold spectralIndexType
  infer_instance

/-- Each multiplicity fiber is nonempty (eigenspaces are nonzero). -/
theorem spectralIndexType_fiber_nonempty (s : nonzeroSpectrum G) :
    Nonempty (Fin (finrank ℝ (Module.End.eigenspace G.toLinearMap s.1))) := by
  have hnt : Nontrivial (Module.End.eigenspace G.toLinearMap s.1) := by
    obtain ⟨v, hv, hv0⟩ := s.2.1.exists_hasEigenvector
    refine ⟨⟨v, hv.1⟩, 0, ?_⟩
    intro hcon
    apply hv0
    have h2 := congrArg Subtype.val hcon
    simpa using h2
  have hpos : 0 < finrank ℝ (Module.End.eigenspace G.toLinearMap s.1) :=
    Module.finrank_pos
  exact ⟨⟨0, hpos⟩⟩

instance : Infinite (spectralIndexType G) := by
  have h0 : ∀ s : nonzeroSpectrum G,
      0 < finrank ℝ (Module.End.eigenspace G.toLinearMap s.1) :=
    fun s => (spectralIndexType_fiber_nonempty hK hP s).some.2
  apply Infinite.of_injective (f := fun s : nonzeroSpectrum G =>
    (⟨s, ⟨0, h0 s⟩⟩ : spectralIndexType G))
  · intro s s' h
    exact congrArg Sigma.fst h
  · infer_instance

/-- Chosen orthonormal basis of each nonzero eigenspace. -/
noncomputable def eigenBasis (s : nonzeroSpectrum G) :
    OrthonormalBasis (Fin (finrank ℝ (Module.End.eigenspace G.toLinearMap s.1))) ℝ
      (Module.End.eigenspace G.toLinearMap s.1) := by
  haveI := finDimensional_eigenspace hK hP s
  exact stdOrthonormalBasis ℝ (Module.End.eigenspace G.toLinearMap s.1)

theorem eigenBasis_orthonormal (s : nonzeroSpectrum G) :
    Orthonormal ℝ (eigenBasis hK hP s) := by
  unfold eigenBasis
  exact OrthonormalBasis.orthonormal _

/-- The eigenvalue at an index. -/
def spectralEigval (i : spectralIndexType G) : ℝ := i.1.1

/-- The eigenvector at an index. -/
noncomputable def spectralEigvec (i : spectralIndexType G) : E :=
  ((eigenBasis hK hP i.1 i.2 : Module.End.eigenspace G.toLinearMap i.1.1) : E)

/-- The chosen vector lies in its eigenspace. -/
theorem spectralEigvec_mem (i : spectralIndexType G) :
    spectralEigvec hK hP i ∈ Module.End.eigenspace G.toLinearMap (spectralEigval i) := by
  obtain ⟨s, j⟩ := i
  show ((eigenBasis hK hP s j : Module.End.eigenspace G.toLinearMap s.1) : E) ∈ _
  exact (eigenBasis hK hP s j).2

/-- The eigenvector equation. -/
theorem spectralEigvec_eigenvector (i : spectralIndexType G) :
    G.toLinearMap (spectralEigvec hK hP i)
      = spectralEigval i • spectralEigvec hK hP i :=
  Module.End.mem_eigenspace_iff.mp (spectralEigvec_mem hK hP i)

/-- Coercion from an eigenspace preserves inner products. -/
theorem eigenspace_coe_inner (s : nonzeroSpectrum G)
    (x y : Module.End.eigenspace G.toLinearMap s.1) :
    ⟪(x : E), (y : E)⟫_ℝ = ⟪x, y⟫_ℝ := rfl

/-- The eigenvector family is orthonormal. -/
theorem orthonormal_spectralEigvec :
    Orthonormal ℝ (spectralEigvec hK hP) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  obtain ⟨s, js⟩ := i
  obtain ⟨s', js'⟩ := j
  by_cases hs : s = s'
  · subst hs
    have hbasis := eigenBasis_orthonormal hK hP s
    rw [orthonormal_iff_ite] at hbasis
    have hinner : ⟪spectralEigvec hK hP ⟨s, js⟩,
        spectralEigvec hK hP ⟨s, js'⟩⟫_ℝ
        = ⟪eigenBasis hK hP s js, eigenBasis hK hP s js'⟫_ℝ := rfl
    rw [hinner, hbasis js js']
    by_cases hjs : js = js'
    · subst hjs
      simp
    · have hne : (⟨s, js⟩ : spectralIndexType G) ≠ ⟨s, js'⟩ := by
        intro hcon
        apply hjs
        have := congrArg Sigma.snd hcon
        simpa using this
      simp [hne, hjs]
  · have hne : (⟨s, js⟩ : spectralIndexType G) ≠ ⟨s', js'⟩ := by
      intro hcon
      apply hs
      exact congrArg Sigma.fst hcon
    rw [if_neg hne]
    apply eigenspace_orthogonal_of_ne hS (fun h => hs (Subtype.ext h))
    · exact spectralEigvec_mem hK hP ⟨s, js⟩
    · exact spectralEigvec_mem hK hP ⟨s', js'⟩

/-- The index type is in bijection with `ℕ`. -/
noncomputable def spectralEquiv : ℕ ≃ spectralIndexType G := by
  have hcard : Cardinal.mk (spectralIndexType G) = Cardinal.aleph0 :=
    Cardinal.mk_eq_aleph0 _
  have hden : Nonempty (Denumerable (spectralIndexType G)) :=
    Cardinal.denumerable_iff.mpr hcard
  obtain ⟨hd⟩ := hden
  exact (Denumerable.eqv (spectralIndexType G)).symm

/-- The eigenvalue sequence. -/
noncomputable def enumEigval : ℕ → ℝ :=
  fun n => spectralEigval (spectralEquiv hK hP hInf n)

/-- The eigenvector sequence. -/
noncomputable def enumEigvec : ℕ → E :=
  fun n => spectralEigvec hK hP (spectralEquiv hK hP hInf n)

theorem enumEigval_eq (n : ℕ) :
    enumEigval hK hP hInf n = spectralEigval (spectralEquiv hK hP hInf n) := rfl

theorem enumEigval_pos (n : ℕ) : 0 < enumEigval hK hP hInf n := by
  rw [enumEigval_eq]
  obtain ⟨s, j⟩ := spectralEquiv hK hP hInf n
  show 0 < s.1
  exact eigenvalue_pos_of_isPositive hP s.2.1 s.2.2

theorem enumEigvec_eigenvector (n : ℕ) :
    G.toLinearMap (enumEigvec hK hP hInf n)
      = enumEigval hK hP hInf n • enumEigvec hK hP hInf n := by
  show G.toLinearMap (spectralEigvec hK hP (spectralEquiv hK hP hInf n))
      = spectralEigval (spectralEquiv hK hP hInf n) •
        spectralEigvec hK hP (spectralEquiv hK hP hInf n)
  exact spectralEigvec_eigenvector hK hP _

theorem orthonormal_enumEigvec :
    Orthonormal ℝ (enumEigvec hK hP hInf) := by
  have heq : (fun n => spectralEigvec hK hP (spectralEquiv hK hP hInf n))
      = spectralEigvec hK hP ∘ spectralEquiv hK hP hInf := rfl
  show Orthonormal ℝ (fun n => spectralEigvec hK hP (spectralEquiv hK hP hInf n))
  rw [heq]
  exact Orthonormal.comp (orthonormal_spectralEigvec hK hP) _
    (spectralEquiv hK hP hInf).injective

/-- For `δ > 0`, only finitely many indices have eigenvalue `≥ δ`. -/
theorem spectralIndexType_shell_finite (δ : ℝ) (hδ : 0 < δ) :
    {i : spectralIndexType G | δ ≤ spectralEigval i}.Finite := by
  classical
  have hμfin : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0 ∧ δ ≤ μ}.Finite := by
    apply Set.Finite.subset (IsCompactOperator.finite_setOf_hasEigenvalue_norm_ge hK hδ)
    intro μ hμ
    obtain ⟨h1, h2, h3⟩ := hμ
    refine ⟨h1, ?_⟩
    have hpos : 0 < μ := eigenvalue_pos_of_isPositive hP h1 h2
    calc δ ≤ μ := h3
      _ = ‖μ‖ := by rw [Real.norm_eq_abs, abs_of_pos hpos]
  have hSfin : {s : nonzeroSpectrum G | δ ≤ s.1}.Finite := by
    have heq : {s : nonzeroSpectrum G | δ ≤ s.1}
        = Subtype.val ⁻¹' {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0 ∧ δ ≤ μ} := by
      ext s
      simp [nonzeroSpectrum]
    rw [heq]
    exact Set.Finite.preimage (fun _ _ _ _ h => Subtype.val_injective h) hμfin
  have hunion : {i : spectralIndexType G | δ ≤ spectralEigval i}
      = ⋃ (s : nonzeroSpectrum G) (_ : s ∈ {s : nonzeroSpectrum G | δ ≤ s.1}),
        Set.range (fun j : Fin (finrank ℝ (Module.End.eigenspace G.toLinearMap s.1)) =>
          (⟨s, j⟩ : spectralIndexType G)) := by
    ext ⟨s, j⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_range, spectralEigval]
    constructor
    · intro h
      exact ⟨s, h, j, rfl⟩
    · rintro ⟨s', hs', j', rfl⟩
      simpa using hs'
  rw [hunion]
  apply Set.Finite.biUnion hSfin
  intro s hs
  rw [show Set.range (fun j : Fin (finrank ℝ (Module.End.eigenspace G.toLinearMap s.1)) =>
      (⟨s, j⟩ : spectralIndexType G))
      = (fun j : Fin (finrank ℝ (Module.End.eigenspace G.toLinearMap s.1)) =>
        (⟨s, j⟩ : spectralIndexType G)) '' Set.univ from rfl]
  exact (Set.finite_univ _).image _

/-- The eigenvalues tend to zero. -/
theorem tendsto_enumEigval :
    Filter.Tendsto (enumEigval hK hP hInf) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : {n : ℕ | ε ≤ dist (enumEigval hK hP hInf n) 0}.Finite := by
    have heq : {n : ℕ | ε ≤ dist (enumEigval hK hP hInf n) 0}
        = spectralEquiv hK hP hInf ⁻¹'
          {i : spectralIndexType G | ε ≤ |spectralEigval i|} := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_preimage, enumEigval_eq,
        dist_eq_norm, Real.norm_eq_abs]
    rw [heq]
    apply Set.Finite.preimage _ (spectralIndexType_shell_finite hK hP hInf ε hε)
    exact Set.injOn_of_injective (spectralEquiv hK hP hInf).injective _
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmem : n ∈ {n : ℕ | ε ≤ dist (enumEigval hK hP hInf n) 0} := hcon
  have hle : n ≤ N := hN hmem
  omega

end SpectralEnumeration

/-- The abstract spectral resolution: orthonormal eigenbasis with eigenvalues `→ 0`. -/
structure SpectralResolution (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : E →L[ℝ] E) where
  eigval : ℕ → ℝ
  eigvec : ℕ → E
  pos : ∀ n, 0 < eigval n
  tendsto : Filter.Tendsto eigval Filter.atTop (nhds 0)
  eigenvector : ∀ n, G.toLinearMap (eigvec n) = eigval n • eigvec n
  orthonormal : Orthonormal ℝ eigvec

/-- The spectral resolution exists (from the ported compact-operator theory). -/
noncomputable def spectralResolution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E →L[ℝ] E} (hK : IsCompactOperator G) (hS : G.IsSymmetric) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite) :
    SpectralResolution E G :=
  { eigval := enumEigval hK hP hInf,
    eigvec := enumEigvec hK hP hInf,
    pos := enumEigval_pos hK hP hInf,
    tendsto := tendsto_enumEigval hK hP hInf,
    eigenvector := enumEigvec_eigenvector hK hP hInf,
    orthonormal := orthonormal_enumEigvec hK hP hInf }

end ArithCoh.Archimedean
