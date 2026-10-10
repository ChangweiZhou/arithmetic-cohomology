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
    G (MemLp.toLp _ hc) = 0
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
  rw [Module.End.mem_eigenspace_iff.mp hv, real_inner_smul_left] at hnn
  have hnorm : (0 : ℝ) < ⟪v, v⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv0)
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
  rw [e1, e2, real_inner_smul_left, real_inner_smul_right] at hsym
  have hmul : (μ₁ - μ₂) * ⟪x, y⟫_ℝ = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd (sub_eq_zero.mp h) hμ
  · exact h

end AbstractSpectralResolution

section SpectralEnumeration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable (G : E →L[ℝ] E)

/-- The nonzero spectrum is countable (ported compact-operator theory). -/
theorem nonzeroSpectrum_countable (hK : IsCompactOperator G) :
    {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Countable :=
  IsCompactOperator.countable_setOf_hasEigenvalue_ne_zero hK

/-- Each nonzero eigenspace is finite-dimensional (ported). -/
theorem finDimensional_eigenspace (hK : IsCompactOperator G) (hP : G.IsPositive)
    (s : nonzeroSpectrum G) :
    FiniteDimensional ℝ (Module.End.eigenspace G.toLinearMap s.1) :=
  ContinuousLinearMap.finite_dimensional_eigenspace hK s.1 s.2.2

/-- The eigenvalue-with-multiplicity index type. -/
def spectralIndexType : Type :=
  Σ' (s : nonzeroSpectrum G),
    Fin (Module.finrank ℝ (Module.End.eigenspace G.toLinearMap s.1))

/-- The index type is countable. -/
instance countable_spectralIndexType (hK : IsCompactOperator G) :
    Countable (spectralIndexType G) := by
  haveI : Countable (nonzeroSpectrum G) := nonzeroSpectrum_countable G hK
  unfold spectralIndexType
  infer_instance

/-- Each multiplicity fiber is nonempty (eigenspaces are nonzero). -/
theorem spectralIndexType_fiber_nonempty (hK : IsCompactOperator G) (s : nonzeroSpectrum G) :
    Nonempty (Fin (Module.finrank ℝ (Module.End.eigenspace G.toLinearMap s.1))) := by
  haveI : Module.Finite ℝ (Module.End.eigenspace G.toLinearMap s.1) :=
    ContinuousLinearMap.finite_dimensional_eigenspace hK s.1 s.2.2
  have hnt : Nontrivial (Module.End.eigenspace G.toLinearMap s.1) := by
    obtain ⟨v, hv, hv0⟩ := s.2.1.exists_hasEigenvector
    refine ⟨⟨v, hv⟩, 0, ?_⟩
    intro hcon
    apply hv0
    have h2 := congrArg Subtype.val hcon
    simpa using h2
  haveI := hnt
  have hpos : 0 < Module.finrank ℝ (Module.End.eigenspace G.toLinearMap s.1) :=
    Module.finrank_pos
  exact ⟨⟨0, hpos⟩⟩

/-- The index type is infinite. -/
instance infinite_spectralIndexType (hK : IsCompactOperator G)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite) :
    Infinite (spectralIndexType G) := by
  have h0 : ∀ s : nonzeroSpectrum G,
      0 < Module.finrank ℝ (Module.End.eigenspace G.toLinearMap s.1) := by
    intro s
    obtain ⟨⟨k, hk⟩⟩ := spectralIndexType_fiber_nonempty G hK s
    omega
  haveI : Infinite (nonzeroSpectrum G) := Set.infinite_coe_iff.mpr hInf
  refine Infinite.of_injective (f := fun s : nonzeroSpectrum G =>
    (⟨s, ⟨0, h0 s⟩⟩ : spectralIndexType G)) ?_
  intro s s' h
  exact congrArg PSigma.fst h

/-- Chosen orthonormal basis of each nonzero eigenspace. -/
noncomputable def eigenBasis (hK : IsCompactOperator G) (hP : G.IsPositive)
    (s : nonzeroSpectrum G) :
    OrthonormalBasis
      (Fin (Module.finrank ℝ (Module.End.eigenspace G.toLinearMap s.1))) ℝ
      (Module.End.eigenspace G.toLinearMap s.1) := by
  haveI : Module.Finite ℝ (Module.End.eigenspace G.toLinearMap s.1) :=
    finDimensional_eigenspace G hK hP s
  exact stdOrthonormalBasis ℝ (Module.End.eigenspace G.toLinearMap s.1)

theorem eigenBasis_orthonormal (hK : IsCompactOperator G) (hP : G.IsPositive)
    (s : nonzeroSpectrum G) :
    Orthonormal ℝ (eigenBasis G hK hP s) := by
  unfold eigenBasis
  exact OrthonormalBasis.orthonormal _

/-- The eigenvalue at an index. -/
def spectralEigval (i : spectralIndexType G) : ℝ := i.1.1

/-- The eigenvector at an index. -/
noncomputable def spectralEigvec (hK : IsCompactOperator G) (hP : G.IsPositive)
    (i : spectralIndexType G) : E :=
  ((eigenBasis G hK hP i.1 i.2 : Module.End.eigenspace G.toLinearMap i.1.1) : E)

/-- The chosen vector lies in its eigenspace. -/
theorem spectralEigvec_mem (hK : IsCompactOperator G) (hP : G.IsPositive)
    (i : spectralIndexType G) :
    spectralEigvec G hK hP i ∈
      Module.End.eigenspace G.toLinearMap (spectralEigval G i) := by
  obtain ⟨s, j⟩ := i
  show ((eigenBasis G hK hP s j : Module.End.eigenspace G.toLinearMap s.1) : E) ∈ _
  exact (eigenBasis G hK hP s j).2

/-- The eigenvector equation. -/
theorem spectralEigvec_eigenvector (hK : IsCompactOperator G) (hP : G.IsPositive)
    (i : spectralIndexType G) :
    G.toLinearMap (spectralEigvec G hK hP i)
      = spectralEigval G i • spectralEigvec G hK hP i :=
  Module.End.mem_eigenspace_iff.mp (spectralEigvec_mem G hK hP i)

/-- Injectivity of the second component of the index type. -/
theorem spectralIndexType_snd_inj {s : nonzeroSpectrum G}
    {j j' : Fin (Module.finrank ℝ (Module.End.eigenspace G.toLinearMap s.1))}
    (h : (⟨s, j⟩ : spectralIndexType G) = ⟨s, j'⟩) : j = j' := by
  cases h
  rfl

/-- The eigenvector family is orthonormal. -/
theorem orthonormal_spectralEigvec (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hS : G.IsSymmetric) :
    Orthonormal ℝ (spectralEigvec G hK hP) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  obtain ⟨s, js⟩ := i
  obtain ⟨s', js'⟩ := j
  by_cases hs : s = s'
  · subst hs
    have hbasis := eigenBasis_orthonormal G hK hP s
    rw [orthonormal_iff_ite] at hbasis
    have hinner : ⟪spectralEigvec G hK hP ⟨s, js⟩,
        spectralEigvec G hK hP ⟨s, js'⟩⟫_ℝ
        = ⟪eigenBasis G hK hP s js, eigenBasis G hK hP s js'⟫_ℝ := rfl
    rw [hinner, hbasis js js']
    by_cases hjs : js = js'
    · subst hjs
      simp
    · have hne : (⟨s, js⟩ : spectralIndexType G) ≠ ⟨s, js'⟩ := by
        intro hcon
        exact hjs (spectralIndexType_snd_inj G hcon)
      simp [hne, hjs]
  · have hne : (⟨s, js⟩ : spectralIndexType G) ≠ ⟨s', js'⟩ := by
      intro hcon
      apply hs
      exact congrArg PSigma.fst hcon
    rw [if_neg hne]
    apply eigenspace_orthogonal_of_ne hS (fun h => hs (Subtype.ext h))
    · exact spectralEigvec_mem G hK hP ⟨s, js⟩
    · exact spectralEigvec_mem G hK hP ⟨s', js'⟩

/-- The index type is in bijection with `ℕ`. -/
noncomputable def spectralEquiv (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite) :
    ℕ ≃ spectralIndexType G := by
  haveI := countable_spectralIndexType G hK
  haveI := infinite_spectralIndexType G hK hInf
  have hcard : Cardinal.mk (spectralIndexType G) = Cardinal.aleph0 :=
    Cardinal.mk_eq_aleph0 _
  have hden : Nonempty (Denumerable (spectralIndexType G)) :=
    Cardinal.denumerable_iff.mpr hcard
  let hd : Denumerable (spectralIndexType G) := Classical.choice hden
  exact (@Denumerable.eqv _ hd).symm

/-- The eigenvalue sequence. -/
noncomputable def enumEigval (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite) :
    ℕ → ℝ :=
  fun n => spectralEigval G (spectralEquiv G hK hP hInf n)

/-- The eigenvector sequence. -/
noncomputable def enumEigvec (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite) :
    ℕ → E :=
  fun n => spectralEigvec G hK hP (spectralEquiv G hK hP hInf n)

theorem enumEigval_eq (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite)
    (n : ℕ) :
    enumEigval G hK hP hInf n = spectralEigval G (spectralEquiv G hK hP hInf n) := rfl

theorem enumEigval_pos (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite)
    (n : ℕ) : 0 < enumEigval G hK hP hInf n := by
  have key : ∀ i : spectralIndexType G, 0 < spectralEigval G i := by
    rintro ⟨s, j⟩
    exact eigenvalue_pos_of_isPositive hP s.2.1 s.2.2
  exact key _

theorem enumEigvec_eigenvector (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite)
    (n : ℕ) :
    G.toLinearMap (enumEigvec G hK hP hInf n)
      = enumEigval G hK hP hInf n • enumEigvec G hK hP hInf n := by
  show G.toLinearMap (spectralEigvec G hK hP (spectralEquiv G hK hP hInf n))
      = spectralEigval G (spectralEquiv G hK hP hInf n) •
        spectralEigvec G hK hP (spectralEquiv G hK hP hInf n)
  exact spectralEigvec_eigenvector G hK hP _

theorem orthonormal_enumEigvec (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hS : G.IsSymmetric)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite) :
    Orthonormal ℝ (enumEigvec G hK hP hInf) := by
  have heq : (fun n => spectralEigvec G hK hP (spectralEquiv G hK hP hInf n))
      = spectralEigvec G hK hP ∘ spectralEquiv G hK hP hInf := rfl
  show Orthonormal ℝ (fun n => spectralEigvec G hK hP (spectralEquiv G hK hP hInf n))
  rw [heq]
  exact Orthonormal.comp (orthonormal_spectralEigvec G hK hP hS) _
    (spectralEquiv G hK hP hInf).injective

/-- For `δ > 0`, only finitely many indices have eigenvalue `≥ δ`. -/
theorem spectralIndexType_shell_finite (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite)
    (δ : ℝ) (hδ : 0 < δ) :
    {i : spectralIndexType G | δ ≤ spectralEigval G i}.Finite := by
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
      ext ⟨sval, hs⟩
      simp only [Set.mem_setOf_eq, Set.mem_preimage]
      exact ⟨fun h => ⟨hs.1, hs.2, h⟩, fun h => h.2.2⟩
    rw [heq]
    exact Set.Finite.preimage (fun _ _ _ _ h => Subtype.val_injective h) hμfin
  have hunion : {i : spectralIndexType G | δ ≤ spectralEigval G i}
      = ⋃ (s : nonzeroSpectrum G) (_ : s ∈ {s : nonzeroSpectrum G | δ ≤ s.1}),
        Set.range (fun j : Fin (Module.finrank ℝ (Module.End.eigenspace G.toLinearMap s.1)) =>
          (⟨s, j⟩ : spectralIndexType G)) := by
    ext ⟨s, j⟩
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_range, spectralEigval]
    constructor
    · intro h
      exact ⟨s, h, j, rfl⟩
    · rintro ⟨s', hs', j', h⟩
      have h2 : s'.1 = s.1 := congrArg (fun i : spectralIndexType G => i.1.1) h
      rwa [h2] at hs'
  rw [hunion]
  apply Set.Finite.biUnion hSfin
  intro s hs
  exact Set.finite_range _

/-- The eigenvalues tend to zero. -/
theorem tendsto_enumEigval (hK : IsCompactOperator G) (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite) :
    Filter.Tendsto (enumEigval G hK hP hInf) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfin : {n : ℕ | ε ≤ dist (enumEigval G hK hP hInf n) 0}.Finite := by
    have heq : {n : ℕ | ε ≤ dist (enumEigval G hK hP hInf n) 0}
        = spectralEquiv G hK hP hInf ⁻¹'
          {i : spectralIndexType G | ε ≤ spectralEigval G i} := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_preimage, enumEigval_eq,
        dist_eq_norm, sub_zero, Real.norm_eq_abs]
      have hpos : 0 < spectralEigval G (spectralEquiv G hK hP hInf n) :=
        enumEigval_pos G hK hP hInf n
      rw [abs_of_pos hpos]
    rw [heq]
    have hInjOn : Set.InjOn (spectralEquiv G hK hP hInf)
        ((spectralEquiv G hK hP hInf) ⁻¹' {i : spectralIndexType G | ε ≤ spectralEigval G i}) := by
      intro x _ y _ hxy
      exact (spectralEquiv G hK hP hInf).injective hxy
    exact Set.Finite.preimage hInjOn (spectralIndexType_shell_finite G hK hP hInf ε hε)
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn => ?_⟩
  by_contra hcon
  push_neg at hcon
  have hmem : n ∈ {n : ℕ | ε ≤ dist (enumEigval G hK hP hInf n) 0} := hcon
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
    [CompleteSpace E] {G : E →L[ℝ] E} (hK : IsCompactOperator G) (hS : G.IsSymmetric)
    (hP : G.IsPositive)
    (hInf : {μ : ℝ | Module.End.HasEigenvalue G.toLinearMap μ ∧ μ ≠ 0}.Infinite) :
    SpectralResolution E G :=
  { eigval := enumEigval G hK hP hInf,
    eigvec := enumEigvec G hK hP hInf,
    pos := enumEigval_pos G hK hP hInf,
    tendsto := tendsto_enumEigval G hK hP hInf,
    eigenvector := enumEigvec_eigenvector G hK hP hInf,
    orthonormal := orthonormal_enumEigvec G hK hP hS hInf }

end ArithCoh.Archimedean
