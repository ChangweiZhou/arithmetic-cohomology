module

public import RequestProject.Jorgenson.Surface.PaperJTransfer
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedZetaDeterminant

/-!
# Atlas independence, spectral layer: the AtlasPort spectral invariants depend only on the
resolvent multiplicities

For two arbitrary AtlasPort data sets `(𝔛₁, P₁, A₁, H₁)` and `(𝔛₂, P₂, A₂, H₂)` (possibly on
different spaces, atlases, partitions), suppose the weak resolvents
`complexFibreIntegratedWeakResolvent` have eigenspaces of the same dimension at every `μ`
(`ResolventFinrankMatch`). Then:

* the eigenbasis index types are equivalent compatibly with the eigenvalues
  (`resolventBasisIndexEquiv`), hence so are the positive and zero index sets;
* the spectral zeta functions agree on a punctured half plane containing `0`
  (`spectralZeta_eqOn_of_finrankMatch`);
* `ζ'(0)`, the ζ-determinant, `log det`, `ζ(0)`, `det (c • Δ)` for every `c > 0`, the paper's
  `paperLogDet`, the Weyl volume `vol` (through the pole at `1`), and the number of zero modes
  coincide.

`ResolventUnitarilyEquivalent` (a unitary `U` between the two genuine L² completions with
`U ∘ R₁ = R₂ ∘ U`) implies `ResolventFinrankMatch` (`finrankMatch_of_unitary`).
-/

@[expose] public noncomputable section

open Complex Filter Topology Set

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.AtlasIndependence

open PaperJ

variable {𝔐₁ : Type} [TopologicalSpace 𝔐₁] [CompactSpace 𝔐₁] [T2Space 𝔐₁] (𝔛₁ : LineAtlas 𝔐₁)
  (P₁ : ComplexFibreFiniteFramePartition 𝔛₁) (A₁ : ComplexFibreSmoothAreaDensity 𝔛₁)
  (H₁ : ComplexFibreSmoothLineCoefficientMetric 𝔛₁)
  {𝔐₂ : Type} [TopologicalSpace 𝔐₂] [CompactSpace 𝔐₂] [T2Space 𝔐₂] (𝔛₂ : LineAtlas 𝔐₂)
  (P₂ : ComplexFibreFiniteFramePartition 𝔛₂) (A₂ : ComplexFibreSmoothAreaDensity 𝔛₂)
  (H₂ : ComplexFibreSmoothLineCoefficientMetric 𝔛₂)

/-- The weak resolvents of the two data have eigenspaces of equal dimension at every `μ`. -/
def ResolventFinrankMatch : Prop :=
  ∀ μ : ℂ, Module.finrank ℂ (complexFibreIntegratedResolventEigenspace 𝔛₁ P₁ A₁ H₁ μ) =
    Module.finrank ℂ (complexFibreIntegratedResolventEigenspace 𝔛₂ P₂ A₂ H₂ μ)

/-- The weak resolvents are unitarily equivalent: a linear isometric equivalence of the genuine
L² completions intertwining them. -/
def ResolventUnitarilyEquivalent : Prop :=
  ∃ U : ComplexFibreLineL2 𝔛₁ P₁ A₁ H₁ ≃ₗᵢ[ℂ] ComplexFibreLineL2 𝔛₂ P₂ A₂ H₂,
    ∀ x, U (complexFibreIntegratedWeakResolvent 𝔛₁ P₁ A₁ H₁ x) =
      complexFibreIntegratedWeakResolvent 𝔛₂ P₂ A₂ H₂ (U x)

/-- A unitary intertwining the resolvents maps eigenspaces onto eigenspaces. -/
theorem finrankMatch_of_unitary
    (h : ResolventUnitarilyEquivalent 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂) :
    ResolventFinrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ := by
  obtain ⟨U, hU⟩ := h
  intro μ
  let V₁ := complexFibreIntegratedResolventEigenspace 𝔛₁ P₁ A₁ H₁ μ
  let V₂ := complexFibreIntegratedResolventEigenspace 𝔛₂ P₂ A₂ H₂ μ
  have hmap : V₁.map (U.toLinearEquiv.toLinearMap) = V₂ := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : complexFibreIntegratedWeakResolvent 𝔛₁ P₁ A₁ H₁ x = μ • x :=
        Module.End.mem_eigenspace_iff.mp hx
      apply Module.End.mem_eigenspace_iff.mpr
      change complexFibreIntegratedWeakResolvent 𝔛₂ P₂ A₂ H₂ (U x) = μ • U x
      rw [← hU, hx', map_smul]
    · intro y hy
      have hy' : complexFibreIntegratedWeakResolvent 𝔛₂ P₂ A₂ H₂ y = μ • y :=
        Module.End.mem_eigenspace_iff.mp hy
      refine ⟨U.symm y, ?_, by simp⟩
      apply Module.End.mem_eigenspace_iff.mpr
      change complexFibreIntegratedWeakResolvent 𝔛₁ P₁ A₁ H₁ (U.symm y) = μ • U.symm y
      apply U.injective
      rw [hU, map_smul, LinearIsometryEquiv.apply_symm_apply, hy']
  change Module.finrank ℂ V₁ = Module.finrank ℂ V₂
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq U.toLinearEquiv V₁).symm

/-- The common punctured half plane of holomorphy. -/
def commonExponent : ℝ := min (heatExponent 𝔛₁ P₁ A₁ H₁) (heatExponent 𝔛₂ P₂ A₂ H₂)

theorem commonExponent_pos : 0 < commonExponent 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ :=
  lt_min (heatExponent_pos 𝔛₁ P₁ A₁ H₁) (heatExponent_pos 𝔛₂ P₂ A₂ H₂)

section Match

variable (h : ResolventFinrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂)
include h

/-- The eigenbasis index types correspond. -/
def resolventBasisIndexEquiv :
    ComplexFibreIntegratedResolventBasisIndex 𝔛₁ P₁ A₁ H₁ ≃
      ComplexFibreIntegratedResolventBasisIndex 𝔛₂ P₂ A₂ H₂ :=
  Equiv.sigmaCongrRight fun μ => finCongr (h μ)

theorem resolventBasisIndexEquiv_fst (i : ComplexFibreIntegratedResolventBasisIndex 𝔛₁ P₁ A₁ H₁) :
    (resolventBasisIndexEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h i).1 = i.1 := rfl

theorem eigenvalue_resolventBasisIndexEquiv
    (i : ComplexFibreIntegratedResolventBasisIndex 𝔛₁ P₁ A₁ H₁) :
    complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₂ P₂ A₂ H₂
        (resolventBasisIndexEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h i) =
      complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁ i := rfl

/-- The positive spectra correspond, eigenvalue by eigenvalue. -/
def positiveIndexEquiv :
    HeatZetaBridge.PositiveIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁) ≃
      HeatZetaBridge.PositiveIndex
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₂ P₂ A₂ H₂) :=
  (resolventBasisIndexEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h).subtypeEquiv fun _ => Iff.rfl

/-- The zero modes correspond. -/
def zeroIndexEquiv :
    HeatZetaBridge.ZeroIndex (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁) ≃
      HeatZetaBridge.ZeroIndex
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₂ P₂ A₂ H₂) :=
  (resolventBasisIndexEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h).subtypeEquiv fun _ => Iff.rfl

theorem zeroModes_card_eq :
    Nat.card (HeatZetaBridge.ZeroIndex
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₁ P₁ A₁ H₁)) =
      Nat.card (HeatZetaBridge.ZeroIndex
        (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₂ P₂ A₂ H₂)) :=
  Nat.card_congr (zeroIndexEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h)

/-- The Dirichlet series agree on `Re s > 1`. -/
theorem spectralZeta_eq_of_finrankMatch {s : ℂ} (hs : 1 < s.re) :
    complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁ s =
      complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂ s := by
  rw [complexFibreIntegratedSpectralZeta_eq_tsum 𝔛₁ P₁ A₁ H₁ hs,
    complexFibreIntegratedSpectralZeta_eq_tsum 𝔛₂ P₂ A₂ H₂ hs]
  exact ((positiveIndexEquiv 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h).tsum_eq
    (fun i => (complexFibreIntegratedResolventBasisLaplacianEigenvalue 𝔛₂ P₂ A₂ H₂ i.val : ℂ) ^
      (-s)))

/-- The continued spectral zeta functions agree on `{Re s > −ε} \ {1}`. -/
theorem spectralZeta_eqOn_of_finrankMatch :
    EqOn (complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁)
      (complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂)
      (puncturedHalfPlane (commonExponent 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂)) :=
  eqOn_puncturedHalfPlane (commonExponent_pos 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂)
    ((complexFibreIntegratedSpectralZeta_differentiableOn 𝔛₁ P₁ A₁ H₁).mono
      (puncturedHalfPlane_mono (min_le_left _ _)))
    ((complexFibreIntegratedSpectralZeta_differentiableOn 𝔛₂ P₂ A₂ H₂).mono
      (puncturedHalfPlane_mono (min_le_right _ _)))
    (fun _ hs => spectralZeta_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h hs)

theorem spectralZeta_eventuallyEq_zero :
    complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁ =ᶠ[𝓝 0]
      complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂ :=
  eventuallyEq_zero_of_eqOn (commonExponent_pos 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂)
    (spectralZeta_eqOn_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h)

theorem spectralZeta_deriv_zero_eq :
    deriv (complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁) 0 =
      deriv (complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂) 0 :=
  (spectralZeta_eventuallyEq_zero 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h).deriv_eq

theorem spectralZeta_zero_eq :
    complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁ 0 =
      complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂ 0 :=
  (spectralZeta_eventuallyEq_zero 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h).eq_of_nhds

/-- **The ζ-determinant is determined by the resolvent multiplicities.** -/
theorem zetaDeterminant_eq_of_finrankMatch :
    complexFibreIntegratedZetaDeterminant 𝔛₁ P₁ A₁ H₁ =
      complexFibreIntegratedZetaDeterminant 𝔛₂ P₂ A₂ H₂ := by
  unfold complexFibreIntegratedZetaDeterminant
  rw [spectralZeta_deriv_zero_eq 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h]

theorem logDet_eq_of_finrankMatch :
    Lemma62Surface.logDet 𝔛₁ P₁ A₁ H₁ = Lemma62Surface.logDet 𝔛₂ P₂ A₂ H₂ := by
  unfold Lemma62Surface.logDet
  rw [zetaDeterminant_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h]

theorem zetaZero_eq_of_finrankMatch :
    Lemma62Surface.zetaZero 𝔛₁ P₁ A₁ H₁ = Lemma62Surface.zetaZero 𝔛₂ P₂ A₂ H₂ := by
  have h1 := Lemma62Surface.zetaZero_eq 𝔛₁ P₁ A₁ H₁
  have h2 := Lemma62Surface.zetaZero_eq 𝔛₂ P₂ A₂ H₂
  rw [spectralZeta_zero_eq 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h, h2] at h1
  exact_mod_cast h1.symm

/-- The Weyl volume (the residue of ζ at `1`, times `π`) agrees. -/
theorem vol_eq_of_finrankMatch :
    Lemma62Surface.vol 𝔛₁ P₁ A₁ = Lemma62Surface.vol 𝔛₂ P₂ A₂ := by
  have hev : (fun s : ℂ => (s - 1) * complexFibreIntegratedSpectralZeta 𝔛₁ P₁ A₁ H₁ s) =ᶠ[𝓝[≠] 1]
      (fun s : ℂ => (s - 1) * complexFibreIntegratedSpectralZeta 𝔛₂ P₂ A₂ H₂ s) := by
    filter_upwards [eventuallyEq_one_of_eqOn (commonExponent_pos 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂)
      (spectralZeta_eqOn_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h)] with s hs
    rw [hs]
  have h1 := (complexFibreIntegratedSpectralZeta_pole_one 𝔛₁ P₁ A₁ H₁).congr' hev
  have h2 := complexFibreIntegratedSpectralZeta_pole_one 𝔛₂ P₂ A₂ H₂
  have hu := tendsto_nhds_unique h1 h2
  have hu' : (complexFibrePartitionHeatAreaIntegral 𝔛₁ P₁ A₁).re / Real.pi =
      (complexFibrePartitionHeatAreaIntegral 𝔛₂ P₂ A₂).re / Real.pi := by exact_mod_cast hu
  unfold Lemma62Surface.vol
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at hu'
  exact hu'

theorem structureConst_eq_of_finrankMatch :
    Lemma62Surface.structureConst 𝔛₁ P₁ A₁ H₁ = Lemma62Surface.structureConst 𝔛₂ P₂ A₂ H₂ := by
  unfold Lemma62Surface.structureConst
  rw [logDet_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h,
    vol_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h]

/-- `det (c • Δ)` agrees for every `c > 0`. -/
theorem scaledZetaDeterminant_eq_of_finrankMatch {c : ℝ} (hc : 0 < c) :
    scaledZetaDeterminant 𝔛₁ P₁ A₁ H₁ c = scaledZetaDeterminant 𝔛₂ P₂ A₂ H₂ c := by
  have h1 := log_scaledZetaDeterminant 𝔛₁ P₁ A₁ H₁ hc
  have h2 := log_scaledZetaDeterminant 𝔛₂ P₂ A₂ H₂ hc
  rw [logDet_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h,
    zetaZero_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h, ← h2] at h1
  exact Real.log_injOn_pos (scaledZetaDeterminant_pos _ _ _ _ _)
    (scaledZetaDeterminant_pos _ _ _ _ _) h1

/-- The paper-normalized `log det (4 • Δ)` agrees. -/
theorem paperLogDet_eq_of_finrankMatch :
    paperLogDet 𝔛₁ P₁ A₁ H₁ = paperLogDet 𝔛₂ P₂ A₂ H₂ := by
  unfold paperLogDet
  rw [scaledZetaDeterminant_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h paperFactor_pos]

/-- The paper's structure constant `c_{Δ,µ}` agrees. -/
theorem paperStructureConst_eq_of_finrankMatch :
    paperStructureConst 𝔛₁ P₁ A₁ H₁ = paperStructureConst 𝔛₂ P₂ A₂ H₂ := by
  unfold paperStructureConst
  rw [paperLogDet_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h,
    vol_eq_of_finrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂ h]

end Match

theorem ResolventFinrankMatch.symm (h : ResolventFinrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂) :
    ResolventFinrankMatch 𝔛₂ P₂ A₂ H₂ 𝔛₁ P₁ A₁ H₁ := fun μ => (h μ).symm

theorem ResolventFinrankMatch.trans {𝔐₃ : Type} [TopologicalSpace 𝔐₃] [CompactSpace 𝔐₃]
    [T2Space 𝔐₃] {𝔛₃ : LineAtlas 𝔐₃} {P₃ : ComplexFibreFiniteFramePartition 𝔛₃}
    {A₃ : ComplexFibreSmoothAreaDensity 𝔛₃} {H₃ : ComplexFibreSmoothLineCoefficientMetric 𝔛₃}
    (h : ResolventFinrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₂ P₂ A₂ H₂)
    (h' : ResolventFinrankMatch 𝔛₂ P₂ A₂ H₂ 𝔛₃ P₃ A₃ H₃) :
    ResolventFinrankMatch 𝔛₁ P₁ A₁ H₁ 𝔛₃ P₃ A₃ H₃ := fun μ => (h μ).trans (h' μ)

end ArithCoh.Archimedean.AtlasPort.AtlasIndependence
