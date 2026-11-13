import FaltingsR08CorollaryReduced
import FaltingsArakelovAdmissibleGreen

/-! # `ae_ne_zero` of `FaltingsR08XSigmaLevel`: a nonzero section is nonzero a.e.

Faltings 1984, Corollary to Theorem 3 (R06, Jensen step): the field `ae_ne_zero` of
`FaltingsR08XSigmaLevel` (rr/FaltingsR08CorollaryReduced.lean) asks that for every place `w` and
every nonzero coordinate vector `c`, the section `Σ_j c_j φ_j` (`φ_j = ‖1‖_{O(E)} · b_j`, `b` a
basis of `L(E_w)`) is nonzero `μ_w`-almost everywhere. Proved here, with no hypothesis beyond the
section variables of `FaltingsR08XSigmaLevel`.

* **`complexFibreAnalyticL_eq_zero_of_punctured`** (identity theorem on `X_σ` for every `L(D)`):
  on a preconnected `X_σ`, an element of `L(D)` whose chart coefficient vanishes on a punctured
  neighbourhood of one point is `0`. (Generalizes `complexFibreAnalyticL_eq_zero_of_eventuallyEq_zero`,
  which is for `L(0)` and a full neighbourhood; here the coefficients are only meromorphic.)
* **`complexFibreRRL_zeroSet_finite`**: on a compact connected `X_σ`, a nonzero `f ∈ L(D)` has
  finitely many zeros (values read in the canonical chart, `xSigmaEval`).
* **`xSigmaUnitary_comb_ae_ne_zero`**: for a basis `b` of `L(D)` and `c ≠ 0`,
  `Σ_j c_j ‖1‖_{O(D)} b_j ≠ 0` `μ_A`-a.e. (points are null: `arakelovGlobalAreaMeasure_singleton`).
* **`frrR08_xSigma_ae_ne_zero`**: exactly the field `ae_ne_zero` of `FaltingsR08XSigmaLevel`, for
  every `E`, `b`; and **`FaltingsR08XSigmaLevel.ofAe`**, the level without that field.
-/
noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Filter MeasureTheory Set Module
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance frrR08RealAePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Punctured vanishing of a chart coefficient of `f ∈ L(D)` transfers between charts. -/
theorem complexFibreRRL_punctured_transfer {D : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
    {x : ComplexRationalPoint C σ} {k l : I} (hk : x ∈ (φ k).source) (hl : x ∈ (φ l).source)
    (hx : ∀ᶠ z in 𝓝[≠] ((φ l) x), f.val l z = 0) :
    ∀ᶠ z in 𝓝[≠] ((φ k) x), f.val k z = 0 := by
  set T := (φ k).symm.trans (φ l)
  have hz : (φ k) x ∈ T.source := by
    refine ⟨(φ k).map_source hk, ?_⟩
    change (φ k).symm ((φ k) x) ∈ (φ l).source
    rw [(φ k).left_inv hk]
    exact hl
  have hTz : T ((φ k) x) = (φ l) x := by
    change (φ l) ((φ k).symm ((φ k) x)) = _
    rw [(φ k).left_inv hk]
  have hcont : Tendsto T (𝓝[≠] ((φ k) x)) (𝓝[≠] ((φ l) x)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (T.continuousAt hz).tendsto
      rw [hTz] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (T.open_source.mem_nhds hz), self_mem_nhdsWithin]
        with w hw hne
      intro h
      exact hne (T.injOn hw hz (h.trans hTz.symm))
  filter_upwards [nhdsWithin_le_nhds (T.open_source.mem_nhds hz), hcont.eventually hx]
    with w hw hw0
  rw [f.property.2.2.1 k l w hw]
  exact hw0

/-- **Identity theorem for `L(D)` on a preconnected `X_σ`**: if a chart coefficient of `f ∈ L(D)`
vanishes on a punctured neighbourhood of one point, then `f = 0`. -/
theorem complexFibreAnalyticL_eq_zero_of_punctured
    [PreconnectedSpace (ComplexRationalPoint C σ)] {D : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
    {q : ComplexRationalPoint C σ} {i : I} (hi : q ∈ (φ i).source)
    (h : ∀ᶠ z in 𝓝[≠] ((φ i) q), f.val i z = 0) : f = 0 := by
  classical
  let Z : Set (ComplexRationalPoint C σ) :=
    {x | ∃ k : I, x ∈ (φ k).source ∧ ∀ᶠ z in 𝓝[≠] ((φ k) x), f.val k z = 0}
  have hZopen : IsOpen Z := by
    rw [isOpen_iff_forall_mem_open]
    rintro x ⟨k, hk, hx⟩
    obtain ⟨V, hV, hVo, hxV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hx)
    refine ⟨(φ k).source ∩ (φ k) ⁻¹' V, ?_,
      (φ k).continuousOn.isOpen_inter_preimage (φ k).open_source hVo, ⟨hk, hxV⟩⟩
    rintro y ⟨hy, hyV⟩
    refine ⟨k, hy, ?_⟩
    by_cases hxy : y = x
    · subst hxy; exact hx
    · have hne : (φ k) y ≠ (φ k) x := fun h => hxy ((φ k).injOn hy hk h)
      refine nhdsWithin_le_nhds ?_
      filter_upwards [hVo.mem_nhds hyV, isOpen_compl_singleton.mem_nhds hne] with z hz hz'
      exact hV hz hz'
  have hZcl : IsClosed Z := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨k, -, hk⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover x
    have hmer : MeromorphicAt (f.val k) ((φ k) x) :=
      complexFibreRRL_meromorphicAt f ((φ k).map_source hk)
    rcases hmer.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact absurd ⟨k, hk, h0⟩ hx
    · obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
      refine ⟨(φ k).source ∩ (φ k) ⁻¹' V, ?_,
        (φ k).continuousOn.isOpen_inter_preimage (φ k).open_source hVo, ⟨hk, hxV⟩⟩
      rintro y ⟨hy, hyV⟩ ⟨l, hl, hyl⟩
      have hyk := complexFibreRRL_punctured_transfer C σ hSmooth f hy hl hyl
      by_cases hxy : y = x
      · subst hxy
        exact hx ⟨k, hy, hyk⟩
      · have hne' : (φ k) y ≠ (φ k) x := fun h => hxy ((φ k).injOn hy hk h)
        have hev : ∀ᶠ z in 𝓝[≠] ((φ k) y), f.val k z ≠ 0 := by
          refine nhdsWithin_le_nhds ?_
          filter_upwards [hVo.mem_nhds hyV, isOpen_compl_singleton.mem_nhds hne'] with z hz hz'
          exact hVsub hz hz'
        obtain ⟨z, hz1, hz2⟩ := (hyk.and hev).exists
        exact hz2 hz1
  have hZuniv : Z = Set.univ := (show IsClopen Z from ⟨hZcl, hZopen⟩).eq_univ ⟨q, i, hi, h⟩
  apply Subtype.ext
  funext k z
  change f.val k z = 0
  by_cases hz : z ∈ (φ k).target
  · have hx : (φ k).symm z ∈ Z := hZuniv ▸ Set.mem_univ _
    obtain ⟨l, hl, hlz⟩ := hx
    have h1 := complexFibreRRL_punctured_transfer C σ hSmooth f ((φ k).map_target hz) hl hlz
    rw [(φ k).right_inv hz] at h1
    by_cases hD : D ((φ k).symm z) = 0
    · have hc := (f.property.1 k z hz hD).continuousAt
      exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (h1.mono fun w hw => hw.symm))
    · exact (f.property.2.1 k z hz hD).1
  · exact f.property.2.2.2 k z hz

end ArithCoh.Archimedean

namespace ArithCoh.Faltings.Theorem2

open ArithCoh.Theta.LambdaLine ArithCoh.Faltings.RiemannRochConstruction

section AeNeZero

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

local instance frrR08RealAeTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance frrR08RealAeMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)

/-- The value `xSigmaEval` of `f ∈ L(D)` can be read in any chart containing the point. -/
theorem xSigmaEval_eq_chart {D : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D)
    {y : ComplexRationalPoint C σ} {k : I} (hk : y ∈ (φ k).source) :
    xSigmaEval hSmooth f.val y = f.val k ((φ k) y) := by
  set j := complexFibreRRChartAt (hSmooth := hSmooth) y
  have hj : y ∈ (φ j).source := complexFibreRRChartAt_mem (hSmooth := hSmooth) y
  have hz : (φ j) y ∈ ((φ j).symm.trans (φ k)).source := by
    refine ⟨(φ j).map_source hj, ?_⟩
    change (φ j).symm ((φ j) y) ∈ (φ k).source
    rw [(φ j).left_inv hj]
    exact hk
  have h := f.property.2.2.1 j k _ hz
  have hT : ((φ j).symm.trans (φ k)) ((φ j) y) = (φ k) y := by
    change (φ k) ((φ j).symm ((φ j) y)) = _
    rw [(φ j).left_inv hj]
  rw [hT] at h
  exact h

/-- **Zeros of a nonzero section are finite**: on a compact connected `X_σ`, a nonzero
`f ∈ L(D)` vanishes (in the canonical chart values `xSigmaEval`) at finitely many points. -/
theorem complexFibreRRL_zeroSet_finite [PreconnectedSpace (ComplexRationalPoint C σ)]
    {D : ComplexFibreAnalyticDivisor C σ}
    (f : complexFibreAnalyticLSubmodule C σ hSmooth D) (hf : f ≠ 0) :
    {x | xSigmaEval hSmooth f.val x = 0}.Finite := by
  letI : CompactSpace (ComplexRationalPoint C σ) := complexRationalPoint_compactSpace C σ
  have hloc : ∀ x : ComplexRationalPoint C σ, ∃ U : Set (ComplexRationalPoint C σ),
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, xSigmaEval hSmooth f.val y = 0 → y = x := by
    intro x
    obtain ⟨k, -, hk⟩ := (complexFibreCanonicalUnitPartition C σ hSmooth).cover x
    have hmer : MeromorphicAt (f.val k) ((φ k) x) :=
      complexFibreRRL_meromorphicAt f ((φ k).map_source hk)
    rcases hmer.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exact absurd (complexFibreAnalyticL_eq_zero_of_punctured C σ hSmooth f hk h0) hf
    · obtain ⟨V, hVsub, hVo, hxV⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hne)
      refine ⟨(φ k).source ∩ (φ k) ⁻¹' V,
        (φ k).continuousOn.isOpen_inter_preimage (φ k).open_source hVo, ⟨hk, hxV⟩, ?_⟩
      rintro y ⟨hy, hyV⟩ hy0
      by_contra hxy
      have hne' : (φ k) y ≠ (φ k) x := fun h => hxy ((φ k).injOn hy hk h)
      rw [xSigmaEval_eq_chart C σ hSmooth f hy] at hy0
      exact hVsub hyV hne' hy0
  choose U hUo hxU hU using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine t.finite_toSet.subset ?_
  intro y hy
  obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  rw [hU x y hyx hy]
  exact hxt

variable
  (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- **A nonzero section is nonzero almost everywhere**: for a basis `b` of `L(D)` and `c ≠ 0`,
`Σ_j c_j ‖1‖_{O(D)} b_j ≠ 0` for `μ_A`-almost every point. -/
theorem xSigmaUnitary_comb_ae_ne_zero (D : ComplexFibreAnalyticDivisor C σ) {r : ℕ}
    (b : Basis (Fin r) ℂ (complexFibreAnalyticLSubmodule C σ hSmooth D))
    (c : EuclideanSpace ℂ (Fin r)) (hc : c ≠ 0) :
    ∀ᵐ x ∂(complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A),
      (∑ j, c j * xSigmaUnitary C σ hSmooth P A hConnected D (b j).val x) ≠ 0 := by
  classical
  haveI := hConnected
  set g : complexFibreAnalyticLSubmodule C σ hSmooth D := ∑ j, c j • b j with hg
  have hg0 : g ≠ 0 := by
    intro h0
    apply hc
    have := Fintype.linearIndependent_iff.mp b.linearIndependent (fun j => c j) h0
    ext j
    simpa using this j
  have hsum : ∀ x, (∑ j, c j * xSigmaUnitary C σ hSmooth P A hConnected D (b j).val x) =
      (xSigmaAdmWeight (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected) D x : ℂ) *
        xSigmaEval hSmooth g.val x := by
    intro x
    unfold xSigmaUnitary xSigmaEval
    rw [hg, Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hnull : complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
      {x | xSigmaEval hSmooth g.val x = 0} = 0 := by
    have hfin := complexFibreRRL_zeroSet_finite C σ hSmooth g hg0
    rw [← Set.biUnion_of_singleton {x | xSigmaEval hSmooth g.val x = 0}]
    exact (measure_biUnion_null_iff hfin.countable).mpr fun p _ =>
      arakelovGlobalAreaMeasure_singleton C σ hSmooth P A p
  refine measure_mono_null (fun x hx => ?_) hnull
  have hx' : (xSigmaAdmWeight (complexFibreMultiplicativeGreen C σ hSmooth P A hConnected) D x : ℂ) *
      xSigmaEval hSmooth g.val x = 0 := by
    rw [← hsum x]
    by_contra h
    exact hx h
  have hx := hx'
  change xSigmaEval hSmooth g.val x = 0
  by_contra hne
  have hD : D x = 0 := by
    by_contra hDx
    exact hne (xSigmaEval_eq_zero D x hDx g)
  have hw := xSigmaAdmWeight_pos (xSigmaGr_pos C σ hSmooth P A hConnected) hD
  rcases mul_eq_zero.mp hx with h | h
  · exact hw.ne' (by exact_mod_cast h)
  · exact hne h

end AeNeZero
end ArithCoh.Faltings.Theorem2

namespace ArithCoh.Faltings.R08

open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.Faltings.Calculus
open ArithCoh.Faltings.RiemannRochConstruction ArithCoh.Faltings.Theorem2
open ArithCoh.Faltings.Zeta ArithCoh.Faltings.RRCorollary ArithCoh.Faltings.Noether
open ArithCoh.Theta.LambdaLine Metric

section XSigmaAe
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local instance faltingsR08RealAeTopology (w : InfinitePlace K) :
    TopologicalSpace (ComplexRationalPoint C₀ w.embedding) :=
  complexRationalPointTopology C₀ w.embedding
local instance faltingsR08RealAeMeasurableSpace (w : InfinitePlace K) :
    MeasurableSpace (ComplexRationalPoint C₀ w.embedding) :=
  borel (ComplexRationalPoint C₀ w.embedding)
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve
    w.embedding hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C.toProjectiveFlatRelativeCurve w.embedding
      (complexLine C.toProjectiveFlatRelativeCurve w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (hGI : GeometricallyIrreducible (genericFibreMap C.toProjectiveFlatRelativeCurve))

local notation "dGw" w => xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth (P w) (A w)
  (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve (InfinitePlace.embedding w) hSmooth hGI)

variable [∀ w : InfinitePlace K, ConnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve w.embedding)]
  (ν : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C.toProjectiveFlatRelativeCurve w.embedding → ℝ)
  (hν : ∀ w : InfinitePlace K, (xSigmaGreenInsertionData C.toProjectiveFlatRelativeCurve w.embedding
    hSmooth (P w) (A w) (complexRationalPoint_preconnected C.toProjectiveFlatRelativeCurve w.embedding
      hSmooth hGI)).IsSystem (ν w))

/-- **The field `ae_ne_zero` of `FaltingsR08XSigmaLevel`, proved** (for every analytic divisor
`E w` and every basis `b w` of `L(E w)`): a nonzero coordinate vector gives a section that is
nonzero `μ_w`-almost everywhere. -/
theorem frrR08_xSigma_ae_ne_zero (D : RR.Divisor C₀) (n : ℕ)
    (E : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C₀ w.embedding)
    (b : ∀ w : InfinitePlace K, Basis (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)) ℂ ((dGw w).L (E w))) :
    ∀ (w : InfinitePlace K) (c : EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))), c ≠ 0 →
      ∀ᵐ x ∂(faltingsRRCorMeasure C hSmooth P A w),
        (∑ j, c j * xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
          (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val x) ≠ 0 :=
  fun w c hc => xSigmaUnitary_comb_ae_ne_zero C₀ w.embedding hSmooth (P w) (A w)
    (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w) c hc

/-- A `FaltingsR08XSigmaLevel` from all its fields except `ae_ne_zero` (proved,
`frrR08_xSigma_ae_ne_zero`). -/
def FaltingsR08XSigmaLevel.ofAe {loss : ℝ} {D : RR.Divisor C₀} {n : ℕ}
    (E : ∀ w : InfinitePlace K, ComplexFibreAnalyticDivisor C₀ w.embedding)
    (hΩ : ∀ w : InfinitePlace K, finrank ℂ ((dGw w).Ω (E w)) = 0)
    (b : ∀ w : InfinitePlace K, Basis (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)) ℂ ((dGw w).L (E w)))
    (hmem : ∀ (w : InfinitePlace K) (j : Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0)), MemLp (xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
      (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val) 2
      (faltingsRRCorMeasure C hSmooth P A w))
    (hON : ∀ w : InfinitePlace K, FaltingsT2Orthonormal (faltingsRRCorMeasure C hSmooth P A w) fun j =>
      xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
        (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val)
    (frame : originalHRMixedSpace C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 →ₗ[ℝ]
      (InfinitePlace K → EuclideanSpace ℂ (Fin (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0))))
    (volume_ge : ∏ w, ENNReal.ofReal (faltingsT2Volume (faltingsRRCorMeasure C hSmooth P A w)
        (faltingsRRCorGreen C hSmooth P A hGI w)
        (xSigmaT2Data C₀ w.embedding hSmooth (P w) (A w)
          (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (ν w) (hν w) (E w) (hΩ w)
          (b w) (hmem w) (hON w))) ≤
      ENNReal.ofReal (Real.exp (loss * (originalHRRank C₀ (RR.divisorSheaf C₀ hregular hdim (n • D)) 0 : ℝ))) *
        frrR08ActualH0Haar C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI D n
          (frame ⁻¹' closedBall 0 1))
    (section_divisor : ∀ x ∈ frrR08ActualH0Lattice C hregular hdim D n, x ≠ 0 →
      (∀ w : InfinitePlace K, (∫ y, Real.log ‖∑ j, frame x w j *
        xSigmaUnitary C₀ w.embedding hSmooth (P w) (A w)
          (complexRationalPoint_preconnected C₀ w.embedding hSmooth hGI) (E w) (b w j).val y‖
        ∂(faltingsRRCorMeasure C hSmooth P A w)) ≤ 0) →
      ∃ f : C.X.functionFieldˣ, FaltingsArakelovPositive (n • D +
        RR.arakelovPrincipal C₀ hregular hSmooth P A f)) :
    FaltingsR08XSigmaLevel C hregular hdim hSmooth P A ν0 hν0Hom hν0Pos hGI ν hν loss D n where
  E := E
  hΩ := hΩ
  b := b
  hmem := hmem
  hON := hON
  frame := frame
  volume_ge := volume_ge
  ae_ne_zero := frrR08_xSigma_ae_ne_zero C hregular hdim hSmooth P A hGI D n E b
  section_divisor := section_divisor

end XSigmaAe
end ArithCoh.Faltings.R08

#print axioms ArithCoh.Archimedean.complexFibreAnalyticL_eq_zero_of_punctured
#print axioms ArithCoh.Faltings.Theorem2.complexFibreRRL_zeroSet_finite
#print axioms ArithCoh.Faltings.Theorem2.xSigmaUnitary_comb_ae_ne_zero
#print axioms ArithCoh.Faltings.R08.frrR08_xSigma_ae_ne_zero
#print axioms ArithCoh.Faltings.R08.FaltingsR08XSigmaLevel.ofAe
