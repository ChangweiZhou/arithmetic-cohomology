import FaltingsRRComplexFibreConnectedReduction
import RequestProject.Archimedean.SmoothSectionIdealFrames
import RequestProject.Archimedean.CartierPointKernelEvaluation
import RequestProject.Reuse.AnthropicRelativeDivisor
import Mathlib.RingTheory.Filtration
import Mathlib.AlgebraicGeometry.FunctionField
import FaltingsOriginalUnitConstants

/-! Algebraic identity principle on the literal complex fibre.

A regular function on an algebraic open of the integral smooth complex fibre
whose values vanish at all genuine complex points near one point is zero. The
proof uses only the proved invertibility of the actual point ideal, the Krull
intersection theorem in a Noetherian domain of sections, and the fact that the
point carrier has no isolated points (complex charts). No dimension theory, no
connectedness and no GAGA is used. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Topology TopologicalSpace Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Geom ArithCoh.Projective
open scoped Classical

local macro "unitConstants%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsOriginalUnitConstants
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance connectedIdentityPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

local notation "Xσ" => complexFibre C σ

/-- The lift of a point to an open has the original underlying morphism. -/
theorem complexRationalPointLift_val_comp (D : (complexFibre C σ).Opens)
    (p : ComplexRationalPoint C σ) (hp : p.val default ∈ D) :
    (complexRationalPointLift C σ D p hp).1 ≫ D.ι = p.val :=
  congrArg Subtype.val (complexRationalPointLift_inclusion C σ D p hp)

/-- Section evaluation vanishes exactly on the kernel of the actual point pullback. -/
theorem complexPointEval_eq_zero_iff (D : (complexFibre C σ).Opens)
    (p : ComplexRationalPoint C σ) (hp : p.val default ∈ D) (a : Γ(complexFibre C σ, D)) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ D p hp) a = 0 ↔ p.val.app D a = 0 := by
  rw [← not_iff_not]
  change (_ ≠ 0) ↔ (_ ≠ 0)
  rw [AffineSchemePoint.sectionEvaluation_ne_zero_iff_mem_basicOpen,
    complexRationalPointLift_val_comp C σ D p hp]
  rw [ne_eq, ← AlgebraicGeometry.basicOpen_eq_bot_iff (X := Spec (CommRingCat.of ℂ)),
    ← Scheme.preimage_basicOpen]
  constructor
  · intro h hbot
    have : default ∈ p.val ⁻¹ᵁ (complexFibre C σ).basicOpen a := h
    rw [hbot] at this
    exact this
  · intro h
    by_contra hx
    apply h
    ext y
    simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hyd : y = default := Subsingleton.elim _ _
    subst hyd
    exact hx hy

/-- Genuine affine points are determined by their section evaluations. -/
theorem complexAffinePoint_eq_of_eval (D : (complexFibre C σ).Opens) (hD : IsAffineOpen D)
    (r r' : ComplexFibreAffinePoint C σ D)
    (h : ∀ a : Γ(complexFibre C σ, D),
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r a =
        AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r' a) : r = r' := by
  letI := affineSectionAlgebra (complexFibreMap C σ) D
  apply (AffineSchemePoint.equivAffineComplexPoint (complexFibreMap C σ) hD).injective
  change AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ) hD r =
    AffineSchemePoint.toAffineComplexPoint (complexFibreMap C σ) hD r'
  apply AffineComplexPoint.ext
  intro a
  rw [AffineSchemePoint.toAffineComplexPoint_apply, AffineSchemePoint.toAffineComplexPoint_apply]
  exact h a

theorem complexPointEval_sub (D : (complexFibre C σ).Opens) (r : ComplexFibreAffinePoint C σ D)
    (a b : Γ(complexFibre C σ, D)) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r (a - b) =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r a -
        AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r b := by
  simp only [AffineSchemePoint.sectionEvaluation, map_sub]

theorem complexPointEval_mul (D : (complexFibre C σ).Opens) (r : ComplexFibreAffinePoint C σ D)
    (a b : Γ(complexFibre C σ, D)) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r (a * b) =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r a *
        AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r b := by
  simp only [AffineSchemePoint.sectionEvaluation, map_mul]

theorem complexPointEval_pow (D : (complexFibre C σ).Opens) (r : ComplexFibreAffinePoint C σ D)
    (a : Γ(complexFibre C σ, D)) (k : ℕ) :
    AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r (a ^ k) =
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r a ^ k := by
  simp only [AffineSchemePoint.sectionEvaluation, map_pow]

section Charts

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

include hSmooth in
/-- No genuine complex point is isolated: charts are open maps to `ℂ`. -/
theorem complexRationalPoint_singleton_not_mem_nhds (v : ComplexRationalPoint C σ) :
    ({v} : Set (ComplexRationalPoint C σ)) ∉ 𝓝 v := by
  intro hv
  let e := complexFibreGlobalChartAt C σ hSmooth v
  have hsrc : v ∈ e.source := complexFibreGlobalChartAt_mem_source C σ hSmooth v
  have hmap : e '' {v} ∈ 𝓝 (e v) := by
    rw [← e.map_nhds_eq hsrc]
    exact Filter.image_mem_map hv
  rw [Set.image_singleton] at hmap
  have hne : (𝓝[≠] (e v)).NeBot := inferInstance
  apply hne.ne
  rw [← Filter.empty_mem_iff_bot]
  have h1 : ({e v} : Set ℂ) ∈ 𝓝[≠] (e v) := mem_nhdsWithin_of_mem_nhds hmap
  have h2 : ({e v}ᶜ : Set ℂ) ∈ 𝓝[≠] (e v) := self_mem_nhdsWithin
  have := Filter.inter_mem h1 h2
  simp at this

end Charts

section Identity

variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  [hInt : IsIntegral (complexFibre C σ)]

include hSmooth hInt in
/-- **Identity principle for regular functions.** -/
theorem complexFibreRegular_eq_zero_of_eventually_eval
    (W : (complexFibre C σ).Opens) (g : Γ(complexFibre C σ, W))
    (v : ComplexRationalPoint C σ) (hv : v.val default ∈ W)
    (hzero : ∀ᶠ q in 𝓝 v, ∀ hq : q.val default ∈ W,
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ W q hq) g = 0) : g = 0 := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  letI : IsClosedImmersion v.val := by
    haveI : IsClosedImmersion (v.val ≫ complexFibreMap C σ) := by
      rw [v.property]
      infer_instance
    exact IsClosedImmersion.of_comp v.val (complexFibreMap C σ)
  letI : LocallyOfFiniteType (complexFibreMap C σ) := inferInstance
  letI : IsLocallyNoetherian (complexFibre C σ) :=
    LocallyOfFiniteType.isLocallyNoetherian (complexFibreMap C σ)
  -- the actual invertible point ideal near `v`
  obtain ⟨U₀, f₀, hxf₀, τ, -, hIτ⟩ :=
    smoothCurveSection_idealIsInvertible (complexFibreMap C σ) v.val v.property (v.val default)
  let D₀ : (complexFibre C σ).affineOpens := (complexFibre C σ).affineBasicOpen f₀
  have hxD₀ : v.val default ∈ D₀.1 := hxf₀
  obtain ⟨_, ⟨D', hD', rfl⟩, hxD', hD'le⟩ :=
    (complexFibre C σ).isBasis_affineOpens.exists_subset_of_mem_open
      (show v.val default ∈ D₀.1 ⊓ W from ⟨hxD₀, hv⟩) (D₀.1 ⊓ W).isOpen
  let D : (complexFibre C σ).affineOpens := ⟨D', hD'⟩
  have hDD₀ : D ≤ D₀ := fun x hx => (hD'le hx).1
  have hDW : D.1 ≤ W := fun x hx => (hD'le hx).2
  have hxD : v.val default ∈ D.1 := hxD'
  haveI : Nonempty D.1 := ⟨⟨_, hxD⟩⟩
  -- the ideal on `D` is principal and is the kernel of evaluation at `v`
  let τ' : Γ(complexFibre C σ, D.1) :=
    ((complexFibre C σ).presheaf.map (homOfLE hDD₀).op).hom τ
  have hID : v.val.ker.ideal D = Ideal.span {τ'} := by
    rw [← v.val.ker.map_ideal hDD₀, hIτ, Ideal.map_span, Set.image_singleton]
    rfl
  have hker : ∀ a : Γ(complexFibre C σ, D.1), a ∈ Ideal.span {τ'} ↔
      AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ D.1 v hxD) a = 0 := by
    intro a
    rw [← hID, Scheme.Hom.ker_apply, RingHom.mem_ker, complexPointEval_eq_zero_iff]
  -- restriction of `g` to `D`
  let g' : Γ(complexFibre C σ, D.1) := ((complexFibre C σ).presheaf.map (homOfLE hDW).op).hom g
  by_contra hg
  have hg' : g' ≠ 0 := by
    intro h0
    apply hg
    exact map_injective_of_isIntegral (complexFibre C σ) (homOfLE hDW)
      (h0.trans (map_zero _).symm)
  -- Krull intersection
  letI : IsNoetherianRing Γ(complexFibre C σ, D.1) :=
    IsLocallyNoetherian.component_noetherian D
  have hJ : Ideal.span {τ'} ≠ ⊤ := by
    intro htop
    have h1 := (hker 1).mp (htop ▸ Submodule.mem_top)
    have : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ)
        (complexRationalPointLift C σ D.1 v hxD) 1 = 1 := by
      simp only [AffineSchemePoint.sectionEvaluation, map_one]
    rw [this] at h1
    exact one_ne_zero h1
  have hinf := Ideal.iInf_pow_eq_bot_of_isDomain _ hJ
  have hex : ∃ k : ℕ, g' ∉ Ideal.span {τ'} ^ k := by
    by_contra hall
    push_neg at hall
    apply hg'
    have : g' ∈ ⨅ k : ℕ, Ideal.span {τ'} ^ k := Ideal.mem_iInf.mpr hall
    rw [hinf] at this
    exact this
  let m := Nat.find hex
  have hm : g' ∉ Ideal.span {τ'} ^ m := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0
    apply hm
    rw [show m = 0 from h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := Nat.exists_eq_succ_of_ne_zero hm0
  have hgk : g' ∈ Ideal.span {τ'} ^ k := by
    have := Nat.find_min hex (show k < m by omega)
    push_neg at this
    exact this
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hgk
  obtain ⟨b, hb⟩ := hgk
  have hbJ : b ∉ Ideal.span {τ'} := by
    intro hbJ
    apply hm
    rw [hk, Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    rw [Ideal.mem_span_singleton'] at hbJ
    obtain ⟨c, hc⟩ := hbJ
    exact ⟨c, by rw [← hb, ← hc]; ring⟩
  let v' := complexRationalPointLift C σ D.1 v hxD
  have hbv : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) v' b ≠ 0 :=
    fun h => hbJ ((hker b).mpr h)
  -- nearby nonvanishing of `b`
  let S : Set (ComplexFibreAffinePoint C σ D.1) :=
    {r | AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r b ≠ 0}
  have hSopen : IsOpen S :=
    isOpen_ne_fun (AffineSchemePoint.continuous_sectionEvaluation _ b) continuous_const
  have hemb := ComplexFibreAffinePoint.isOpenEmbedding_toComplexRationalPoint C σ D.1 D.2
  have hSnhds : ComplexFibreAffinePoint.toComplexRationalPoint C σ D.1 '' S ∈ 𝓝 v := by
    apply (hemb.isOpenMap S hSopen).mem_nhds
    exact ⟨v', hbv, complexRationalPointLift_inclusion C σ D.1 v hxD⟩
  -- every such point is `v`
  have hsingle : ∀ᶠ q in 𝓝 v, q = v := by
    filter_upwards [hSnhds, hzero] with q hqS hq0
    obtain ⟨r, hrS, rfl⟩ := hqS
    have hrW : (ComplexFibreAffinePoint.toComplexRationalPoint C σ D.1 r).val default ∈ W :=
      hDW ((r.val default).property)
    have hlift : complexRationalPointLift C σ W _ hrW =
        AffineSchemePoint.mapOfLE (complexFibreMap C σ) hDW r :=
      complexRationalPointLift_eq C σ W _ hrW _
        (ComplexFibreAffinePoint.toComplexRationalPoint_mapOfLE C σ hDW r)
    have hgr : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r g' = 0 := by
      have h := hq0 hrW
      rw [hlift, AffineSchemePoint.sectionEvaluation_mapOfLE] at h
      exact h
    rw [← hb, complexPointEval_mul, complexPointEval_pow, mul_eq_zero] at hgr
    have hτr : AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r τ' = 0 := by
      rcases hgr with h | h
      · exact absurd h hrS
      · exact (pow_eq_zero_iff'.mp h).1
    have hrv : r = v' := by
      apply complexAffinePoint_eq_of_eval C σ D.1 D.2
      intro a
      let c := AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) v' a
      have hac : a - (affineSectionScalarMap (complexFibreMap C σ) D.1).hom c ∈
          Ideal.span {τ'} := by
        rw [hker, complexPointEval_sub]
        change c - AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) v'
          ((affineSectionScalarMap (complexFibreMap C σ) D.1) c) = 0
        rw [sectionEvaluation_affineSectionScalarMap, sub_self]
      rw [Ideal.mem_span_singleton'] at hac
      obtain ⟨d, hd⟩ := hac
      have h := congrArg (AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r) hd
      rw [complexPointEval_mul, hτr, mul_zero, complexPointEval_sub] at h
      change 0 = AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r a -
        AffineSchemePoint.sectionEvaluation (complexFibreMap C σ) r
          ((affineSectionScalarMap (complexFibreMap C σ) D.1) c) at h
      rw [sectionEvaluation_affineSectionScalarMap] at h
      exact (sub_eq_zero.mp h.symm)
    rw [hrv]
    exact complexRationalPointLift_inclusion C σ D.1 v hxD
  exact complexRationalPoint_singleton_not_mem_nhds C σ hSmooth v
    (Filter.mem_of_superset hsingle (fun q hq => hq))

include hSmooth hInt in
/-- **Identity principle for sections of the pulled-back unit line**, in the
form consumed by `complexRationalPoint_preconnected_of_identity_of_pole`. -/
theorem complexUnitLine_eq_zero_of_eventually_eval
    (W : (complexFibre C σ).Opens) (s : Γ(complexUnitLine C σ, W))
    (v : ComplexRationalPoint C σ) (hv : v.val default ∈ W)
    (hzero : ∀ᶠ q in 𝓝 v, complexUnitLineEval C σ W s q = 0) : s = 0 := by
  let A := complexUnitLineFrame C σ
  let g : Γ(complexFibre C σ, W) := A.e W le_top s
  have hWW : W ⊓ ⊤ ≤ W := inf_le_left
  let g' : Γ(complexFibre C σ, W ⊓ ⊤) := resO hWW g
  have hres : A.e (W ⊓ ⊤) inf_le_right (resL (complexUnitLine C σ) hWW s) = g' :=
    A.res W (W ⊓ ⊤) le_top hWW s
  have hv' : v.val default ∈ W ⊓ ⊤ := ⟨hv, Set.mem_univ _⟩
  have hg' : g' = 0 := by
    apply complexFibreRegular_eq_zero_of_eventually_eval C σ hSmooth (W ⊓ ⊤) g' v hv'
    filter_upwards [hzero] with q hq hqW
    rw [complexUnitLineEval_of_mem C σ W s q hqW.1] at hq
    unfold complexOpenLineSectionAt at hq
    rw [hres] at hq
    exact hq
  haveI : Nonempty (W ⊓ ⊤ : (complexFibre C σ).Opens) := ⟨⟨_, hv'⟩⟩
  have hg : g = 0 := by
    apply map_injective_of_isIntegral (complexFibre C σ) (homOfLE hWW)
    exact hg'.trans (map_zero _).symm
  exact (A.e W le_top).injective (hg.trans (map_zero _).symm)

end Identity

/-- Integrality of the literal complex fibre, from the fixed generic smooth and
geometrically irreducible hypotheses (existing proof, re-exported). -/
theorem complexFibre_isIntegral_of_smooth_geometricallyIrreducible
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C)) :
    AlgebraicGeometry.IsIntegral (complexFibre C σ) :=
  (unitConstants% originalComplexFibre_isIntegral) C σ hSmooth hGI

/-- Connectedness reduced to the single remaining algebraic input: a
non-constant regular section on the complement of each point. -/
theorem complexRationalPoint_preconnected_of_pole
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (hGI : GeometricallyIrreducible (genericFibreMap C))
    (hPole : ∀ x : ComplexRationalPoint C σ, ∃ W : (complexFibre C σ).Opens,
      (∀ q : ComplexRationalPoint C σ, q ≠ x → q.val default ∈ W) ∧
        ∃ s : Γ(complexUnitLine C σ, W), ∀ c : ℂ, s ≠ complexUnitLineConst C σ W c) :
    PreconnectedSpace (ComplexRationalPoint C σ) := by
  haveI := complexFibre_isIntegral_of_smooth_geometricallyIrreducible C σ hSmooth hGI
  exact complexRationalPoint_preconnected_of_identity_of_pole C σ hSmooth
    (fun W s v hv h => complexUnitLine_eq_zero_of_eventually_eval C σ hSmooth W s v hv h) hPole

end ArithCoh.Faltings.RiemannRochConstruction
