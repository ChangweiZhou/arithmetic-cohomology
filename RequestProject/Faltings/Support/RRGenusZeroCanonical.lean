module

public import RequestProject.Faltings.Support.RRGenusZeroResidue
public import RequestProject.Archimedean.ComplexFibreAnalyticRRGeneral

/-!
# Riemann–Roch from a meromorphic canonical form (genus-zero RR, step 4–5)

`RRG0CanonicalForm`: a divisor `K` and a meromorphic one-form `ω₀ ∈ Ω(K)` whose order is
exactly `K` at every point, in every chart. (At genus `0` there is no holomorphic `ω₀ ≠ 0`;
`ω₀ = df` is built in `RRGenusZero`.)

* `RRG0CanonicalForm.omegaToL` / `lToOmega`: `ω ↦ ω/ω₀` and `h ↦ h ω₀`, injective maps
  `Ω(E) ⇄ L(K − E)`; hence `dim Ω(E) = h⁰(K − E)` (`RRG0CanonicalForm.omega_finrank_eq`).
* `RRG0CanonicalForm.no_double_jump`: with the residue theorem for meromorphic forms
  (`rrg0_omega_order_ne_neg_one`) in place of the holomorphic one.
* `rrg0_riemannRoch_of_canonical`: if `g = 0` and `deg K ≥ -2`, analytic Riemann–Roch holds
  for every divisor (the `χ`/antitone argument of `complexFibreAnalyticRiemannRoch_of_genus_pos`,
  with `deg K = -2` from `deg K ≥ -2` and the lower bound at `D = K`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}


local instance rrg0CanonicalPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (C σ hSmooth) in
/-- A meromorphic canonical form: `ω₀ ∈ Ω(K)` with `ord ω₀ = K` at every point. -/
structure RRG0CanonicalForm where
  /-- The canonical divisor `K = div ω₀`. -/
  divisor : ComplexFibreAnalyticDivisor C σ
  /-- The form `ω₀`. -/
  form : complexFibreAnalyticOmegaSubmodule C σ hSmooth divisor
  order : ∀ (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf))
    (z : ℂ), z ∈ (complexFibreLineFrameChart C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) j).target →
    meromorphicOrderAt (form.val j) z =
      ((divisor ((complexFibreLineFrameChart C σ hSmooth
        (SheafOfModules.unit C.X.ringCatSheaf) j).symm z) : ℤ) : WithTop ℤ)

namespace RRG0CanonicalForm

variable (W : RRG0CanonicalForm C σ hSmooth)

theorem form_ne_zero {j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (hK : W.divisor ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z) = 0) : W.form.val j z ≠ 0 := by
  have ho := W.order j z hz
  rw [hK] at ho
  have han : AnalyticAt ℂ (W.form.val j) z := W.form.property.1 j z hz hK
  obtain ⟨c, hc0, hc⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero han.meromorphicAt
    (by exact_mod_cast ho)
  have := tendsto_nhds_unique (han.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hc
  rw [this]
  exact hc0

/-! ### `Ω(E) ⇄ L(K − E)` -/

variable (E : ComplexFibreAnalyticDivisor C σ)

open Classical in
/-- The finite set where the maps are normalised. -/
def canonicalSet : Finset (ComplexRationalPoint C σ) := E.support ∪ W.divisor.support

theorem not_mem_canonicalSet {q : ComplexRationalPoint C σ} (hq : q ∉ W.canonicalSet E) :
    E q = 0 ∧ W.divisor q = 0 := by
  classical
  simp only [canonicalSet, Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hq
  exact hq

theorem mem_canonicalSet_of {q : ComplexRationalPoint C σ}
    (hq : E q ≠ 0 ∨ W.divisor q ≠ 0) : q ∈ W.canonicalSet E := by
  classical
  simpa [canonicalSet, Finset.mem_union, Finsupp.mem_support_iff] using hq

/-- `ω ↦ ω/ω₀`, as a family. -/
def omegaToLFun (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth E) :
    complexFibreAnalyticLSubmodule C σ hSmooth (W.divisor - E) :=
  ⟨complexFibreRRNormalize (hSmooth := hSmooth) (W.canonicalSet E)
      (W.divisor - E) (fun i z => ω.val i z / W.form.val i z),
    complexFibreRRNormalize_memL _ _ (fun q hq => W.mem_canonicalSet_of E (by
        by_contra h
        push_neg at h
        apply hq
        rw [Finsupp.coe_sub, Pi.sub_apply, h.1, h.2, sub_zero])) _
      (fun i z hz hS => by
        obtain ⟨hE, hK⟩ := W.not_mem_canonicalSet E hS
        exact (ω.property.1 i z hz hE).div (W.form.property.1 i z hz hK)
          (W.form_ne_zero hz hK))
      (fun i z hz _ => by
        have hm := complexFibreRROmega_meromorphicAt ω hz
        have hm₀ := complexFibreRROmega_meromorphicAt W.form hz
        refine ⟨hm.div hm₀, ?_⟩
        change _ ≤ meromorphicOrderAt (ω.val i * (W.form.val i)⁻¹) z
        rw [meromorphicOrderAt_mul hm hm₀.inv, meromorphicOrderAt_inv, W.order i z hz]
        have h1 := complexFibreRROmega_order_ge ω hz
        calc (((-(W.divisor - E) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z)) : ℤ) : WithTop ℤ)
            = ((E ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ) +
                -((W.divisor ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add]
              congr 1
              simp only [Finsupp.coe_sub, Pi.sub_apply]
              ring
          _ ≤ _ := add_le_add_left h1 _)
      (fun i j z hz _ => by
        rw [ω.property.2.2.1 i j z hz, W.form.property.2.2.1 i j z hz,
          mul_div_mul_right _ _ (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i j hz)])⟩

theorem omegaToLFun_eq (ω : complexFibreAnalyticOmegaSubmodule C σ hSmooth E)
    {i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target) (hS : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ∉ W.canonicalSet E) :
    (W.omegaToLFun E ω).val i z = ω.val i z / W.form.val i z :=
  complexFibreRRNormalize_of_not_mem (W.canonicalSet E)
    (W.divisor - E) (fun i z => ω.val i z / W.form.val i z) hz hS

/-- `ω ↦ ω/ω₀ : Ω(E) → L(K − E)`. -/
def omegaToL : complexFibreAnalyticOmegaSubmodule C σ hSmooth E →ₗ[ℂ]
    complexFibreAnalyticLSubmodule C σ hSmooth (W.divisor - E) where
  toFun := W.omegaToLFun E
  map_add' ω ω' := by
    apply complexFibreRRL_ext (W.canonicalSet E)
    intro i z hz hS
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, W.omegaToLFun_eq E _ hz hS,
      W.omegaToLFun_eq E _ hz hS, W.omegaToLFun_eq E _ hz hS]
    change (ω.val i z + ω'.val i z) / _ = _
    rw [add_div]
  map_smul' c ω := by
    apply complexFibreRRL_ext (W.canonicalSet E)
    intro i z hz hS
    rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      W.omegaToLFun_eq E _ hz hS, W.omegaToLFun_eq E _ hz hS]
    change (c * ω.val i z) / _ = c * _
    rw [mul_div_assoc]

theorem omegaToL_injective : Function.Injective (W.omegaToL E) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  apply complexFibreRROmega_ext (W.canonicalSet E)
  intro i z hz hS
  have h := congrFun (congrFun (congrArg Subtype.val hω) i) z
  change (W.omegaToLFun E ω).val i z = 0 at h
  rw [W.omegaToLFun_eq E ω hz hS] at h
  have h0 := W.form_ne_zero hz (W.not_mem_canonicalSet E hS).2
  exact (div_eq_zero_iff.mp h).resolve_right h0

/-- `h ↦ h ω₀`, as a family. -/
def lToOmegaFun (h : complexFibreAnalyticLSubmodule C σ hSmooth (W.divisor - E)) :
    complexFibreAnalyticOmegaSubmodule C σ hSmooth E :=
  ⟨complexFibreRRNormalize (hSmooth := hSmooth) (W.canonicalSet E) E
      (fun i z => h.val i z * W.form.val i z),
    complexFibreRRNormalize_memOmega _ _ (fun q hq => W.mem_canonicalSet_of E (Or.inl hq)) _
      (fun i z hz hS => by
        obtain ⟨hE, hK⟩ := W.not_mem_canonicalSet E hS
        exact (h.property.1 i z hz (by
          simp only [Finsupp.coe_sub, Pi.sub_apply, hE, hK, sub_zero])).mul
            (W.form.property.1 i z hz hK))
      (fun i z hz _ => by
        have hm := complexFibreRRL_meromorphicAt h hz
        have hm₀ := complexFibreRROmega_meromorphicAt W.form hz
        refine ⟨hm.mul hm₀, ?_⟩
        change _ ≤ meromorphicOrderAt (h.val i * W.form.val i) z
        rw [meromorphicOrderAt_mul hm hm₀, W.order i z hz]
        have h1 := complexFibreRRL_order_ge h hz
        calc ((E ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ)
            = (((-(W.divisor - E) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z)) : ℤ) : WithTop ℤ) +
                ((W.divisor ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ) := by
              rw [← WithTop.coe_add]
              congr 1
              simp only [Finsupp.coe_sub, Pi.sub_apply]
              ring
          _ ≤ _ := add_le_add_left h1 _)
      (fun i j z hz _ => by
        rw [h.property.2.2.1 i j z hz, W.form.property.2.2.1 i j z hz]
        ring)⟩

theorem lToOmegaFun_eq (h : complexFibreAnalyticLSubmodule C σ hSmooth (W.divisor - E))
    {i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target) (hS : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z ∉ W.canonicalSet E) :
    (W.lToOmegaFun E h).val i z = h.val i z * W.form.val i z :=
  complexFibreRRNormalize_of_not_mem (W.canonicalSet E) E
    (fun i z => h.val i z * W.form.val i z) hz hS

/-- `h ↦ h ω₀ : L(K − E) → Ω(E)`. -/
def lToOmega : complexFibreAnalyticLSubmodule C σ hSmooth (W.divisor - E) →ₗ[ℂ]
    complexFibreAnalyticOmegaSubmodule C σ hSmooth E where
  toFun := W.lToOmegaFun E
  map_add' h h' := by
    apply complexFibreRROmega_ext (W.canonicalSet E)
    intro i z hz hS
    rw [Submodule.coe_add, Pi.add_apply, Pi.add_apply, W.lToOmegaFun_eq E _ hz hS,
      W.lToOmegaFun_eq E _ hz hS, W.lToOmegaFun_eq E _ hz hS]
    change (h.val i z + h'.val i z) * _ = _
    rw [add_mul]
  map_smul' c h := by
    apply complexFibreRROmega_ext (W.canonicalSet E)
    intro i z hz hS
    rw [Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
      W.lToOmegaFun_eq E _ hz hS, W.lToOmegaFun_eq E _ hz hS]
    change (c * h.val i z) * _ = c * _
    rw [mul_assoc]

theorem lToOmega_injective : Function.Injective (W.lToOmega E) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  apply complexFibreRRL_ext (W.canonicalSet E)
  intro i z hz hS
  have h' := congrFun (congrFun (congrArg Subtype.val hh) i) z
  change (W.lToOmegaFun E h).val i z = 0 at h'
  rw [W.lToOmegaFun_eq E h hz hS] at h'
  have h0 := W.form_ne_zero hz (W.not_mem_canonicalSet E hS).2
  exact (mul_eq_zero.mp h').resolve_right h0

variable [ConnectedSpace (ComplexRationalPoint C σ)]

include W in
theorem omega_finiteDimensional :
    FiniteDimensional ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth E) := by
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth) (W.divisor - E)
  exact Module.Finite.of_injective _ (W.omegaToL_injective E)

/-- **`dim Ω(E) = h⁰(K − E)`.** -/
theorem omega_finrank_eq :
    Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth E) =
      Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth (W.divisor - E)) := by
  haveI := complexFibreAnalyticL_finiteDimensional (hSmooth := hSmooth) (W.divisor - E)
  haveI := W.omega_finiteDimensional E
  exact le_antisymm (LinearMap.finrank_le_finrank_of_injective (W.omegaToL_injective E))
    (LinearMap.finrank_le_finrank_of_injective (W.lToOmega_injective E))

/-! ### No double jump -/

omit [ConnectedSpace (ComplexRationalPoint C σ)] in
/-- **No double jump** (meromorphic `ω₀`). -/
theorem no_double_jump (D : ComplexFibreAnalyticDivisor C σ) (p : ComplexRationalPoint C σ)
    (f : complexFibreAnalyticLSubmodule C σ hSmooth (D + Finsupp.single p (1 : ℤ)))
    (hf : meromorphicOrderAt (f.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
      (complexFibreRRCentreAt (hSmooth := hSmooth) p) < ((-D p : ℤ) : WithTop ℤ))
    (h : complexFibreAnalyticLSubmodule C σ hSmooth
      ((W.divisor - D - Finsupp.single p (1 : ℤ)) + Finsupp.single p (1 : ℤ)))
    (hh : meromorphicOrderAt (h.val (complexFibreRRChartAt (hSmooth := hSmooth) p))
      (complexFibreRRCentreAt (hSmooth := hSmooth) p) <
        ((-(W.divisor - D - Finsupp.single p (1 : ℤ)) p : ℤ) : WithTop ℤ)) :
    False := by
  classical
  let E := W.divisor - D - Finsupp.single p (1 : ℤ)
  let Ep : ComplexFibreAnalyticDivisor C σ := -Finsupp.single p (1 : ℤ)
  have hsum : ∀ q, (D + Finsupp.single p (1 : ℤ)) q + (E + Finsupp.single p (1 : ℤ)) q =
      W.divisor q + Finsupp.single p (1 : ℤ) q := by
    intro q
    simp only [E, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply]
    ring
  let S := (D + Finsupp.single p (1 : ℤ)).support ∪ (E + Finsupp.single p (1 : ℤ)).support ∪
    W.divisor.support ∪ {p}
  have hpS : p ∈ S := by simp [S]
  have hnotS : ∀ q, q ∉ S → (D + Finsupp.single p (1 : ℤ)) q = 0 ∧
      (E + Finsupp.single p (1 : ℤ)) q = 0 ∧ W.divisor q = 0 ∧ q ≠ p := by
    intro q hq
    simp only [S, Finset.mem_union, Finsupp.mem_support_iff, Finset.mem_singleton, not_or,
      not_not] at hq
    exact ⟨hq.1.1.1, hq.1.1.2, hq.1.2, hq.2⟩
  -- the form `f h ω₀ ∈ Ω(-p)`
  let F : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf) → ℂ → ℂ := fun i z => f.val i z * h.val i z * W.form.val i z
  have hFm : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ), z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target → MeromorphicAt (F i) z := fun i z hz =>
    ((complexFibreRRL_meromorphicAt f hz).mul (complexFibreRRL_meromorphicAt h hz)).mul
      (complexFibreRROmega_meromorphicAt W.form hz)
  have hFo : ∀ (i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ), z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).target → meromorphicOrderAt (F i) z =
      meromorphicOrderAt (f.val i) z + meromorphicOrderAt (h.val i) z +
        ((W.divisor ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ) := by
    intro i z hz
    change meromorphicOrderAt (f.val i * h.val i * W.form.val i) z = _
    rw [meromorphicOrderAt_mul ((complexFibreRRL_meromorphicAt f hz).mul
      (complexFibreRRL_meromorphicAt h hz)) (complexFibreRROmega_meromorphicAt W.form hz),
      meromorphicOrderAt_mul (complexFibreRRL_meromorphicAt f hz)
        (complexFibreRRL_meromorphicAt h hz), W.order i z hz]
  let η : complexFibreAnalyticOmegaSubmodule C σ hSmooth Ep :=
    ⟨complexFibreRRNormalize (hSmooth := hSmooth) S Ep F,
      complexFibreRRNormalize_memOmega _ _ (fun q hq => by
          by_contra hqS
          exact hq (by simp [Ep, (hnotS q hqS).2.2.2]))
        _
        (fun i z hz hS => by
          obtain ⟨h1, h2, h3, -⟩ := hnotS _ hS
          exact ((f.property.1 i z hz h1).mul (h.property.1 i z hz h2)).mul
            (W.form.property.1 i z hz h3))
        (fun i z hz _ => by
          refine ⟨hFm i z hz, ?_⟩
          rw [hFo i z hz]
          have h1 := complexFibreRRL_order_ge f hz
          have h2 := complexFibreRRL_order_ge h hz
          calc ((Ep ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ) =
              ((-(D + Finsupp.single p (1 : ℤ)) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ) +
                ((-(E + Finsupp.single p (1 : ℤ)) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ) +
                  ((W.divisor ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z) : ℤ) : WithTop ℤ) := by
                rw [← WithTop.coe_add, ← WithTop.coe_add]
                congr 1
                have := hsum ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).symm z)
                simp only [Ep, Finsupp.coe_neg, Pi.neg_apply]
                linarith
            _ ≤ _ := add_le_add_left (add_le_add h1 h2) _)
        (fun i j z hz _ => by
          change f.val i z * h.val i z * W.form.val i z =
            f.val j _ * h.val j _ * W.form.val j _ * _
          rw [f.property.2.2.1 i j z hz, h.property.2.2.1 i j z hz,
            W.form.property.2.2.1 i j z hz]
          ring)⟩
  -- its order at `p` is exactly `-1`
  set c := complexFibreRRChartAt (hSmooth := hSmooth) p
  have hc : p ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).source := complexFibreRRChartAt_mem (hSmooth := hSmooth) p
  have hct : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) p ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).target := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).map_source hc
  have hsym : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).symm ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) p) = p := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c).left_inv hc
  apply rrg0_omega_order_ne_neg_one p η hc
  have hof : meromorphicOrderAt (f.val c) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) p) = ((-(D p + 1) : ℤ) : WithTop ℤ) := by
    refine complexFibreRR_order_exact ?_ hf
    have := complexFibreRRL_order_ge f hct
    rw [hsym] at this
    simpa using this
  have hoh : meromorphicOrderAt (h.val c) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) p) = ((-(E p + 1) : ℤ) : WithTop ℤ) := by
    refine complexFibreRR_order_exact ?_ hh
    have := complexFibreRRL_order_ge h hct
    rw [hsym] at this
    have e : (E + Finsupp.single p (1 : ℤ)) p = E p + 1 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [e] at this
    exact this
  change meromorphicOrderAt (complexFibreRRNormalize S Ep F c) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) c) p) = _
  rw [meromorphicOrderAt_congr (complexFibreRRNormalize_eventually (hSmooth := hSmooth) S Ep F hct),
    hFo c _ hct, hof, hoh, hsym, ← WithTop.coe_add, ← WithTop.coe_add]
  congr 1
  simp only [E, Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same]
  ring

end RRG0CanonicalForm

/-! ### Riemann–Roch from a canonical form of degree `≥ -2` at genus `0` -/

/-- **Analytic Riemann–Roch at genus `0`**, given a meromorphic canonical form with
`deg K ≥ -2`. -/
theorem rrg0_riemannRoch_of_canonical [ConnectedSpace (ComplexRationalPoint C σ)]
    (hg : complexFibreAnalyticGenus C σ hSmooth = 0) (W : RRG0CanonicalForm C σ hSmooth)
    (hdeg : -2 ≤ complexFibreAnalyticDivisorDeg W.divisor) :
    ComplexFibreAnalyticRiemannRoch C σ hSmooth := by
  set Kd := W.divisor with hKd
  let h0 : ComplexFibreAnalyticDivisor C σ → ℤ := fun E =>
    (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) : ℤ)
  let χ : ComplexFibreAnalyticDivisor C σ → ℤ := fun E => h0 E - h0 (Kd - E)
  set g : ℤ := (complexFibreAnalyticGenus C σ hSmooth : ℤ)
  have hg0 : g = 0 := by simp only [g, hg, Nat.cast_zero]
  have homega : ∀ E, (Module.finrank ℂ (complexFibreAnalyticOmegaSubmodule C σ hSmooth E) : ℤ) =
      h0 (Kd - E) := fun E => by
    simp only [h0]
    exact_mod_cast W.omega_finrank_eq E
  -- the jump bound
  have hjump : ∀ E p, χ (E + Finsupp.single p 1) ≤ χ E + 1 := by
    intro E p
    have ha := complexFibreAnalyticL_jump_le (hSmooth := hSmooth) E p
    have hb := complexFibreAnalyticL_jump_le (hSmooth := hSmooth) (Kd - E - Finsupp.single p 1) p
    have e1 : Kd - E - Finsupp.single p 1 + Finsupp.single p 1 = Kd - E := sub_add_cancel _ _
    have e2 : Kd - (E + Finsupp.single p 1) = Kd - E - Finsupp.single p 1 :=
      sub_add_eq_sub_sub _ _ _
    change (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
          (E + Finsupp.single p 1)) : ℤ) -
        Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
          (Kd - (E + Finsupp.single p 1))) ≤
      (Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) : ℤ) -
        Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth (Kd - E)) + 1
    rw [e2]
    have hb' := hb
    rw [e1] at hb'
    by_contra hcon
    push_neg at hcon
    have hA : Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth E) <
        Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
          (E + Finsupp.single p 1)) := by
      omega
    have hB : Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
          (Kd - E - Finsupp.single p 1)) <
        Module.finrank ℂ (complexFibreAnalyticLSubmodule C σ hSmooth
          (Kd - E - Finsupp.single p 1 + Finsupp.single p 1)) := by
      rw [e1]
      omega
    obtain ⟨f, hf⟩ := complexFibreAnalyticL_jump_exists E p hA
    obtain ⟨h, hh⟩ := complexFibreAnalyticL_jump_exists _ p hB
    exact W.no_double_jump E p f hf h hh
  -- `χ - deg` is antitone
  have hmono : ∀ (F : ComplexRationalPoint C σ →₀ ℕ) (E : ComplexFibreAnalyticDivisor C σ),
      χ (E + F.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero) -
          complexFibreAnalyticDivisorDeg (E + F.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero) ≤
        χ E - complexFibreAnalyticDivisorDeg E := by
    intro F
    induction F using Finsupp.induction with
    | zero => intro E; simp
    | single_add a b F' _ _ ih =>
      intro E
      have hnat : ∀ (n : ℕ) (G : ComplexFibreAnalyticDivisor C σ),
          χ (G + Finsupp.single a (n : ℤ)) - complexFibreAnalyticDivisorDeg
            (G + Finsupp.single a (n : ℤ)) ≤ χ G - complexFibreAnalyticDivisorDeg G := by
        intro n
        induction n with
        | zero => intro G; simp
        | succ n ihn =>
          intro G
          have h1 := hjump (G + Finsupp.single a (n : ℤ)) a
          have h2 := ihn G
          have e : G + Finsupp.single a (n : ℤ) + Finsupp.single a 1 =
              G + Finsupp.single a ((n + 1 : ℕ) : ℤ) := by
            rw [add_assoc, ← Finsupp.single_add]
            push_cast
            rfl
          rw [e] at h1
          rw [complexFibreAnalyticDivisorDeg_add, complexFibreAnalyticDivisorDeg_single] at h2 ⊢
          push_cast at h1 h2 ⊢
          linarith
      have h1 := ih E
      have h2 := hnat b (E + F'.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero)
      have e : E + F'.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero + Finsupp.single a (b : ℤ) =
          E + (Finsupp.single a b + F').mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero := by
        rw [Finsupp.mapRange_add (fun _ _ => Nat.cast_add _ _), Finsupp.mapRange_single,
          add_assoc, add_comm (F'.mapRange _ _)]
      rw [e] at h2
      linarith
  -- effective divisors
  have heff : ∀ E, (∀ q, 0 ≤ E q) → χ E = complexFibreAnalyticDivisorDeg E - g + 1 := by
    intro E hE
    have h := (complexFibreAnalyticRiemannRochAt_of_nonneg C σ hSmooth E hE).2.2
    rw [homega] at h
    exact h
  -- the lower bound for every divisor
  have hlower : ∀ D, complexFibreAnalyticDivisorDeg D - g + 1 ≤ χ D := by
    intro D
    let F : ComplexRationalPoint C σ →₀ ℕ := (-D).mapRange Int.toNat Int.toNat_zero
    let Dp : ComplexFibreAnalyticDivisor C σ :=
      (D.mapRange Int.toNat Int.toNat_zero).mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero
    have e : D + F.mapRange (fun n : ℕ => (n : ℤ)) Nat.cast_zero = Dp := by
      ext q
      simp only [F, Dp, Finsupp.coe_add, Pi.add_apply, Finsupp.mapRange_apply, Finsupp.coe_neg,
        Pi.neg_apply]
      omega
    have h1 := hmono F D
    rw [e] at h1
    have h2 := heff Dp (fun q => by simp [Dp])
    linarith
  -- `deg K = -2`
  have hdegK : complexFibreAnalyticDivisorDeg Kd = 2 * g - 2 := by
    have h := hlower Kd
    have h1 : h0 Kd = g := by
      have := homega 0
      rw [sub_zero] at this
      rw [← this]
      simp only [g]
      exact_mod_cast complexFibreAnalyticOmega_zero_finrank C σ hSmooth
    have h2 : h0 (Kd - Kd) = 1 := by
      rw [sub_self]
      simp only [h0]
      exact_mod_cast complexFibreAnalyticL_zero_finrank C σ hSmooth
    simp only [χ] at h
    rw [hg0] at h h1 ⊢
    linarith
  intro D
  have hl := hlower D
  have hu := hlower (Kd - D)
  have hsym : χ (Kd - D) = -χ D := by
    simp only [χ, sub_sub_cancel]
    ring
  rw [hsym, complexFibreAnalyticDivisorDeg_sub, hdegK] at hu
  refine ⟨complexFibreAnalyticL_finiteDimensional D, W.omega_finiteDimensional D, ?_⟩
  rw [homega]
  change χ D = _
  linarith

end ArithCoh.Archimedean
