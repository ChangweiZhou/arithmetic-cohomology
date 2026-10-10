module

public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The χ-section product formula, from the base product formula

This module proves the structural core of the χ-section product formula
`18·hF = chiDiv − archChiSum` (roadmap M4, part (d)) from Mathlib's number-field
product formula (`NumberField.prod_abs_eq_one`), shrinking M4's named
hypothesis `ChiProductFormula` to the minimal realization bridges.

**Mathematics.** For a rational section `s` of a metrized line bundle over
`Spec 𝓞 K`, the Arakelov degree is the sum over all places of the local
contributions `−log ‖s‖_v`. Two facts, both proved here:

1. **Well-definedness (the product formula).** Replacing `s` by `x·s`
   (`x ∈ K*`) shifts each local contribution by `−log|x|_v`; the total shift
   is `−log(∏_v |x|_v) = −log 1 = 0` by the product formula. Hence the degree
   does not depend on the chosen section (`arakDegree_scale`).
2. **Tensor-power rule.** For `s^⊗n` on `L^⊗n`, every local contribution
   scales by `n`, so the degree scales by `n` (`arakDegree_pow`).

Combining them: the χ-section's degree-data on `λ^18` is (up to the scalar
relating χ to an 18th tensor power) the 18th tensor power of Hodge data, so
its Arakelov degree is `18` times the Hodge degree (`arakDegree_chi_eq`).
The `18` is the tensor power `λ^18`; the product formula is what makes the
degree well-defined.

**What remains as input** (in `PetriChiLedger.ChiProductFormula`, shrunk):
that the repo's numbers `hF`, `chiDiv`, `archChiSum` realize actual Arakelov
degree data — i.e. `hF` is the Arakelov degree of the metrized Hodge bundle
and `chiDiv − archChiSum` is the Arakelov degree of χ on `λ^18`. The
normalization bridges (the repo's unweighted numerical conventions vs. the
weighted Arakelov degrees) and the geometric section data live there, not here.
This module itself has no geometric hypotheses.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open NumberField
open scoped BigOperators

namespace ArithCoh.Parshin.ChiProduct

variable {K : Type*} [Field K] [NumberField K]

/-- Local degree data of a rational section of a metrized line bundle:
`fin v = −log ‖s‖_v` at the finite places (finitely supported),
`arch w = −w.mult * log ‖s‖_w` at the infinite places. -/
structure SectionDegreeData (K : Type*) [Field K] [NumberField K] where
  fin : FinitePlace K → ℝ
  finSupp : (Function.support fin).Finite
  arch : InfinitePlace K → ℝ

/-- The Arakelov degree: sum of the local contributions. -/
def arakDegree (d : SectionDegreeData K) : ℝ :=
  ∑ᶠ v, d.fin v + ∑ w, d.arch w

/-- A finite-place absolute value is positive on nonzero elements. -/
theorem finPlace_pos (v : FinitePlace K) {x : K} (hx : x ≠ 0) : 0 < v x :=
  v.val.pos hx

omit [NumberField K] in
/-- An infinite-place absolute value is positive on nonzero elements. -/
theorem infPlace_pos (w : InfinitePlace K) {x : K} (hx : x ≠ 0) : 0 < w x :=
  w.1.pos hx

/-- The function `v ↦ log (v x)` has finite support. -/
theorem support_log_finite {x : K} (hx : x ≠ 0) :
    (Function.support fun v : FinitePlace K => Real.log (v x)).Finite := by
  apply (FinitePlace.mulSupport_finite hx).subset
  intro v hv
  simp only [Function.mem_support, Function.mem_mulSupport, ne_eq] at hv ⊢
  intro hcon
  exact hv (by rw [hcon, Real.log_one])

/-- `Real.log` of the finite-place product is the finsum of the logs. -/
theorem log_finprod_abs {x : K} (hx : x ≠ 0) :
    Real.log (∏ᶠ v : FinitePlace K, v x) = ∑ᶠ v : FinitePlace K, Real.log (v x) := by
  have hpos : ∀ v : FinitePlace K, 0 < v x := fun v => finPlace_pos v hx
  have hfin : (Function.mulSupport fun v : FinitePlace K => v x).Finite :=
    FinitePlace.mulSupport_finite hx
  have hsup_eq : Function.support (fun v : FinitePlace K => Real.log (v x))
      = Function.mulSupport (fun v : FinitePlace K => v x) := by
    ext v
    simp only [Function.mem_support, Function.mem_mulSupport, ne_eq]
    constructor
    · intro h h1
      exact h (by rw [h1, Real.log_one])
    · intro h h0
      apply h
      rw [Real.log_eq_zero] at h0
      rcases h0 with h0 | h1 | hneg
      · linarith [hpos v]
      · exact h1
      · linarith [hpos v]
  have hlog : (Function.support fun v : FinitePlace K => Real.log (v x)).Finite :=
    hsup_eq.symm ▸ hfin
  have hfinset_eq : hfin.toFinset = hlog.toFinset := by
    apply Finset.ext
    intro v
    simp only [Set.Finite.mem_toFinset]
    rw [hsup_eq]
  classical
  calc Real.log (∏ᶠ v : FinitePlace K, v x)
      = ∑ v ∈ hfin.toFinset, Real.log (v x) := by
        have h1 : (∏ᶠ v : FinitePlace K, v x)
            = ∏ v ∈ hfin.toFinset, v x :=
          finprod_eq_prod_of_mulSupport_toFinset_subset _ hfin (fun _ hx => hx)
        rw [h1, Real.log_prod (fun v _ => ne_of_gt (hpos v))]
    _ = ∑ v ∈ hlog.toFinset, Real.log (v x) := by rw [← hfinset_eq]
    _ = ∑ᶠ v : FinitePlace K, Real.log (v x) :=
        (finsum_eq_sum_of_support_toFinset_subset _ hlog (fun _ hx => hx)).symm

/-- Log form of the product formula: the local log-absolute-values sum to zero. -/
theorem log_prod_formula {x : K} (hx : x ≠ 0) :
    (∑ᶠ v : FinitePlace K, Real.log (v x))
      + ∑ w : InfinitePlace K, ((w.mult : ℝ) * Real.log (w x)) = 0 := by
  have hprod := NumberField.prod_abs_eq_one (K := K) hx
  have hA : (∏ w : InfinitePlace K, w x ^ w.mult) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact one_ne_zero hprod.symm
  have hB : (∏ᶠ v : FinitePlace K, v x) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact one_ne_zero hprod.symm
  have hlog : Real.log ((∏ w : InfinitePlace K, w x ^ w.mult)
      * ∏ᶠ v : FinitePlace K, v x) = 0 := by
    rw [hprod, Real.log_one]
  rw [Real.log_mul hA hB, log_finprod_abs hx] at hlog
  have hinf : Real.log (∏ w : InfinitePlace K, w x ^ w.mult)
      = ∑ w : InfinitePlace K, ((w.mult : ℝ) * Real.log (w x)) := by
    rw [Real.log_prod (fun w _ => pow_ne_zero _
      (ne_of_gt (infPlace_pos w hx)))]
    apply Finset.sum_congr rfl
    intro w _
    rw [Real.log_pow]
  rw [hinf] at hlog
  linarith

/-- Scale section data by `x ≠ 0`: local contributions shift by `−log|x|`. -/
def scaleData (d : SectionDegreeData K) (x : K) (hx : x ≠ 0) :
    SectionDegreeData K where
  fin := fun v => d.fin v - Real.log (v x)
  finSupp := by
    have hlog := support_log_finite (K := K) (x := x) hx
    refine Set.Finite.subset (hlog.union d.finSupp) fun v hv => ?_
    simp only [Function.mem_support, ne_eq, Set.mem_union] at hv ⊢
    by_cases h1 : d.fin v = 0
    · left
      intro h2
      exact hv (by rw [h1, h2, sub_zero])
    · exact Or.inr h1
  arch := fun w => d.arch w - (w.mult : ℝ) * Real.log (w x)

/-- **Well-definedness (the product formula).** Scaling the section by
`x ≠ 0` does not change the Arakelov degree: the local shifts sum to zero
by `log_prod_formula`. -/
theorem arakDegree_scale (d : SectionDegreeData K) {x : K} (hx : x ≠ 0) :
    arakDegree (scaleData d x hx) = arakDegree d := by
  have hlog := support_log_finite (K := K) (x := x) hx
  have e1 : (∑ᶠ v : FinitePlace K, (d.fin v - Real.log (v x)))
      = ((∑ᶠ v : FinitePlace K, d.fin v)
        - (∑ᶠ v : FinitePlace K, Real.log (v x))) :=
    finsum_sub_distrib d.finSupp hlog
  have e2 : ∑ w : InfinitePlace K, (d.arch w - (w.mult : ℝ) * Real.log (w x))
      = (∑ w, d.arch w)
        - ∑ w : InfinitePlace K, ((w.mult : ℝ) * Real.log (w x)) := by
    rw [← Finset.sum_sub_distrib]
  have hzero := log_prod_formula (K := K) hx
  have hunfold : arakDegree (scaleData d x hx)
      = (∑ᶠ v : FinitePlace K, (d.fin v - Real.log (v x)))
        + ∑ w : InfinitePlace K, (d.arch w - (w.mult : ℝ) * Real.log (w x)) := rfl
  rw [hunfold, e1, e2]
  unfold arakDegree
  linarith

/-- Tensor power of section data: `s ↦ s^⊗n` scales local degrees by `n`. -/
def powData (n : ℕ) (d : SectionDegreeData K) : SectionDegreeData K where
  fin := fun v => (n : ℝ) * d.fin v
  finSupp := d.finSupp.subset fun v hv => by
    simp only [Function.mem_support, ne_eq] at hv ⊢
    intro h0
    exact hv (by rw [h0, mul_zero])
  arch := fun w => (n : ℝ) * d.arch w

/-- **Tensor-power rule.** The degree of the `n`-th tensor power is `n` times
the degree. -/
theorem arakDegree_pow (d : SectionDegreeData K) (n : ℕ) :
    arakDegree (powData n d) = (n : ℝ) * arakDegree d := by
  have e1 : ∑ᶠ v : FinitePlace K, ((n : ℝ) * d.fin v)
      = (n : ℝ) * ∑ᶠ v, d.fin v := by
    have h : ∑ᶠ v : FinitePlace K, ((n : ℝ) * d.fin v)
        = ∑ᶠ v, (d.fin v * n) :=
      finsum_congr fun v => mul_comm _ _
    rw [h, ← finsum_mul, mul_comm]
  have e2 : (∑ w : InfinitePlace K, ((n : ℝ) * d.arch w))
      = (n : ℝ) * ∑ w : InfinitePlace K, d.arch w := by
    rw [Finset.mul_sum]
  have hunfold : arakDegree (powData n d)
      = (∑ᶠ v : FinitePlace K, ((n : ℝ) * d.fin v))
        + ∑ w : InfinitePlace K, ((n : ℝ) * d.arch w) := rfl
  rw [hunfold, e1, e2]
  unfold arakDegree
  ring

/-- **The 18.** The Arakelov degree of χ-data on `λ^18` — realized as the
18th tensor power of Hodge data up to the scalar `x` — is 18 times the Hodge
degree. The product formula (`arakDegree_scale`) gives well-definedness; the
tensor-power rule (`arakDegree_pow`) gives the 18. -/
theorem arakDegree_chi_eq (chiData hodgeData : SectionDegreeData K)
    {x : K} (hx : x ≠ 0)
    (hratio : chiData = scaleData (powData 18 hodgeData) x hx) :
    arakDegree chiData = 18 * arakDegree hodgeData := by
  rw [hratio, arakDegree_scale _ hx, arakDegree_pow]
  norm_num

end ArithCoh.Parshin.ChiProduct
