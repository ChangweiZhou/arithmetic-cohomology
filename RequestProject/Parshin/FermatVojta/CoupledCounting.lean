module

public import Mathlib

/-!
# Field discriminants and truncated counting under a cover

These are finite-place arithmetic consumers, with explicit extension data.
The fundamental equality `sum e_w f_w = [E' : E]`, residue-degree weights,
boundary support, and the tame different formula are standard arithmetic
inputs. They are not geometric ramification indices of the curve cover.

The resulting identity is the tame calculation in Vojta's author-hosted
Diophantine Approximation and Nevanlinna Theory, Proposition 31.2, pp. 219--221:
https://math.berkeley.edu/~vojta/cime/cime.pdf . It supplies a correct route
to Lemma 3.5 of https://arxiv.org/pdf/math/9806171 . A bounded global comparison
for excluded wild places remains an explicit input. No Vojta conjecture,
arithmetic-discriminant comparison, or field-saving theorem is proved here.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatVojta

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]

/-- Boundary mass at a base place, measured with its log residue cardinality. -/
def boundaryWeight (boundary : Finset V) (weight : V → ℝ) (v : V) : ℝ :=
  if v ∈ boundary then weight v else 0

/-- The normalized truncated count on the base point's defining field. -/
def baseTruncatedCount (boundary : Finset V) (weight : V → ℝ)
    (baseDegree : ℝ) : ℝ :=
  (∑ v, boundaryWeight boundary weight v) / baseDegree

/-- Upstairs count: log residue cardinalities are multiplied by `f_w`. -/
def liftTruncatedCount (above : W → V) (f : W → ℕ)
    (boundary : Finset V) (weight : V → ℝ) (baseDegree : ℝ)
    (relativeDegree : ℕ) : ℝ :=
  (∑ w, (f w : ℝ) * boundaryWeight boundary weight (above w)) /
    (baseDegree * (relativeDegree : ℝ))

/-- Normalized relative field different, with its actual local exponents. -/
def relativeDifferentCost (above : W → V) (f : W → ℕ)
    (differentExponent : W → ℝ) (weight : V → ℝ)
    (baseDegree : ℝ) (relativeDegree : ℕ) : ℝ :=
  (∑ w, differentExponent w * (f w : ℝ) * weight (above w)) /
    (baseDegree * (relativeDegree : ℝ))

/-- Reassemble residue-degree weights using the actual field-extension
fundamental equality at each base place. -/
theorem weighted_fiber_sum (above : W → V) (e f : W → ℕ)
    (relativeDegree : ℕ)
    (hfundamental : ∀ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
      e w * f w = relativeDegree) (a : V → ℝ) :
    (∑ w, (e w : ℝ) * (f w : ℝ) * a (above w)) =
      (relativeDegree : ℝ) * ∑ v, a v := by
  classical
  have hfundamentalR (v : V) :
      (∑ w ∈ Finset.univ.filter (fun w => above w = v),
        (e w : ℝ) * (f w : ℝ)) = (relativeDegree : ℝ) := by
    exact_mod_cast hfundamental v
  calc
    _ = ∑ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
        (e w : ℝ) * (f w : ℝ) * a (above w) :=
      (Finset.sum_fiberwise Finset.univ above
        (fun w => (e w : ℝ) * (f w : ℝ) * a (above w))).symm
    _ = ∑ v, (∑ w ∈ Finset.univ.filter (fun w => above w = v),
        (e w : ℝ) * (f w : ℝ)) * a v := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro w hw
      rw [(Finset.mem_filter.mp hw).2]
    _ = ∑ v, (relativeDegree : ℝ) * a v := by
      simp_rw [hfundamentalR]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- The local identity couples the field different and both truncated
counts. The support condition includes unramifiedness away from the boundary.
No assertion identifies `e w` with the curve cover's multiplicity. -/
theorem tame_coupled_identity (above : W → V) (e f : W → ℕ)
    (boundary : Finset V) (weight : V → ℝ) (differentExponent : W → ℝ)
    {baseDegree : ℝ} (hbaseDegree : 0 < baseDegree)
    {relativeDegree : ℕ} (hrelativeDegree : 0 < relativeDegree)
    (hfundamental : ∀ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
      e w * f w = relativeDegree)
    (htameSupport : ∀ w, differentExponent w =
      if above w ∈ boundary then (e w : ℝ) - 1 else 0) :
    relativeDifferentCost above f differentExponent weight baseDegree relativeDegree =
      baseTruncatedCount boundary weight baseDegree -
        liftTruncatedCount above f boundary weight baseDegree relativeDegree := by
  have hsum := weighted_fiber_sum above e f relativeDegree hfundamental
    (boundaryWeight boundary weight)
  have hlocal (w : W) :
      differentExponent w * (f w : ℝ) * weight (above w) =
        (e w : ℝ) * (f w : ℝ) * boundaryWeight boundary weight (above w) -
          (f w : ℝ) * boundaryWeight boundary weight (above w) := by
    rw [htameSupport w]
    by_cases hw : above w ∈ boundary
    · simp only [hw, if_true, boundaryWeight]
      ring
    · simp [hw, boundaryWeight]
  unfold relativeDifferentCost baseTruncatedCount liftTruncatedCount
  simp_rw [hlocal]
  rw [Finset.sum_sub_distrib, hsum]
  have hd : (relativeDegree : ℝ) ≠ 0 := by exact_mod_cast hrelativeDegree.ne'
  field_simp [hbaseDegree.ne', hd]

/-- The global field-discriminant comparison retains the excluded-place
correction. In applications its boundedness needs the degree bound. -/
theorem global_coupled_identity {baseFieldDisc liftFieldDisc baseCount liftCount
    tameCost correction : ℝ}
    (hfinite : tameCost = baseCount - liftCount)
    (hglobal : liftFieldDisc - baseFieldDisc = tameCost + correction) :
    liftCount + liftFieldDisc = baseCount + baseFieldDisc + correction := by
  linarith

/-- Bounded wild/global comparison supplies the needed one-sided bound. -/
theorem global_coupled_upper {baseFieldDisc liftFieldDisc baseCount liftCount
    tameCost correction C : ℝ}
    (hfinite : tameCost = baseCount - liftCount)
    (hglobal : liftFieldDisc - baseFieldDisc = tameCost + correction)
    (hcorrection : correction ≤ C) :
    liftCount + liftFieldDisc ≤ baseCount + baseFieldDisc + C := by
  have h := global_coupled_identity hfinite hglobal
  linarith

/-- Untruncated upstairs counting can be paid for by the divisor-height
fraction. This is the coupled form of Vojta 1998, Lemma 3.5. -/
theorem lemma35_coupled_upper {baseFieldDisc liftFieldDisc baseCount liftCount
    upstairsCount divisorHeight reciprocalIndex globalConstant countConstant : ℝ}
    (hcoupled : liftCount + liftFieldDisc ≤
      baseCount + baseFieldDisc + globalConstant)
    (hexcess : upstairsCount - liftCount ≤
      reciprocalIndex * divisorHeight + countConstant) :
    upstairsCount + liftFieldDisc ≤ baseCount + baseFieldDisc +
      reciprocalIndex * divisorHeight + (globalConstant + countConstant) := by
  linarith

end ArithCoh.Parshin.FermatVojta
