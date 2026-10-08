module

public import RequestProject.Parshin.FermatVojta.CoupledCounting

/-!
# Counting from contact orders under a cover

The geometric cover multiplicity `n` and the field ramification indices
`e w` are distinct. Their relationship to contact orders is the supplied
pullback identity `n * s w = e w * m (above w)`, rather than an equality
between `n` and `e w`. Together with the field-extension fundamental equality,
this proves the exact normalization of untruncated counting.

A height decomposition with nonnegative proximity then proves the upstairs
untruncated excess bound. Combining it with the tame field different and a
bounded excluded-place correction produces the standard coupled comparison.
Actual models, contact orders, heights, and number fields are not constructed
here; their usual geometric and arithmetic identities remain explicit inputs.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.FermatVojta

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]

/-- Untruncated counting on the base, using its actual contact multiplicities. -/
def baseMultiplicityCount (m : V → ℕ) (weight : V → ℝ) (baseDegree : ℝ) : ℝ :=
  (∑ v, (m v : ℝ) * weight v) / baseDegree

/-- Untruncated counting upstairs, with residue-degree weights and normalization
by the entire degree of the point field. -/
def liftMultiplicityCount (above : W → V) (s f : W → ℕ) (weight : V → ℝ)
    (baseDegree : ℝ) (relativeDegree : ℕ) : ℝ :=
  (∑ w, (s w : ℝ) * (f w : ℝ) * weight (above w)) /
    (baseDegree * (relativeDegree : ℝ))

/-- The exact normalized counting pullback. Geometric multiplicity and field
ramification remain independent variables throughout this calculation. -/
theorem multiplicityCount_pullback (above : W → V) (m : V → ℕ)
    (s e f : W → ℕ) (weight : V → ℝ)
    {baseDegree : ℝ} (hbaseDegree : 0 < baseDegree)
    {relativeDegree : ℕ} (hrelativeDegree : 0 < relativeDegree)
    (n : ℕ)
    (hfundamental : ∀ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
      e w * f w = relativeDegree)
    (hcontact : ∀ w, n * s w = e w * m (above w)) :
    (n : ℝ) * liftMultiplicityCount above s f weight baseDegree relativeDegree =
      baseMultiplicityCount m weight baseDegree := by
  have hcontactR (w : W) :
      (n : ℝ) * (s w : ℝ) = (e w : ℝ) * (m (above w) : ℝ) := by
    exact_mod_cast hcontact w
  have hlocal (w : W) :
      (n : ℝ) * ((s w : ℝ) * (f w : ℝ) * weight (above w)) =
        (e w : ℝ) * (f w : ℝ) * ((m (above w) : ℝ) * weight (above w)) := by
    calc
      _ = ((n : ℝ) * (s w : ℝ)) * (f w : ℝ) * weight (above w) := by ring
      _ = ((e w : ℝ) * (m (above w) : ℝ)) * (f w : ℝ) * weight (above w) := by
        rw [hcontactR]
      _ = _ := by ring
  have hsum :
      (n : ℝ) * (∑ w, (s w : ℝ) * (f w : ℝ) * weight (above w)) =
        (relativeDegree : ℝ) * ∑ v, (m v : ℝ) * weight v := by
    rw [Finset.mul_sum]
    simp_rw [hlocal]
    exact weighted_fiber_sum above e f relativeDegree hfundamental
      (fun v => (m v : ℝ) * weight v)
  have hd : (relativeDegree : ℝ) ≠ 0 := by exact_mod_cast hrelativeDegree.ne'
  unfold liftMultiplicityCount baseMultiplicityCount
  field_simp [hbaseDegree.ne', hd]
  nlinarith [hsum]

/-- The upstairs untruncated count is the base count divided by the geometric
cover multiplicity; no field ramification index is replaced by that multiplicity. -/
theorem liftMultiplicityCount_eq_div (above : W → V) (m : V → ℕ)
    (s e f : W → ℕ) (weight : V → ℝ)
    {baseDegree : ℝ} (hbaseDegree : 0 < baseDegree)
    {relativeDegree : ℕ} (hrelativeDegree : 0 < relativeDegree)
    {n : ℕ} (hn : 0 < n)
    (hfundamental : ∀ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
      e w * f w = relativeDegree)
    (hcontact : ∀ w, n * s w = e w * m (above w)) :
    liftMultiplicityCount above s f weight baseDegree relativeDegree =
      baseMultiplicityCount m weight baseDegree / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  apply (eq_div_iff hnR).mpr
  rw [mul_comm]
  exact multiplicityCount_pullback above m s e f weight hbaseDegree
    hrelativeDegree n hfundamental hcontact

omit [Fintype V] in
/-- Truncated counting is nonnegative for nonnegative residue weights. Natural
residue degrees already supply nonnegativity; strict positivity is unnecessary. -/
theorem liftTruncatedCount_nonneg (above : W → V) (f : W → ℕ)
    (boundary : Finset V) (weight : V → ℝ)
    {baseDegree : ℝ} (hbaseDegree : 0 < baseDegree)
    {relativeDegree : ℕ} (hrelativeDegree : 0 < relativeDegree)
    (hweight : ∀ v, 0 ≤ weight v) :
    0 ≤ liftTruncatedCount above f boundary weight baseDegree relativeDegree := by
  unfold liftTruncatedCount
  apply div_nonneg
  · apply Finset.sum_nonneg
    intro w _
    apply mul_nonneg (Nat.cast_nonneg _)
    unfold boundaryWeight
    split_ifs
    · exact hweight _
    · exact le_rfl
  · exact (mul_pos hbaseDegree (by exact_mod_cast hrelativeDegree)).le

omit [DecidableEq V] in
/-- The height decomposition gives a count bound while retaining the signed
model error through an absolute bound. -/
theorem baseMultiplicityCount_le_height (m : V → ℕ) (weight : V → ℝ)
    (baseDegree : ℝ) {divisorHeight proximity error C : ℝ}
    (hheight : divisorHeight = baseMultiplicityCount m weight baseDegree + proximity + error)
    (hproximity : 0 ≤ proximity) (herror : |error| ≤ C) :
    baseMultiplicityCount m weight baseDegree ≤ divisorHeight + C := by
  have he := (abs_le.mp herror).1
  linarith

/-- The untruncated excess bound is proved from contact orders and height
decomposition, rather than supplied as the desired final inequality. -/
theorem liftMultiplicityCount_excess_le (above : W → V) (m : V → ℕ)
    (s e f : W → ℕ) (boundary : Finset V) (weight : V → ℝ)
    {baseDegree : ℝ} (hbaseDegree : 0 < baseDegree)
    {relativeDegree : ℕ} (hrelativeDegree : 0 < relativeDegree)
    {n : ℕ} (hn : 0 < n)
    (hfundamental : ∀ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
      e w * f w = relativeDegree)
    (hcontact : ∀ w, n * s w = e w * m (above w))
    (hweight : ∀ v, 0 ≤ weight v)
    {divisorHeight proximity error C : ℝ}
    (hheight : divisorHeight = baseMultiplicityCount m weight baseDegree + proximity + error)
    (hproximity : 0 ≤ proximity) (herror : |error| ≤ C) :
    liftMultiplicityCount above s f weight baseDegree relativeDegree -
        liftTruncatedCount above f boundary weight baseDegree relativeDegree ≤
      (divisorHeight + C) / (n : ℝ) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcount := liftTruncatedCount_nonneg above f boundary weight hbaseDegree
    hrelativeDegree hweight
  have hbase := baseMultiplicityCount_le_height m weight baseDegree hheight hproximity herror
  have hdiv := div_le_div_of_nonneg_right hbase hnR.le
  rw [← liftMultiplicityCount_eq_div above m s e f weight hbaseDegree
    hrelativeDegree hn hfundamental hcontact] at hdiv
  linarith

/-- The standard cover comparison, produced from the exact local identities.
The tame different formula, global relative field-discriminant identity, and
bounded excluded-place correction remain separate arithmetic inputs. -/
theorem standard_cover_coupled_upper (above : W → V) (m : V → ℕ)
    (s e f : W → ℕ) (boundary : Finset V) (weight : V → ℝ)
    (differentExponent : W → ℝ)
    {baseDegree : ℝ} (hbaseDegree : 0 < baseDegree)
    {relativeDegree : ℕ} (hrelativeDegree : 0 < relativeDegree)
    {n : ℕ} (hn : 0 < n)
    (hfundamental : ∀ v, ∑ w ∈ Finset.univ.filter (fun w => above w = v),
      e w * f w = relativeDegree)
    (hcontact : ∀ w, n * s w = e w * m (above w))
    (hweight : ∀ v, 0 ≤ weight v)
    (htameSupport : ∀ w, differentExponent w =
      if above w ∈ boundary then (e w : ℝ) - 1 else 0)
    {baseFieldDisc liftFieldDisc correction globalConstant divisorHeight
      proximity error countConstant : ℝ}
    (hglobal : liftFieldDisc - baseFieldDisc =
      relativeDifferentCost above f differentExponent weight baseDegree relativeDegree + correction)
    (hcorrection : correction ≤ globalConstant)
    (hheight : divisorHeight = baseMultiplicityCount m weight baseDegree + proximity + error)
    (hproximity : 0 ≤ proximity) (herror : |error| ≤ countConstant) :
    liftMultiplicityCount above s f weight baseDegree relativeDegree + liftFieldDisc ≤
      baseTruncatedCount boundary weight baseDegree + baseFieldDisc +
        divisorHeight / (n : ℝ) + (globalConstant + countConstant / (n : ℝ)) := by
  have hfinite := tame_coupled_identity above e f boundary weight differentExponent
    hbaseDegree hrelativeDegree hfundamental htameSupport
  have hcoupled := global_coupled_upper hfinite hglobal hcorrection
  have hexcess := liftMultiplicityCount_excess_le above m s e f boundary weight
    hbaseDegree hrelativeDegree hn hfundamental hcontact hweight hheight hproximity herror
  have hexcess' :
      liftMultiplicityCount above s f weight baseDegree relativeDegree -
          liftTruncatedCount above f boundary weight baseDegree relativeDegree ≤
        (1 / (n : ℝ)) * divisorHeight + countConstant / (n : ℝ) := by
    convert hexcess using 1
    ring
  convert lemma35_coupled_upper hcoupled hexcess' using 1
  ring

end ArithCoh.Parshin.FermatVojta
