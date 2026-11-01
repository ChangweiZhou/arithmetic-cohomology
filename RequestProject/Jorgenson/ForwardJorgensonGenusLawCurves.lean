module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import RequestProject.Jorgenson.ForwardJorgensonGenusLaw

/-!
# Jorgenson §3: Theorem 3.13 for a curve-dependent invariant J

`ForwardJorgensonGenusLaw.lean` proves Theorem 3.13 for a function `A : ℕ → ℝ` of the genus.
Typing the invariant as a function of the genus silently assumes that it is constant on each
genus (review `ROADMAP_REVIEW.md`, B2/B3). This file states and proves the genus law for a
**curve-dependent** invariant `J : Surf → ℝ` (joint decision 1 of `ROADMAP.md`: J is the
analytic invariant 4[log det Δ_S + ½ c_Δ − log‖θ‖²(0,Ω)] of Theorem 1.2). The constancy
statements become explicit, named hypotheses.

## Setting

* `Surf` is a type of surfaces. Concretely, it is the type of admissible data on which J is
  defined: surface, metric, spin structure and so on.
* `genus : Surf → ℕ`, `J : Surf → ℝ`, and a distinguished `P1 : Surf` of genus 0.
* `OneNodePair genus J g₁ g₀` is a same-rate pair of one-node degenerating families
  F₁, F₀ : α → Surf of genera g₁, g₀ along a filter `L` (the pinching length ℓ → 0), with
  bases B₁, B₀ of genera g₁ − 1, g₀ − 1. "Same rate" is encoded by indexing both families by
  one common parameter. The pair carries the paper's limit relation as its field `limit`:

      lim_{t → L} [J(F₁ t) − J(F₀ t)] = J(B₁) − J(B₀).

  The analytic side (Thms 1.2, 2.4, 3.11, 3.12 and Lemma 3.6) will produce this field.
  `limit_of_analytic` shows how: it derives exactly this `Tendsto` from the analytic inputs,
  in the shape of `GenusLaw.OneNodeDegeneration` but with J evaluated on actual surfaces.

## Cited inputs (named `Prop`s; joint decision 2)

* `C1`: J depends only on the genus for g ≥ 3. Source: Deligne 11.3/11.4 with Thm 1.2 and
  Riemann existence.
* `C2`: J is constant on genus 2. **Flagged.** The printed proof leaves this open: Deligne 11.4
  excludes g = 1, 2 (review B3). `B3Counterexample` shows that it cannot be dropped.
  `genusTwo_of_closure` derives it from the iterated-plumbing closure property (review R-a).
* `C1' G₁`: J = 0 on a class `G₁` of genus-1 surfaces. This is the weakest form the argument
  needs: `G₁` has to contain only the genus-1 surfaces that the supplied pairs actually use
  (`PairSupply`). Those are:
  - the fibres of the g₀ = 1 family of the (2,1) pair (plumbed P¹'s, review M1);
  - the genus-1 base of the (2,1) pair;
  - the genus-1 base of the (3,2) pair.
  Note that M1 lists only the first. Under iterated plumbing (R-a/M6) the two bases are
  themselves P¹-plumbing fibres, so "J = 0 on genus-1 plumbing fibres of P¹" is enough
  *provided the bases are chosen as such fibres*.
* `PairSupply.pair21_B₀`: the genus-0 base of the (2,1) pair has the J-value of `P1`. The
  plumbing base is P¹ with a metric that is flat near the marked points, and Def 1.3 uses
  the round metric, so this is metric independence on P¹ (spin Polyakov, review M7).
* `PairSupply`: one pair of genera (g, g − 1) for every g ≥ 2.
* `C0` (optional): J is constant on genus 0. It is used only in `genus_law_all`.

## What is proved

`theorem_3_13_curves` proves J X = (1 − genus X) · J(P1) for these surfaces:

| genus | surfaces covered | how |
|---|---|---|
| ≥ 3 | **all** | C1, the pairs, C2, C1′ and the P¹ normalization |
| 2 | **all** | C2 and the same recursion |
| 1 | the class `G₁` (all genus-1 surfaces if C1′ holds for all of them) | C1′ (tautological) |
| 0 | `P1` itself | trivial |

Further results:
* `genus_law_of_one_le`: with C1′ for all genus-1 surfaces, the law holds on every surface of
  genus ≥ 1.
* `genus_law_base₀`: every genus-0 base of a `G₁`-adapted (2,1) pair has J = J(P1). This is
  derived, not assumed.
* `genus_law_all`: with C0 and C1′ for all genus-1 surfaces, the law holds for every surface.

Without C0, nothing is claimed about other genus-0 surfaces. The pairs only ever see one
genus-0 surface: the base of the (2,1) pair.

**Bridge to `ForwardJorgensonGenusLaw.lean`.** `genusValue` is the function A : ℕ → ℝ with
A g = J of any surface of genus g (for g ≥ 2), A 1 = the J-value of `G₁`, and A 0 = J(P1).
- `J_eq_genusValue` shows A g is J of any genus-g surface.
- `genusValue_recursion` is (3.6), in the exact hypothesis shape of
  `GenusLaw.linear_of_second_difference`.
- `genusValue_one` is `ha1`.
- `PairSupply.adjacent_difference` is the conclusion of `GenusLaw.adjacent_difference` for
  each supplied pair.
- `genusValue_law` is the conclusion of `GenusLaw.theorem_3_13`, obtained from the old
  file's `linear_of_second_difference`.

By review B1, the hypothesis `hdeg` of the old `theorem_3_13` is equivalent to (3.6) alone.
So the old theorem applied to `genusValue` is exactly this corollary. We deliberately do not
inhabit `GenusLaw.OneNodeDegeneration` with free data to restate it (anti-vacuity rule).

## Limits along families: genus-2 members versus genus-2 bases (review B3)

Given C1 and C2, J is eventually constant along every family. The limit relation then
collapses to the adjacent-difference identity (`OneNodePair.adjacent_difference`).

Without C2, the genus-2 family members and the genus-2 bases are different surfaces. The
relations then leave a free constant. `B3Counterexample` is a model with the following
properties:
- it satisfies C1, C1′ (for all genus-1 surfaces), the P¹ normalization and a full
  `PairSupply`;
- it violates the genus law at genus 3 for every c ≠ 0;
- the law holds in it iff c = 0 (`B3Counterexample.genus_law_iff`).

`genusTwo_of_closure` is the R-a repair, with the following hypotheses:
- every admissible genus-2 surface is the base B₁ of a (3,2) pair;
- the genus-2 family of that (3,2) pair is (a reparametrization of) the genus-2 family of a
  fixed (2,1) pair;
- the fibres of that genus-2 family are themselves eventually admissible.
Under these hypotheses J = −J(P1) on admissible genus-2 surfaces, and J = −2 J(P1) on
genus 3. When every genus-2 surface is admissible, C2 follows (`c2_of_closure`), and so does
the law on genus ≥ 2 without assuming C2 (`genus_law_of_closure`). The reparametrization lets
limits along different pairings agree (review m3: tails of 1/n).
`B3Counterexample.closure_without_fibres` shows that the fibre clause cannot be dropped.

## Anti-vacuity (review B1)

**Nothing in this file is evidence about the actual J.** Every pair here is consumed through
its `limit` field. `OneNodePair.const` builds a pair from four surfaces with constant
"families" as soon as J already satisfies J X₁ − J X₀ = J B₁ − J B₀. `LinearModel` uses it
to meet *all* the hypotheses for any value of J(P1).

That is what shows the hypotheses are jointly consistent: the theorem is not vacuously true.
It also shows that `OneNodePair` by itself carries no analytic content. That content must
come from a producer such as `GeometricOneNodePair` → `OneNodePair` (Phase 0 item 2), whose
fields are named concrete definitions:
- `F₁`, `F₀` are actual plumbing fibres;
- `J` is `paperJ`;
- `limit` comes from `limit_of_analytic`, with `rfl`-concrete analytic fields.

Only such a producer, together with genuine proofs of C1′ (or the M1 Tate route), C2 (or R-a)
and the P¹ normalization, turns `theorem_3_13_curves` into a statement about Jorgenson's J.
-/

@[expose] public noncomputable section

open Filter Topology

namespace ArithCoh.Jorgenson.GenusLawCurves

universe u

/-! ### One-node pairs -/

/-- A same-rate pair of one-node degenerating families for a curve-dependent invariant `J`.
`F₁` (genus `g₁`) and `F₀` (genus `g₀`) are indexed by one common parameter, the pinching
length ℓ → 0 along `L`. That common parameter is the paper's Def 3.7, "same rate". Their
irreducible one-node limits have normalizations `B₁`, `B₀` of genera `g₁ − 1`, `g₀ − 1`.
The field `limit` is the relation that Thms 1.2, 2.4, 3.11, 3.12 and Lemma 3.6 produce
(compare `limit_of_analytic`).

Anti-vacuity (B1): this structure is the *interface*. `OneNodePair.const` inhabits it with
constant data whenever `J` already satisfies the relation. -/
structure OneNodePair {Surf : Type u} (genus : Surf → ℕ) (J : Surf → ℝ) (g₁ g₀ : ℕ) where
  /-- parameter space of the common pinching length -/
  α : Type
  /-- the limit ℓ → 0 -/
  L : Filter α
  neBot : L.NeBot
  /-- the genus-`g₁` family -/
  F₁ : α → Surf
  /-- the genus-`g₀` family -/
  F₀ : α → Surf
  /-- normalization of the one-node limit of `F₁` -/
  B₁ : Surf
  /-- normalization of the one-node limit of `F₀` -/
  B₀ : Surf
  genus_F₁ : ∀ᶠ t in L, genus (F₁ t) = g₁
  genus_F₀ : ∀ᶠ t in L, genus (F₀ t) = g₀
  genus_B₁ : genus B₁ + 1 = g₁
  genus_B₀ : genus B₀ + 1 = g₀
  /-- the paper's limit relation lim [J(F₁ ℓ) − J(F₀ ℓ)] = J(B₁) − J(B₀) -/
  limit : Tendsto (fun t => J (F₁ t) - J (F₀ t)) L (𝓝 (J B₁ - J B₀))

namespace OneNodePair

variable {Surf : Type u} {genus : Surf → ℕ} {J : Surf → ℝ} {g₁ g₀ : ℕ}

/-- If `J` is eventually constant along both families, the limit relation is the
adjacent-difference identity: the curve-dependent form of `GenusLaw.adjacent_difference`. -/
theorem adjacent_difference (p : OneNodePair genus J g₁ g₀) {a₁ a₀ : ℝ}
    (h₁ : ∀ᶠ t in p.L, J (p.F₁ t) = a₁) (h₀ : ∀ᶠ t in p.L, J (p.F₀ t) = a₀) :
    a₁ - a₀ = J p.B₁ - J p.B₀ := by
  haveI := p.neBot
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) p.limit
  filter_upwards [h₁, h₀] with t ht₁ ht₀
  rw [ht₁, ht₀]

/-- If `J` converges along the `F₀` family, it converges along the `F₁` family. -/
theorem tendsto_F₁ (p : OneNodePair genus J g₁ g₀) {b : ℝ}
    (h₀ : Tendsto (fun t => J (p.F₀ t)) p.L (𝓝 b)) :
    Tendsto (fun t => J (p.F₁ t)) p.L (𝓝 (J p.B₁ - J p.B₀ + b)) :=
  (p.limit.add h₀).congr fun t => by ring

/-- **Sanity (anti-vacuity, B1).** Constant "families" give a pair as soon as `J` satisfies
the relation on four surfaces of the right genera. So a `OneNodePair` alone proves nothing
about `J`; genuine pairs must come from concrete plumbing families. -/
def const (X₁ X₀ B₁ B₀ : Surf) (hX₁ : genus X₁ = g₁) (hX₀ : genus X₀ = g₀)
    (hB₁ : genus B₁ + 1 = g₁) (hB₀ : genus B₀ + 1 = g₀)
    (h : J X₁ - J X₀ = J B₁ - J B₀) : OneNodePair genus J g₁ g₀ where
  α := Unit
  L := ⊤
  neBot := inferInstance
  F₁ := fun _ => X₁
  F₀ := fun _ => X₀
  B₁ := B₁
  B₀ := B₀
  genus_F₁ := Eventually.of_forall fun _ => hX₁
  genus_F₀ := Eventually.of_forall fun _ => hX₀
  genus_B₁ := hB₁
  genus_B₀ := hB₀
  limit := by rw [← h]; exact tendsto_const_nhds

end OneNodePair

/-- **How the analytic side produces `OneNodePair.limit`.** This is the curve-dependent form
of `GenusLaw.OneNodeDegeneration.adjacent_difference`. Write θᵢ for the term −log‖θ‖²(0,Ω).
Suppose that:
- J is 4[log det Δ_S + ½ c_Δ + θᵢ] on the family members and on the normalizations. This is
  the definition of J (Thm 1.2's right side), so it is `rfl` in a concrete instance.
- Thm 3.12 (`thm312`) and Thm 3.11 (`thm311`) hold.
- Thm 2.4 (`thm24ᵢ`, with the corrected ½ log 2) holds for each family, with
  xᵢ = 2π/(−log|τᵢ|²).
- Lemma 3.6 (`lemma36ᵢ`, at the same rate ℓ) holds.

Then lim [J₁ − J₀] = JB₁ − JB₀. -/
theorem limit_of_analytic {α : Type*} {L : Filter α} (J₁ J₀ : α → ℝ) (JB₁ JB₀ : ℝ)
    (ℓ logDetS₁ logDetS₀ c₁ c₀ theta₁ theta₀ x₁ x₀ : α → ℝ)
    (logDetS₁' logDetS₀' c₁' c₀' theta₁' theta₀' : ℝ)
    (hJ₁ : ∀ᶠ t in L, J₁ t = 4 * (logDetS₁ t + c₁ t / 2 + theta₁ t))
    (hJ₀ : ∀ᶠ t in L, J₀ t = 4 * (logDetS₀ t + c₀ t / 2 + theta₀ t))
    (hJB₁ : JB₁ = 4 * (logDetS₁' + c₁' / 2 + theta₁'))
    (hJB₀ : JB₀ = 4 * (logDetS₀' + c₀' / 2 + theta₀'))
    (thm312 : Tendsto (fun t => logDetS₁ t - logDetS₀ t) L (𝓝 (logDetS₁' - logDetS₀')))
    (thm311 : Tendsto (fun t => c₁ t - c₀ t) L (𝓝 (c₁' - c₀')))
    (thm24₁ : Tendsto
      (fun t => theta₁ t - (Real.log (x₁ t) / 2 + Real.log 2 / 2 + theta₁')) L (𝓝 0))
    (thm24₀ : Tendsto
      (fun t => theta₀ t - (Real.log (x₀ t) / 2 + Real.log 2 / 2 + theta₀')) L (𝓝 0))
    (ℓ_pos : ∀ᶠ t in L, 0 < ℓ t)
    (lemma36₁ : Tendsto (fun t => x₁ t / ℓ t) L (𝓝 (1 / (2 * Real.pi))))
    (lemma36₀ : Tendsto (fun t => x₀ t / ℓ t) L (𝓝 (1 / (2 * Real.pi)))) :
    Tendsto (fun t => J₁ t - J₀ t) L (𝓝 (JB₁ - JB₀)) := by
  have hll := GenusLaw.loglog_difference_tendsto_zero ℓ x₁ x₀ (1 / (2 * Real.pi))
    (by positivity) ℓ_pos lemma36₁ lemma36₀
  have hθ : Tendsto (fun t => theta₁ t - theta₀ t) L (𝓝 (theta₁' - theta₀')) := by
    have h := (thm24₁.sub thm24₀).add hll
    rw [sub_zero, zero_add] at h
    have h' := h.add_const (theta₁' - theta₀')
    rw [zero_add] at h'
    exact h'.congr fun t => by ring
  have hsum := ((thm312.add (thm311.div_const 2)).add hθ).const_mul 4
  have htarget : JB₁ - JB₀ =
      4 * ((logDetS₁' - logDetS₀') + (c₁' - c₀') / 2 + (theta₁' - theta₀')) := by
    rw [hJB₁, hJB₀]; ring
  rw [htarget]
  refine hsum.congr' ?_
  filter_upwards [hJ₁, hJ₀] with t h1 h0
  rw [h1, h0]; ring

/-! ### Cited inputs -/

section Inputs

variable {Surf : Type u}

/-- **C1** (Deligne 11.3/11.4, Thm 1.2, Riemann existence; permanently cited, review M5).
J depends only on the genus for g ≥ 3. -/
def C1 (genus : Surf → ℕ) (J : Surf → ℝ) : Prop :=
  ∀ X Y, 3 ≤ genus X → genus Y = genus X → J Y = J X

/-- **C2** (flagged; review B3). J is constant on genus 2. Deligne 11.4 excludes g = 2, and
the printed proof of Thm 3.13 leaves this open. `B3Counterexample` shows it is not redundant
here, and `c2_of_closure` derives it from the iterated-plumbing closure (R-a). -/
def C2 (genus : Surf → ℕ) (J : Surf → ℝ) : Prop :=
  ∀ X Y, genus X = 2 → genus Y = 2 → J Y = J X

/-- **C1′** on a class `G₁` (review M1). Members of `G₁` have genus 1 and J = 0. The
argument needs it only for the genus-1 surfaces used by the supplied pairs (`PairSupply`):
the fibres of the g₀ = 1 family and two genus-1 bases. Take `G₁ := (genus · = 1)` for the
strong form. -/
def C1' (genus : Surf → ℕ) (J : Surf → ℝ) (G₁ : Surf → Prop) : Prop :=
  ∀ X, G₁ X → genus X = 1 ∧ J X = 0

/-- **C0** (optional). J is constant on genus 0, with value J(P1). The pairs never imply it;
it is used only in `genus_law_all`. -/
def C0 (genus : Surf → ℕ) (J : Surf → ℝ) (P1 : Surf) : Prop :=
  ∀ X, genus X = 0 → J X = J P1

/-- A supply of one-node pairs of genera (n + 2, n + 1), i.e. (g, g − 1) for every g ≥ 2,
that is adapted at low genus. Its genus-1 surfaces lie in `G₁`, and its genus-0 base has the
J-value of `P1`. -/
structure PairSupply (genus : Surf → ℕ) (J : Surf → ℝ) (P1 : Surf) (G₁ : Surf → Prop) where
  /-- the (n + 2, n + 1) pair -/
  pair : (n : ℕ) → OneNodePair genus J (n + 2) (n + 1)
  /-- (2,1): the genus-0 base is P¹ up to J. This is metric independence on P¹ (M7). -/
  pair21_B₀ : J (pair 0).B₀ = J P1
  /-- (2,1): the genus-1 base (normalization of the genus-2 one-node limit) lies in `G₁` -/
  pair21_B₁ : G₁ (pair 0).B₁
  /-- (2,1): the fibres of the g₀ = 1 family (plumbed P¹'s) eventually lie in `G₁` -/
  pair21_F₀ : ∀ᶠ t in (pair 0).L, G₁ ((pair 0).F₀ t)
  /-- (3,2): the genus-1 base of the genus-2 family lies in `G₁` -/
  pair32_B₀ : G₁ (pair 1).B₀

/-- With C1′ for *all* genus-1 surfaces, the `G₁` conditions are automatic. -/
def PairSupply.ofGenusOne {genus : Surf → ℕ} {J : Surf → ℝ} {P1 : Surf}
    (pair : (n : ℕ) → OneNodePair genus J (n + 2) (n + 1)) (h : J (pair 0).B₀ = J P1) :
    PairSupply genus J P1 (fun X => genus X = 1) where
  pair := pair
  pair21_B₀ := h
  pair21_B₁ := by have := (pair 0).genus_B₁; omega
  pair21_F₀ := (pair 0).genus_F₀
  pair32_B₀ := by have := (pair 1).genus_B₀; omega

end Inputs

/-! ### The genus function `A` (bridge to `ForwardJorgensonGenusLaw.lean`) -/

section GenusValue

variable {Surf : Type u}

open Classical in
/-- The J-value of a class of surfaces: J at a chosen member (0 if the class is empty). -/
def classValue (J : Surf → ℝ) (S : Surf → Prop) : ℝ :=
  if h : ∃ X, S X then J h.choose else 0

theorem classValue_eq {J : Surf → ℝ} {S : Surf → Prop}
    (hS : ∀ X Y, S X → S Y → J Y = J X) {X : Surf} (hX : S X) : J X = classValue J S := by
  have h : ∃ X, S X := ⟨X, hX⟩
  unfold classValue
  rw [dif_pos h]
  exact hS _ _ h.choose_spec hX

/-- The genus function A : ℕ → ℝ of the old file:
- A 0 = J(P1);
- A 1 = the J-value of the class `G₁`;
- A g = J of a chosen genus-g surface, for g ≥ 2.
By `J_eq_genusValue`, under C1 and C2, A g is J of *any* surface of genus g ≥ 2. -/
def genusValue (genus : Surf → ℕ) (J : Surf → ℝ) (P1 : Surf) (G₁ : Surf → Prop) : ℕ → ℝ
  | 0 => J P1
  | 1 => classValue J G₁
  | g + 2 => classValue J (fun X => genus X = g + 2)

variable {genus : Surf → ℕ} {J : Surf → ℝ} {P1 : Surf} {G₁ : Surf → Prop}

theorem genusValue_zero : genusValue genus J P1 G₁ 0 = J P1 := rfl

/-- `ha1`: A 1 = 0 (from C1′). -/
theorem genusValue_one (h1' : C1' genus J G₁) : genusValue genus J P1 G₁ 1 = 0 := by
  show classValue J G₁ = 0
  unfold classValue
  split_ifs with h
  · exact (h1' _ h.choose_spec).2
  · rfl

/-- J on `G₁` is A 1. -/
theorem J_eq_genusValue_one (h1' : C1' genus J G₁) {X : Surf} (hX : G₁ X) :
    J X = genusValue genus J P1 G₁ 1 := by
  rw [genusValue_one h1', (h1' X hX).2]

/-- Under C1 and C2, every surface of genus m ≥ 2 has J = A m. -/
theorem J_eq_genusValue (h1 : C1 genus J) (h2 : C2 genus J) {X : Surf} {m : ℕ}
    (hX : genus X = m) (hm : 2 ≤ m) : J X = genusValue genus J P1 G₁ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  show J X = classValue J (fun Y => genus Y = k + 2)
  refine classValue_eq (fun Y Z hY hZ => ?_) hX
  rcases k with _ | k
  · exact h2 Y Z hY hZ
  · exact h1 Y Z (by omega) (by omega)

/-- Each supplied pair gives the old `GenusLaw.adjacent_difference` identity for `A`:
A(n+2) − A(n+1) = A(n+1) − A(n). -/
theorem PairSupply.recursion (h1 : C1 genus J) (h2 : C2 genus J) (h1' : C1' genus J G₁)
    (S : PairSupply genus J P1 G₁) (n : ℕ) :
    genusValue genus J P1 G₁ (n + 2) - genusValue genus J P1 G₁ (n + 1) =
      genusValue genus J P1 G₁ (n + 1) - genusValue genus J P1 G₁ n := by
  have hF₁ : ∀ᶠ t in (S.pair n).L, J ((S.pair n).F₁ t) = genusValue genus J P1 G₁ (n + 2) :=
    (S.pair n).genus_F₁.mono fun t ht => J_eq_genusValue h1 h2 ht (by omega)
  have hF₀ : ∀ᶠ t in (S.pair n).L, J ((S.pair n).F₀ t) = genusValue genus J P1 G₁ (n + 1) := by
    rcases n with _ | n
    · exact S.pair21_F₀.mono fun t ht => J_eq_genusValue_one h1' ht
    · exact (S.pair (n + 1)).genus_F₀.mono fun t ht => J_eq_genusValue h1 h2 ht (by omega)
  have hB₁ : J (S.pair n).B₁ = genusValue genus J P1 G₁ (n + 1) := by
    rcases n with _ | n
    · exact J_eq_genusValue_one h1' S.pair21_B₁
    · exact J_eq_genusValue h1 h2 (by have := (S.pair (n + 1)).genus_B₁; omega) (by omega)
  have hB₀ : J (S.pair n).B₀ = genusValue genus J P1 G₁ n := by
    rcases n with _ | _ | n
    · exact S.pair21_B₀
    · exact J_eq_genusValue_one h1' S.pair32_B₀
    · exact J_eq_genusValue h1 h2 (by have := (S.pair (n + 1 + 1)).genus_B₀; omega) (by omega)
  rw [(S.pair n).adjacent_difference hF₁ hF₀, hB₁, hB₀]

/-- The conclusion of `GenusLaw.OneNodeDegeneration.adjacent_difference`, in its exact
shape A g₁ − A g₀ = A (g₁ − 1) − A (g₀ − 1), for every supplied pair. -/
theorem PairSupply.adjacent_difference (h1 : C1 genus J) (h2 : C2 genus J)
    (h1' : C1' genus J G₁) (S : PairSupply genus J P1 G₁) (n : ℕ) :
    genusValue genus J P1 G₁ (n + 2) - genusValue genus J P1 G₁ (n + 1) =
      genusValue genus J P1 G₁ (n + 2 - 1) - genusValue genus J P1 G₁ (n + 1 - 1) := by
  rw [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
  exact S.recursion h1 h2 h1' n

/-- (3.6) for `A = genusValue`, in the exact hypothesis shape of
`GenusLaw.linear_of_second_difference`. -/
theorem genusValue_recursion (h1 : C1 genus J) (h2 : C2 genus J) (h1' : C1' genus J G₁)
    (S : PairSupply genus J P1 G₁) :
    ∀ g, 2 ≤ g → genusValue genus J P1 G₁ g - genusValue genus J P1 G₁ (g - 1) =
      genusValue genus J P1 G₁ (g - 1) - genusValue genus J P1 G₁ (g - 2) := by
  intro g hg
  obtain ⟨n, rfl⟩ : ∃ n, g = n + 2 := ⟨g - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  exact S.recursion h1 h2 h1' n

/-- **Bridge.** The conclusion of `GenusLaw.theorem_3_13` for `A = genusValue`, obtained from
the old file's `linear_of_second_difference` together with (3.6) and `ha1`. -/
theorem genusValue_law (h1 : C1 genus J) (h2 : C2 genus J) (h1' : C1' genus J G₁)
    (S : PairSupply genus J P1 G₁) (g : ℕ) :
    genusValue genus J P1 G₁ g = (1 - (g : ℝ)) * genusValue genus J P1 G₁ 0 := by
  rw [GenusLaw.linear_of_second_difference _ (genusValue_recursion h1 h2 h1' S) g,
    genusValue_one h1']
  ring

end GenusValue

/-! ### Theorem 3.13 for J -/

section Law

variable {Surf : Type u} {genus : Surf → ℕ} {J : Surf → ℝ} {P1 : Surf} {G₁ : Surf → Prop}

/-- The genus law on all surfaces of genus ≥ 2. -/
theorem genus_law_of_two_le (h1 : C1 genus J) (h2 : C2 genus J) (h1' : C1' genus J G₁)
    (S : PairSupply genus J P1 G₁) {X : Surf} (hX : 2 ≤ genus X) :
    J X = (1 - (genus X : ℝ)) * J P1 := by
  rw [J_eq_genusValue (P1 := P1) (G₁ := G₁) h1 h2 rfl hX, genusValue_law h1 h2 h1' S]
  rfl

/-- The genus law on the genus-1 class `G₁`. This is just C1′. -/
theorem genus_law_of_G₁ (h1' : C1' genus J G₁) {X : Surf} (hX : G₁ X) :
    J X = (1 - (genus X : ℝ)) * J P1 := by
  rw [(h1' X hX).1, (h1' X hX).2]; norm_num

/-- Every genus-0 base of a `G₁`-adapted (2,1) pair has J = J(P1). This is derived from the
recursion and C2, not assumed. -/
theorem genus_law_base₀ (h1 : C1 genus J) (h2 : C2 genus J) (h1' : C1' genus J G₁)
    (S : PairSupply genus J P1 G₁) (p : OneNodePair genus J 2 1) (hB₁ : G₁ p.B₁)
    (hF₀ : ∀ᶠ t in p.L, G₁ (p.F₀ t)) :
    J p.B₀ = (1 - (genus p.B₀ : ℝ)) * J P1 := by
  have hg : genus p.B₀ = 0 := by have := p.genus_B₀; omega
  have hF₁ : ∀ᶠ t in p.L, J (p.F₁ t) = -J P1 :=
    p.genus_F₁.mono fun t ht => (genus_law_of_two_le h1 h2 h1' S (by omega)).trans
      (by rw [ht]; push_cast; ring)
  have key := p.adjacent_difference hF₁ (hF₀.mono fun t ht => (h1' _ ht).2)
  rw [(h1' _ hB₁).2] at key
  rw [hg]
  push_cast
  linarith

/-- **Theorem 3.13 for the curve-dependent invariant J.** Assume C1, C2 (flagged) and C1′ on
`G₁`, and a supply of (g, g − 1) pairs adapted to `G₁` whose (2,1) genus-0 base has the
J-value of `P1`. Then J X = (1 − genus X) · J(P1) for every surface X that has genus ≥ 2,
lies in `G₁`, or is `P1`. -/
theorem theorem_3_13_curves (hP1 : genus P1 = 0) (h1 : C1 genus J) (h2 : C2 genus J)
    (h1' : C1' genus J G₁) (S : PairSupply genus J P1 G₁) (X : Surf)
    (hX : 2 ≤ genus X ∨ G₁ X ∨ X = P1) : J X = (1 - (genus X : ℝ)) * J P1 := by
  rcases hX with hX | hX | rfl
  · exact genus_law_of_two_le h1 h2 h1' S hX
  · exact genus_law_of_G₁ h1' hX
  · rw [hP1]; push_cast; ring

/-- The strong-C1′ form. If J = 0 on *all* genus-1 surfaces, the law holds on every surface
of genus ≥ 1. -/
theorem genus_law_of_one_le (h1 : C1 genus J) (h2 : C2 genus J)
    (h1g : ∀ X, genus X = 1 → J X = 0)
    (pair : (n : ℕ) → OneNodePair genus J (n + 2) (n + 1)) (hP : J (pair 0).B₀ = J P1)
    {X : Surf} (hX : 1 ≤ genus X) : J X = (1 - (genus X : ℝ)) * J P1 := by
  have h1' : C1' genus J (fun X => genus X = 1) := fun X hX => ⟨hX, h1g X hX⟩
  rcases Nat.lt_or_ge (genus X) 2 with h | h
  · exact genus_law_of_G₁ (G₁ := fun X => genus X = 1) h1' (by omega)
  · exact genus_law_of_two_le h1 h2 h1' (PairSupply.ofGenusOne pair hP) h

/-- **The full law under C0.** Assume J is constant on genus 0, J = 0 on all genus-1 surfaces,
C1 and C2, and pairs of every (g, g − 1). Then J X = (1 − genus X) · J(P1) for every X. -/
theorem genus_law_all (h0 : C0 genus J P1) (h1 : C1 genus J) (h2 : C2 genus J)
    (h1g : ∀ X, genus X = 1 → J X = 0)
    (pair : (n : ℕ) → OneNodePair genus J (n + 2) (n + 1)) (X : Surf) :
    J X = (1 - (genus X : ℝ)) * J P1 := by
  rcases Nat.eq_zero_or_pos (genus X) with h | h
  · rw [h0 X h, h]; push_cast; ring
  · have hB : genus (pair 0).B₀ = 0 := by have := (pair 0).genus_B₀; omega
    exact genus_law_of_one_le h1 h2 h1g pair (h0 _ hB) h

end Law

/-! ### Genus 2 without C2: the iterated-plumbing closure (review B3, option R-a) -/

section Closure

variable {Surf : Type u} {genus : Surf → ℕ} {J : Surf → ℝ} {P1 : Surf} {G₁ : Surf → Prop}

/-- The family `G` along `M` is eventually a reparametrization of the family `F` along `L`.
For example, `G` may be a tail of `F` taken along a different pairing (review m3). -/
def FamilyReparam {α β : Type} (F : α → Surf) (L : Filter α) (G : β → Surf) (M : Filter β) :
    Prop :=
  ∃ e : β → α, Tendsto e M L ∧ ∀ᶠ s in M, G s = F (e s)

/-- **R-a closes genus 2.** Fix a (2,1) pair `p` with its genus-2 family `p.F₁`. Let `Adm₂`
be a class of genus-2 surfaces with two properties:
- (closure) every member of `Adm₂` is the base B₁ of a (3,2) pair whose genus-2 family is a
  reparametrization of `p.F₁`;
- (fibres) the fibres `p.F₁ t` themselves eventually lie in `Adm₂`.
Then J = −J(P1) on `Adm₂`, and J = −2 J(P1) on genus 3. Only C1 and C1′ are used, never C2.
Without the fibre clause the value on `Adm₂` is free (`B3Counterexample.closure_without_fibres`). -/
theorem genusTwo_of_closure (h1 : C1 genus J) (h1' : C1' genus J G₁)
    (p : OneNodePair genus J 2 1) (hpB₀ : J p.B₀ = J P1) (hpB₁ : G₁ p.B₁)
    (hpF₀ : ∀ᶠ t in p.L, G₁ (p.F₀ t)) (Adm₂ : Surf → Prop)
    (hclose : ∀ X, Adm₂ X → ∃ q : OneNodePair genus J 3 2,
      q.B₁ = X ∧ G₁ q.B₀ ∧ FamilyReparam p.F₁ p.L q.F₀ q.L)
    (hfib : ∀ᶠ t in p.L, Adm₂ (p.F₁ t)) :
    (∀ X, Adm₂ X → J X = -J P1) ∧ ∀ Y, genus Y = 3 → J Y = -2 * J P1 := by
  haveI := p.neBot
  -- the limit of J along the fixed genus-2 family
  have hF₀ : Tendsto (fun t => J (p.F₀ t)) p.L (𝓝 0) :=
    tendsto_const_nhds.congr' (hpF₀.mono fun t ht => ((h1' _ ht).2).symm)
  have hpF₁ : Tendsto (fun t => J (p.F₁ t)) p.L (𝓝 (-J P1)) := by
    have := p.tendsto_F₁ hF₀
    rwa [(h1' _ hpB₁).2, hpB₀, zero_sub, add_zero] at this
  -- every admissible genus-2 surface sits J(P1) above every genus-3 surface
  have key : ∀ X, Adm₂ X → ∀ Y, genus Y = 3 → J X = J Y + J P1 := by
    intro X hX Y hY
    obtain ⟨q, hqB₁, hqB₀, e, he, hqe⟩ := hclose X hX
    haveI := q.neBot
    have hq₀ : Tendsto (fun s => J (q.F₀ s)) q.L (𝓝 (-J P1)) :=
      (hpF₁.comp he).congr' (hqe.mono fun s hs => by simp only [Function.comp_apply, hs])
    have hconst : Tendsto (fun s => J (q.F₁ s)) q.L (𝓝 (J Y)) :=
      tendsto_const_nhds.congr'
        (q.genus_F₁.mono fun s hs => (h1 Y (q.F₁ s) (by omega) (by omega)).symm)
    have := tendsto_nhds_unique hconst (q.tendsto_F₁ hq₀)
    rw [hqB₁, (h1' _ hqB₀).2] at this
    linarith
  -- a genus-3 reference surface
  obtain ⟨t₀, ht₀⟩ := hfib.exists
  obtain ⟨q₀, -, -, -⟩ := hclose _ ht₀
  haveI := q₀.neBot
  obtain ⟨s₀, hs₀⟩ := q₀.genus_F₁.exists
  -- the fibres are admissible: pin the genus-3 value
  have hY₀ : J (q₀.F₁ s₀) + J P1 = -J P1 :=
    tendsto_nhds_unique
      (tendsto_const_nhds.congr' (hfib.mono fun t ht => (key _ ht _ hs₀).symm)) hpF₁
  have hY : ∀ Y, genus Y = 3 → J Y = -2 * J P1 := fun Y hY => by
    rw [h1 (q₀.F₁ s₀) Y (by omega) (by omega)]; linarith
  exact ⟨fun X hX => by rw [key X hX _ hs₀]; linarith, hY⟩

/-- **C2 from R-a.** Suppose every genus-2 surface is the base of a (3,2) pair whose genus-2
family reparametrizes the genus-2 family of a fixed adapted (2,1) pair. Then C2 holds. The
fibre clause of `genusTwo_of_closure` is automatic here, since the fibres have genus 2. -/
theorem c2_of_closure (h1 : C1 genus J) (h1' : C1' genus J G₁)
    (p : OneNodePair genus J 2 1) (hpB₀ : J p.B₀ = J P1) (hpB₁ : G₁ p.B₁)
    (hpF₀ : ∀ᶠ t in p.L, G₁ (p.F₀ t))
    (hclose : ∀ X, genus X = 2 → ∃ q : OneNodePair genus J 3 2,
      q.B₁ = X ∧ G₁ q.B₀ ∧ FamilyReparam p.F₁ p.L q.F₀ q.L) :
    C2 genus J := by
  have h := (genusTwo_of_closure h1 h1' p hpB₀ hpB₁ hpF₀ (fun X => genus X = 2) hclose
    p.genus_F₁).1
  intro X Y hX hY
  rw [h X hX, h Y hY]

/-- **Theorem 3.13 for J with C2 replaced by the R-a closure** for the (2,1) pair of the
supply. -/
theorem genus_law_of_closure (h1 : C1 genus J) (h1' : C1' genus J G₁)
    (S : PairSupply genus J P1 G₁)
    (hclose : ∀ X, genus X = 2 → ∃ q : OneNodePair genus J 3 2,
      q.B₁ = X ∧ G₁ q.B₀ ∧ FamilyReparam (S.pair 0).F₁ (S.pair 0).L q.F₀ q.L)
    {X : Surf} (hX : 2 ≤ genus X) : J X = (1 - (genus X : ℝ)) * J P1 :=
  genus_law_of_two_le h1
    (c2_of_closure h1 h1' (S.pair 0) S.pair21_B₀ S.pair21_B₁ S.pair21_F₀ hclose) h1' S hX

end Closure

/-! ### Sanity models -/

/-! **Consistency (and B1).** The intended model: surfaces are their genera and
J n = (1 − n) a. All hypotheses hold for every a = J(P1), so `theorem_3_13_curves` is not
vacuously true. Every pair here is `OneNodePair.const`, i.e. free data. This illustrates B1:
the analytic content of Thm 3.13 is not in this file. -/
namespace LinearModel

/-- J on the model ℕ (surface = genus) -/
def J (a : ℝ) : ℕ → ℝ := fun n => (1 - (n : ℝ)) * a

/-- the (n + 2, n + 1) pair, with constant families -/
def pair (a : ℝ) (n : ℕ) : OneNodePair (id : ℕ → ℕ) (J a) (n + 2) (n + 1) :=
  OneNodePair.const (n + 2) (n + 1) (n + 1) n rfl rfl rfl rfl
    (by simp only [J]; push_cast; ring)

/-- the full pair supply, with `P1 = 0` -/
def supply (a : ℝ) : PairSupply (id : ℕ → ℕ) (J a) 0 (fun n => id n = 1) :=
  PairSupply.ofGenusOne (pair a) rfl

theorem consistent (a : ℝ) :
    id (0 : ℕ) = 0 ∧ C1 (id : ℕ → ℕ) (J a) ∧ C2 (id : ℕ → ℕ) (J a) ∧
      C1' (id : ℕ → ℕ) (J a) (fun n => id n = 1) ∧ C0 (id : ℕ → ℕ) (J a) 0 ∧
      Nonempty (PairSupply (id : ℕ → ℕ) (J a) 0 (fun n => id n = 1)) ∧ J a 0 = a := by
  refine ⟨rfl, fun X Y _ h => by simp only [id] at h; rw [h],
    fun X Y hX hY => by simp only [id] at hX hY; rw [hX, hY],
    fun X hX => ⟨hX, by simp only [id] at hX; simp [J, hX]⟩,
    fun X hX => by simp only [id] at hX; rw [hX], ⟨supply a⟩, by simp [J]⟩

end LinearModel

/-! **Review B3, formally: C2 cannot be dropped.** There are two kinds of genus-2 surface: the
members `std 2` of the genus-2 family, and a surface `base₂` used only as a base. J is
(1 − g) a on `std g` for g ≤ 2, (1 − g) a + c on `std g` for g ≥ 3, and −a + c on `base₂`.
For every c this satisfies:
- C1 and C1′ (for all genus-1 surfaces);
- the P¹ normalization;
- a full `PairSupply`, whose pairs (constant families) satisfy the limit relation exactly.
But the genus law holds iff c = 0. -/
namespace B3Counterexample

/-- surfaces of the model -/
inductive Surf where
  | std (g : ℕ)
  | base₂

/-- genus of the model surfaces -/
def genus : Surf → ℕ
  | .std g => g
  | .base₂ => 2

/-- J with J(P¹) = a and a free constant c -/
def J (a c : ℝ) : Surf → ℝ
  | .std g => (1 - (g : ℝ)) * a + if 3 ≤ g then c else 0
  | .base₂ => -a + c

/-- the model's P¹ -/
def P1 : Surf := .std 0

/-- The (n + 2, n + 1) pairs. Every genus-2 *base* is `base₂`: B₁ of the (3,2) pair and B₀
of the (4,3) pair. Every genus-2 *family member* is `std 2`. -/
def pair (a c : ℝ) : (n : ℕ) → OneNodePair genus (J a c) (n + 2) (n + 1)
  | 0 => OneNodePair.const (.std 2) (.std 1) (.std 1) (.std 0) rfl rfl rfl rfl
      (by norm_num [J])
  | 1 => OneNodePair.const (.std 3) (.std 2) .base₂ (.std 1) rfl rfl rfl rfl
      (by norm_num [J]; ring)
  | 2 => OneNodePair.const (.std 4) (.std 3) (.std 3) .base₂ rfl rfl rfl rfl
      (by norm_num [J]; ring)
  | n + 3 => OneNodePair.const (.std (n + 3 + 2)) (.std (n + 3 + 1)) (.std (n + 3 + 1))
      (.std (n + 3)) rfl rfl rfl rfl (by
        simp only [J]
        rw [if_pos (by omega : 3 ≤ n + 3 + 2), if_pos (by omega : 3 ≤ n + 3 + 1),
          if_pos (by omega : 3 ≤ n + 3)]
        push_cast; ring)

/-- the full pair supply (C1′ in its strong form) -/
def supply (a c : ℝ) : PairSupply genus (J a c) P1 (fun X => genus X = 1) :=
  PairSupply.ofGenusOne (pair a c) rfl

theorem c1 (a c : ℝ) : C1 genus (J a c) := by
  rintro (g | _) (g' | _) hX hY <;> simp only [genus] at hX hY
  · subst hY; rfl
  · omega
  · omega
  · omega

theorem c1' (a c : ℝ) : C1' genus (J a c) (fun X => genus X = 1) := by
  rintro (g | _) hX
  · simp only [genus] at hX
    subst hX
    exact ⟨rfl, by norm_num [J]⟩
  · simp [genus] at hX

theorem not_c2 (a c : ℝ) (hc : c ≠ 0) : ¬ C2 genus (J a c) := by
  intro h
  have := h (.std 2) .base₂ rfl rfl
  norm_num [J] at this
  exact hc this

/-- The genus law holds in the model iff c = 0: nothing else fixes J at genus 3. -/
theorem genus_law_iff (a c : ℝ) :
    (∀ X, 2 ≤ genus X → J a c X = (1 - (genus X : ℝ)) * J a c P1) ↔ c = 0 := by
  constructor
  · intro h
    have := h (.std 3) (by simp [genus])
    norm_num [J, P1, genus] at this
    linarith
  · rintro rfl (g | _) _
    · simp [J, P1, genus]
    · norm_num [J, P1, genus]

/-- **B3.** All hypotheses of `theorem_3_13_curves` except C2 hold, and the conclusion fails
for every c ≠ 0. -/
theorem c2_necessary (a c : ℝ) (hc : c ≠ 0) :
    genus P1 = 0 ∧ C1 genus (J a c) ∧ C1' genus (J a c) (fun X => genus X = 1) ∧
      Nonempty (PairSupply genus (J a c) P1 (fun X => genus X = 1)) ∧
      ¬ C2 genus (J a c) ∧
      ¬ ∀ X, 2 ≤ genus X → J a c X = (1 - (genus X : ℝ)) * J a c P1 :=
  ⟨rfl, c1 a c, c1' a c, ⟨supply a c⟩, not_c2 a c hc,
    fun h => hc ((genus_law_iff a c).1 h)⟩

/-- **The fibre clause of R-a is necessary.** In this model the closure property of
`genusTwo_of_closure` holds for `Adm₂ = {base₂}`: `base₂` is the base of the (3,2) pair, whose
genus-2 family is literally the genus-2 family of the (2,1) pair. The fibres `std 2` are not
in `Adm₂`, and J(base₂) ≠ −J(P1) when c ≠ 0. -/
theorem closure_without_fibres (a c : ℝ) (hc : c ≠ 0) :
    (∃ q : OneNodePair genus (J a c) 3 2, q.B₁ = .base₂ ∧ genus q.B₀ = 1 ∧
        FamilyReparam (pair a c 0).F₁ (pair a c 0).L q.F₀ q.L) ∧
      ¬ (∀ᶠ t in (pair a c 0).L, (pair a c 0).F₁ t = .base₂) ∧
      J a c .base₂ ≠ -J a c P1 := by
  refine ⟨⟨pair a c 1, rfl, rfl, id, tendsto_id, Eventually.of_forall fun _ => rfl⟩, ?_, ?_⟩
  · intro h
    have := (eventually_top.mp h) ()
    cases this
  · norm_num [J, P1]
    exact hc

end B3Counterexample

end ArithCoh.Jorgenson.GenusLawCurves
