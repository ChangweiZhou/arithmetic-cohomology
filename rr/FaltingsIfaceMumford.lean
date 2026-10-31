import RequestProject.Parshin.PrymAdelicPacket.FractionalPacket
import RequestProject.Round4E.ProjectiveCurve
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.Algebra.Module.SpanRank

/-! # d4. The Mumford input `FaltingsMumfordInput` (N lane, milestone M16, row N02)

Faltings 1984, §6, p.411: on the stack of stable curves
`λ(p_*ω)^{⊗13} ≅ λ(p_*ω^{⊗2}) ⊗ O(Δ)` (Mumford). For g ≥ 2 this isomorphism is a
**permanent named hypothesis** owned by the Deligne session (FRR_ROADMAP_NOETHER.md,
decision 0.5). This file is the slot it plugs into.

## The model

Lines over `B = Spec O_K` are the Deligne/Parshin model already used by the Deligne
session's Noether files (`RP/DRR/Noether/*`): `ArithCoh.Parshin.MetrizedFractionalLine K`,
a nonzero fractional ideal `lattice ⊆ K` (the line, trivialized generically) and
`logMetric w = log ‖1‖_w`. Its degree is
`deg = -log N(lattice) - Σ_w ε_w logMetric w` (`MetrizedFractionalLine.degree`).
For a rational section `s ∈ K`:
* `faltingsNoetherSectionOrd L s v = ord_v(s) = count_v (s · lattice⁻¹)`;
* `faltingsNoetherSectionLogNorm L s w = log ‖s‖_w = log w(s) + logMetric w`.
`faltingsNoether_degree_eq_section` proves the roadmap convention
`deg L = Σ_v ord_v(s) log q_v - Σ_w ε_w log ‖s‖_w` (unique factorization of fractional
ideals plus the product formula; nothing is assumed).

The Mumford line is `faltingsMumfordLine λ₁ λ₂ = λ₁^{⊗13} ⊗ λ₂^{∨}`, built from the
Parshin `tensorPower`, `tensor`, `dual`. The node count `faltingsNoetherNodeCount C v`
is a concrete definition: the number of geometric singular points of the fibre `F_v`,
i.e. `Σ_x [κ(x) : κ(v)]` over the closed points `x` of the scheme-theoretic fibre
`C.f.fiber v` whose local ring is not regular, written as `Nat.log q_v #κ(x)`.

## `FaltingsMumfordInput C λ₁ λ₂ μ`

Fields (roadmap §4 d4):
* `s : K`, a generic section of `λ₁^{⊗13} ⊗ λ₂^{⊗-1}`, with `s_ne_zero`;
* `isMumford : s = μ ∨ s = -μ`: `s` is the generic Mumford isomorphism `μ` written in the
  trivializations of `λ₁ ⊗ K` and `λ₂ ⊗ K` fixed by the lattices, up to the sign
  ambiguity of Mumford's isomorphism (`mumford_canonical_up_to_sign` on
  codex/mumford-branch);
* `ord : ∀ v, ord_v(s) = nodeCount C v`, i.e. `div(s) = Δ`.

`mumfordNormDefect M w = -log ‖M.s‖_w` (roadmap: the archimedean δ_w of Theorem 6 is
`ε_w · mumfordNormDefect`).

## No free field in a conclusion (rule (f)3)

* `s` is pinned by `isMumford` to `±μ`, and `mumfordNormDefect_eq_of_scalar` proves that
  two inputs with the same `μ` have the same defect at every place. So `M.s` carries no
  freedom beyond the producer's parameter `μ`.
* Independently of `μ`, the archimedean sum is forced:
  `FaltingsMumfordInput.infiniteDelta_sum_eq` proves
  `Σ_w ε_w · mumfordNormDefect M w = 13·deg λ₁ - deg λ₂ - Σᶠ_v log q_v · nodeCount C v`.
  Hence δ = Σ_v δ_v is determined by `λ₁, λ₂, C`, and Noether (N03) is not a tautology.

## Producer (Deligne session)

No `FaltingsMumford*`, `MumfordInput` or `drr_curve` declaration exists on
origin/codex/mumford-branch (searched 2026-10-31, also drr/faltings/jorgenson branches).
Their nearest objects are `ArithCoh.Moduli.MumfordData`, `mumfordSystem`,
`MUM_glob_conditional` (Deligne form `Λ^12 ⊗ ⟨ω,ω⟩⁻¹ ⊗ Δ⁻¹`, on a moduli problem) and,
in HEAD, `ArithCoh.Mumford.mumfordTrivialization` / `sectionOrd` /
`discriminant_node_order` (RP/Mumford/GlobalMumford.lean, unbuilt). An instance is
produced from them by: (1) trivializing the generic lines, which gives `λ₁, λ₂` as
fractional ideals and `μ ∈ K`; (2) their `sectionOrd` equals `faltingsNoetherSectionOrd`
for `lineSpan J 1`; (3) `discriminant_node_order` + semistability gives `ord`.
When their interface is published this structure is instantiated, not redefined.

## Theorems-to-be about this δ (names kept stable)

* `ArithCoh.Archimedean.m5DeltaF lam12 target μ` (RP/Archimedean/M5DeltaDefect.lean,
  unbuilt) is the same norm defect in the Deligne form `λ^12 ≅ ⟨ω,ω⟩ ⊗ O(Δ)`. To be
  proved: for the place `w`, `m5DeltaF lam12 target μ_w = mumfordNormDefect M w` once
  `lam12, target` are the archimedean fibres of `λ₁^{12}` and `⟨ω,ω⟩ ⊗ O(Δ)` (DRR gives
  `λ₂ = λ₁ ⊗ ⟨ω,ω⟩`). Not imported here: its closure is unbuilt.
* `WentworthConstants_Bosonization`'s structure field `faltingsDelta` (a hypothesis
  field) is to become the definition `ArithCoh.Faltings.Noether.faltingsDelta` (d5).
* N14: `mumfordNormDefect M w = a_g · faltingsDelta (X_w) + b_g` for universal constants.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry NumberField IsDedekindDomain
open ArithCoh.Curves ArithCoh.Parshin
open scoped nonZeroDivisors BigOperators

namespace ArithCoh.Faltings.Noether

variable {K : Type} [Field K] [NumberField K]

/-! ### Primes of the base, residue fields, node count -/

/-- The closed point of `Spec O_K` given by a height-one prime `v`. -/
def faltingsNoetherBasePoint (v : HeightOneSpectrum (𝓞 K)) :
    Spec (CommRingCat.of (𝓞 K)) :=
  (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum (𝓞 K))

/-- `q_v = #(O_K / v)`, the size of the residue field at `v`. -/
def faltingsNoetherResidueCard (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  Nat.card (𝓞 K ⧸ v.asIdeal)

/-- The singular closed points of the scheme-theoretic fibre `F_v = C.f.fiber v`: closed
points whose local ring is not regular (embedding dimension ≠ Krull dimension). Over the
finite (perfect) field `κ(v)` this is the non-smooth locus. -/
def faltingsNoetherFibreSingularSet (C : ProjectiveFlatRelativeCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : Set (C.f.fiber (faltingsNoetherBasePoint v)) :=
  {x | IsClosed ({x} : Set (C.f.fiber (faltingsNoetherBasePoint v))) ∧
    ((IsLocalRing.maximalIdeal
        ((C.f.fiber (faltingsNoetherBasePoint v)).presheaf.stalk x)).spanFinrank :
          WithBot ℕ∞) ≠
      ringKrullDim ((C.f.fiber (faltingsNoetherBasePoint v)).presheaf.stalk x)}

/-- **The number of singular points of the geometric fibre over `v`**: each singular
closed point `x` of `F_v` counts `[κ(x) : κ(v)] = log_{q_v} #κ(x)` geometric points.
(Roadmap convention: δ_p is the number of singular points of the geometric fibre.) -/
def faltingsNoetherNodeCount (C : ProjectiveFlatRelativeCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  ∑ᶠ x ∈ faltingsNoetherFibreSingularSet C v,
    Nat.log (faltingsNoetherResidueCard v)
      (Nat.card ((C.f.fiber (faltingsNoetherBasePoint v)).residueField x))

/-- The finite part of Theorem 6: `δ_v = log q_v · #(singular points of F_v)`. -/
def faltingsNoetherFiniteDelta (C : ProjectiveFlatRelativeCurve K)
    (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  Real.log (faltingsNoetherResidueCard v : ℝ) * (faltingsNoetherNodeCount C v : ℝ)

/-! ### Orders and norms of rational sections -/

/-- `ord_v(s)` for a rational section `s ∈ K` of the line `L`: the `v`-exponent of the
divisor ideal `s · L⁻¹`. -/
def faltingsNoetherSectionOrd (L : MetrizedFractionalLine K) (s : K)
    (v : HeightOneSpectrum (𝓞 K)) : ℤ :=
  FractionalIdeal.count K v (FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹)

/-- `log ‖s‖_w = log w(s) + log ‖1‖_w`. -/
def faltingsNoetherSectionLogNorm (L : MetrizedFractionalLine K) (s : K)
    (w : InfinitePlace K) : ℝ :=
  Real.log (w s) + L.logMetric w

/-- `log N(J) = Σᶠ_v count_v(J) · log q_v` for a nonzero fractional ideal. -/
theorem faltingsNoether_log_absNorm_eq_finsum (J : FractionalIdeal (𝓞 K)⁰ K) (hJ : J ≠ 0) :
    Real.log (FractionalIdeal.absNorm J : ℝ) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K),
        (FractionalIdeal.count K v J : ℝ) * Real.log (faltingsNoetherResidueCard v : ℝ) := by
  classical
  have hfin : (Function.support fun v : HeightOneSpectrum (𝓞 K) =>
      FractionalIdeal.count K v J).Finite := by
    have h := FractionalIdeal.finite_factors (K := K) J
    rw [Filter.eventually_cofinite] at h
    exact h
  set S := hfin.toFinset with hS
  have hmem : ∀ v, FractionalIdeal.count K v J ≠ 0 → v ∈ S := by
    intro v hv
    rw [hS, Set.Finite.mem_toFinset]
    exact hv
  have hprod : J = ∏ v ∈ S,
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ^ FractionalIdeal.count K v J := by
    conv_lhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K) hJ]
    apply finprod_eq_prod_of_mulSupport_subset
    intro v hv
    apply hmem
    intro h0
    apply hv
    simp only [h0, zpow_zero]
  have hq : ∀ v : HeightOneSpectrum (𝓞 K),
      ((FractionalIdeal.absNorm (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
        (faltingsNoetherResidueCard v : ℝ) := by
    intro v
    rw [FractionalIdeal.coeIdeal_absNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  have hqpos : ∀ v : HeightOneSpectrum (𝓞 K), (faltingsNoetherResidueCard v : ℝ) ≠ 0 := by
    intro v
    rw [← hq v]
    have hne : (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
      rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
      exact v.ne_bot
    exact_mod_cast (FractionalIdeal.absNorm_eq_zero_iff.not.mpr hne)
  have hnorm : ((FractionalIdeal.absNorm J : ℚ) : ℝ) = ∏ v ∈ S,
      (faltingsNoetherResidueCard v : ℝ) ^ FractionalIdeal.count K v J := by
    conv_lhs => rw [hprod]
    rw [map_prod, Rat.cast_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_zpow₀, Rat.cast_zpow, hq v]
  rw [hnorm, Real.log_prod (fun v _ => zpow_ne_zero _ (hqpos v)),
    finsum_eq_sum_of_support_subset (s := S)]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_zpow]
  · intro v hv
    rw [Function.mem_support] at hv
    apply hmem
    intro h0
    apply hv
    simp only [h0, Int.cast_zero, zero_mul]

/-- **Degree via a section** (roadmap convention):
`deg L = Σᶠ_v ord_v(s) log q_v - Σ_w ε_w log ‖s‖_w` for every nonzero `s ∈ K`. -/
theorem faltingsNoether_degree_eq_section (L : MetrizedFractionalLine K) {s : K}
    (hs : s ≠ 0) :
    L.degree =
      (∑ᶠ v : HeightOneSpectrum (𝓞 K),
        (faltingsNoetherSectionOrd L s v : ℝ) * Real.log (faltingsNoetherResidueCard v : ℝ)) -
      ∑ w : InfinitePlace K, (w.mult : ℝ) * faltingsNoetherSectionLogNorm L s w := by
  have hJ : FractionalIdeal.spanSingleton (𝓞 K)⁰ s * L.lattice⁻¹ ≠ 0 :=
    mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hs)
      (inv_ne_zero L.lattice_ne_zero)
  have hfin := faltingsNoether_log_absNorm_eq_finsum _ hJ
  unfold faltingsNoetherSectionOrd faltingsNoetherSectionLogNorm
  rw [← hfin, L.degree_eq_section hs]
  unfold MetrizedFractionalLine.finiteSectionDegree MetrizedFractionalLine.infiniteSectionLogNorm
  have hL : ((FractionalIdeal.absNorm L.lattice : ℚ) : ℝ) ≠ 0 := L.norm_pos.ne'
  have hsn : ((|Algebra.norm ℚ s| : ℚ) : ℝ) ≠ 0 := by
    have : Algebra.norm ℚ s ≠ 0 := Algebra.norm_ne_zero_iff.mpr hs
    exact_mod_cast abs_ne_zero.mpr this
  rw [map_mul, map_inv₀, FractionalIdeal.absNorm_span_singleton, Rat.cast_mul, Rat.cast_inv,
    Real.log_mul hsn (inv_ne_zero hL), Real.log_inv]
  ring

/-! ### The Mumford line and the input structure -/

/-- The Mumford line `λ₁^{⊗13} ⊗ λ₂^{∨}` (paper p.411: `λ(p_*ω)^{⊗13} ≅ λ(p_*ω^{⊗2}) ⊗ O(Δ)`). -/
def faltingsMumfordLine (lam1 lam2 : MetrizedFractionalLine K) : MetrizedFractionalLine K :=
  (lam1.tensorPower 13).tensor lam2.dual

theorem faltingsMumfordLine_degree (lam1 lam2 : MetrizedFractionalLine K) :
    (faltingsMumfordLine lam1 lam2).degree = 13 * lam1.degree - lam2.degree := by
  rw [faltingsMumfordLine, MetrizedFractionalLine.tensor_degree,
    MetrizedFractionalLine.tensorPower_degree, MetrizedFractionalLine.dual_degree]
  push_cast
  ring

/-- **d4. The Mumford input** (permanent hypothesis for g ≥ 2, producer: Deligne session).
Parameters: the arithmetic surface `C`, the metrized determinant lines
`lam1 = λ(p_*ω)`, `lam2 = λ(p_*ω^{⊗2})` (Theorem-1 metrics normalized as on p.411), and
the generic Mumford isomorphism `mumfordScalar ∈ K` in the trivializations fixed by the
lattices. Fields:
* `s`, a nonzero generic section of `λ₁^{⊗13} ⊗ λ₂^{⊗-1}`;
* `isMumford`: `s = ±mumfordScalar`;
* `ord`: `ord_v(s) = #(singular points of the geometric fibre F_v)` for every `v`. -/
structure FaltingsMumfordInput (C : ProjectiveFlatRelativeCurve K)
    (lam1 lam2 : MetrizedFractionalLine K) (mumfordScalar : K) where
  s : K
  s_ne_zero : s ≠ 0
  isMumford : s = mumfordScalar ∨ s = -mumfordScalar
  ord : ∀ v : HeightOneSpectrum (𝓞 K),
    faltingsNoetherSectionOrd (faltingsMumfordLine lam1 lam2) s v =
      (faltingsNoetherNodeCount C v : ℤ)

variable {C : ProjectiveFlatRelativeCurve K} {lam1 lam2 : MetrizedFractionalLine K}
  {mumfordScalar : K}

/-- **The Mumford norm defect** `-log ‖s‖_w` at an infinite place. Theorem 6's archimedean
term is `δ_w = ε_w · mumfordNormDefect M w`. -/
def mumfordNormDefect (M : FaltingsMumfordInput C lam1 lam2 mumfordScalar)
    (w : InfinitePlace K) : ℝ :=
  -faltingsNoetherSectionLogNorm (faltingsMumfordLine lam1 lam2) M.s w

/-- The archimedean part of Theorem 6: `δ_w = ε_w · (-log ‖s‖_w)`, `ε_w = 1, 2`. -/
def faltingsNoetherInfiniteDelta (M : FaltingsMumfordInput C lam1 lam2 mumfordScalar)
    (w : InfinitePlace K) : ℝ :=
  (w.mult : ℝ) * mumfordNormDefect M w

/-- `isMumford` leaves no freedom in the norm defect: two inputs with the same generic
Mumford isomorphism have the same defect at every place. -/
theorem mumfordNormDefect_eq_of_scalar (M M' : FaltingsMumfordInput C lam1 lam2 mumfordScalar)
    (w : InfinitePlace K) : mumfordNormDefect M w = mumfordNormDefect M' w := by
  have hw : ∀ t : FaltingsMumfordInput C lam1 lam2 mumfordScalar, w t.s = w mumfordScalar := by
    intro t
    rcases t.isMumford with h | h
    · rw [h]
    · rw [h]
      exact AbsoluteValue.map_neg w.1 mumfordScalar
  unfold mumfordNormDefect faltingsNoetherSectionLogNorm
  rw [hw M, hw M']

/-- **δ is not free.** The archimedean sum is forced by the lines and the node counts:
`Σ_w ε_w δ_w = 13 deg λ₁ - deg λ₂ - Σᶠ_v log q_v · nodeCount v`. -/
theorem FaltingsMumfordInput.infiniteDelta_sum_eq
    (M : FaltingsMumfordInput C lam1 lam2 mumfordScalar) :
    ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w =
      13 * lam1.degree - lam2.degree -
        ∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C v := by
  have h := faltingsNoether_degree_eq_section (faltingsMumfordLine lam1 lam2) M.s_ne_zero
  rw [faltingsMumfordLine_degree] at h
  have hfin : (∑ᶠ v : HeightOneSpectrum (𝓞 K),
      (faltingsNoetherSectionOrd (faltingsMumfordLine lam1 lam2) M.s v : ℝ) *
        Real.log (faltingsNoetherResidueCard v : ℝ)) =
      ∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C v := by
    refine finsum_congr fun v => ?_
    rw [M.ord v, faltingsNoetherFiniteDelta]
    push_cast
    ring
  rw [hfin] at h
  have hinf : ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w =
      -∑ w : InfinitePlace K, (w.mult : ℝ) *
        faltingsNoetherSectionLogNorm (faltingsMumfordLine lam1 lam2) M.s w := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [faltingsNoetherInfiniteDelta, mumfordNormDefect]
    ring
  rw [hinf]
  linarith

/-- **N02 in degree form** (`13 χ(ω̂) - χ(ω̂²) = δ` once `deg λᵢ` are identified with the
χ's): `13 deg λ₁ - deg λ₂ = Σᶠ_v δ_v + Σ_w δ_w`. -/
theorem FaltingsMumfordInput.degree_eq_delta
    (M : FaltingsMumfordInput C lam1 lam2 mumfordScalar) :
    13 * lam1.degree - lam2.degree =
      (∑ᶠ v : HeightOneSpectrum (𝓞 K), faltingsNoetherFiniteDelta C v) +
        ∑ w : InfinitePlace K, faltingsNoetherInfiniteDelta M w := by
  rw [M.infiniteDelta_sum_eq]
  ring

end ArithCoh.Faltings.Noether
