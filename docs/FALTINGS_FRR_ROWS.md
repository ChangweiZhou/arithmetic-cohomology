# Faltings–RR (FRR) rows produced on `codex/mumford-branch`

This file is shared by workers. Each worker edits only its own rows' sections. Row IDs and statements
come from FRR_ROADMAP_NOETHER.md on `claude/gifted-allen-66nogn`.

---

## A05 / X03: base change `O_K → O_{K'}` multiplies `(·,·)` and `χ` by `[K' : K]` (worker wF3)

Status: **partial**. The arithmetic-curve (rank-one) and finite-module cores are proved. The surface
level is open.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3A_basechange_cover.txt`, audit
`Verification/DeligneFRR3AAudit.lean`. Axioms: [propext, Classical.choice, Quot.sound].

Proved (namespace `ArithCoh.Deligne.FRR`):
* `RequestProject/Deligne/FRR/PlaceDegreeSums.lean`
  * `card_embeddings_extending ψ : #{φ : K' →+* ℂ | φ ∘ algebraMap = ψ} = finrank K K'`
  * `sum_mult_comap_eq v : Σ_{w : w.comap = v} mult w = finrank K K' * mult v`
  * `sum_ramificationIdx_mul_log_absNorm p : Σ_{P ∈ primesOverFinset p} e_P · log N P = finrank K K' · log N p`
  * `finrank_fractionRing_ringOfIntegers : finrank (FractionRing O_K) (FractionRing O_K') = finrank K K'`
    (with `FractionRing.liftAlgebra`). This is FRR's missing identification of `actualRRBaseChangeDegree`.
* `RequestProject/Deligne/FRR/ArakelovDivisorPullback.lean`
  * `ArakelovDivisor F`, `arakelovDegree F` (`Σ n_p log N p + Σ mult w · a_w`), `arakelovPullback K K'`
  * `arakelovDegree_pullback D : deg_{K'}(π^* D) = finrank K K' * deg_K D`
* `RequestProject/Deligne/FRR/ArakelovDivisorPushforward.lean`
  * `arakelovPushforward K K'`, `arakelovDegree_pushforward`, `arakelovPushforward_pullback : π_* π^* D = finrank • D`
* `RequestProject/Deligne/FRR/FiniteModuleBaseChange.lean`
  * `card_tensor_ringOfIntegers_eq_pow : Nat.card (O_K' ⊗[O_K] M) = Nat.card M ^ finrank K K'` (`M` finite)
  * `log_card_tensor_ringOfIntegers`. This covers the finite parts of `χ` (torsion `H¹`) and the local lengths
    `log #(O_X/(I+J))`.

Consumer shapes (adapter `docs/consumer_patches/FaltingsRRBaseChangeFinrank.lean`, uncompiled; the
degree step was checked on a same-body mock):
* `ArithCoh.Faltings.RR.actualRRBaseChangeDegree_eq_finrank` (by `unfold; exact finrank_fractionRing_ringOfIntegers`)
* `ArithCoh.Faltings.RR.actualRRHaarChi_baseChange_rankOne_finrank`: X03 in rank one with `finrank K K'`.

FRR's Props `ActualRRIntersectionBaseChange` and `ActualRRHaarChiBaseChange` (rr/FaltingsRRBaseChange.lean)
are **false as stated**. They quantify over arbitrary `pair`, `pair'` (resp. `chi`, `chi'`). The
counterexample is `K' = K`, `π = 𝟙`, `pb = id`, `pair = 1`, `pair' = 0`. They have no consumers, and
FRR must restate them at `actualRRIntersection` / `actualRRGreenHaarChi`.

OPEN:
* the regular model of `X ×_{O_K} O_{K'}` (Del);
* base change of the scheme-level lengths in `actualRRDistinctPrimeFiniteIntersection`, i.e. the
  identification of the length sum with `log #(O_X/(I+J))` before applying `log_card_tensor_ringOfIntegers`;
* base change of `μ_Ar`/Green data at infinity (M3);
* flat base change of the `H⁰` lattice and of its Haar covolume in higher rank.

## Z17: the covering setup of Theorem 9 (worker wF3)

Status: **partial**. The projection formula on horizontal divisors is proved in FRR's `hProjection` shape.
The geometric covering is open.

Proved (`RequestProject/Deligne/FRR/CoverProjection.lean`, same receipt):
* `cover_restriction_degree : R' = π^* R → deg R' = [k(E') : k(E)] · deg R`
* `cover_restriction_pushforward : R' = π^* R → π_* R' = [k(E') : k(E)] • R`
* `cover_hProjection : … → ∀ E, coverHeight (lift E) = (μ : ℝ) * baseHeight E.val`. This is exactly the
  premise `hProjection` of `theorem9b_fixedResidueDegree_of_divisor_lifts` and
  `arithmeticDivisorExceptionalSeries_le_cover` (FC/DivisorZetaCoverPushforward.lean).
* Arakelov-divisor pullback and pushforward on `Spec O_{k(E')} → Spec O_{k(E)}`: see A05 above.

Scaffolding that `cover_hProjection` takes as inputs (OPEN):
* `hbase`, `hcover`: `(L, E) = deg(L|_E)` as an Arakelov divisor on `Spec O_{k(E)}`. FRR's
  `actualRRFiniteWordRestrictionDegree_eq_intersection` is the analogue, but it is not yet expressed as
  an `ArakelovDivisor`.
* `hpull`: `(φ^*L)|_{E'} = π^*(L|_E)`, functoriality of restriction along `φ`.
* `hμ`: the residue degree, with `d' = μ d` already from `closed_point_residue_degree_tower`.

Not ours: d9 `FaltingsCoverSetup` (FRR Z lane), and φ on regular semistable models (Del).

## H05: finite-type open part of relative Pic^{g−1} (worker wF3)

Not started. Waiting on the consumed Prop shape from FRR (rr/FaltingsHodgeIndex*.lean, not yet pushed).

## H12: Jac(K)_tors finite (worker wF3)

Not started. Waiting on the consumed Prop shape from FRR (rr/FaltingsHodgeIndex*.lean, not yet pushed).
