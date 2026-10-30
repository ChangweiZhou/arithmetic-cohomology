# Roadmap: from Faltings–Riemann–Roch to Noether's formula (Faltings 1984, §§1–7, zeta part excluded)

Revision 2, 2026-10-30. Branch `claude/gifted-allen-66nogn`, HEAD `ba59021cd`. This revision answers
FRR_CRITIC_REVIEW.md (disposition in §(g)) and applies the user's ownership decision. It is a read-only survey;
nothing was compiled.

Evidence tags:
- **[built]**: the `.olean` is newer than the source and grep finds no `sorry`.
- **[V]**: verified in this revision, by reading code, by grep, or by my own import-closure script.
- **[src]**: source read, no local olean.
- **[hyp]**: exists only as a hypothesis or a structure field.
- **[conj]**: unverified guess.
- **[paper?]**: a detail of the paper not checked against the PDF (it is not in the repo).

Section and page numbers follow `origin/codex/mumford-branch:docs/FALTINGS_1984_SOURCE_AUDIT_PIVOT_2026-10-10.md`.

## 0. Decisions

1. **The scope of the current theorem must be stated honestly (critic B1, verified).**
   - What it is: `faltingsRiemannRoch` (rr/FaltingsRRFinalTheorem.lean) [built]. It is divisor-level RR for the
     λ-norm *defined by insertion* (axioms (ii) and (iii) along `d.support.toList`, starting from a free ν0), for
     every smooth area density A.
   - What the rr/ layer actually uses about G_A: only symmetry, positivity and the local log form. [V] The Green
     equation and normalization lemmas occur only in `FaltingsRRActualGreenWeakUniqueness.lean`, which is outside
     the closure.
   - What is not formalized: Faltings' Theorem 1 (well-definedness, word independence, isometry invariance,
     normalization) and the admissibility of the residue metric.
   - For A ≠ μ_Ar this χ is not invariant under D ↦ D + div̂f. The argument:
     - Assume (div̂f, ·) = 0. RR then gives χ(D + div̂f) − χ(D) = −½ κ_ω(div̂f).
     - κ_ω(div̂f) = Σ_x n_x h(x) = ∫ log|f|² dd^c h, where h = log(‖·‖_{Green,O(K)}/‖·‖_res).
     - dd^c h = (2g−2)μ_A − c₁(ω̂_res).
     - This vanishes when A = μ_Ar (Arakelov). The converse is [conj] (§(g)).
   - **"Faltings' RR as in the paper" is milestone M5, on the critical path.**
2. **Noether does not need §5.** Thms 4–5 form a separate, optional lane.
3. **Noether is split into two theorems, so that neither is vacuous (critic S4).**
   - **M7 (reduction):** Mumford ⇒ Noether *with the Mumford defect* δ^Mum_w, a concrete number computed from the
     Mumford section and the fold metric. The statement contains no free δ.
   - **M9 (identification):** δ^Mum_w = δ(X_w), where δ(X_w) is Faltings' theta-defined δ (M8). This is the analytic
     identity AN.
   - Only M7 + M9 together are called "Noether's formula". δ := Mumford defect is never used as the definition of
     Faltings' δ.
4. **Mumford for genus ≥ 2 is a permanent named hypothesis of M7 (user decision 2026-10-30).** It is owned by the
   Deligne session, is assumed rather than proved, and has no proof milestone.
5. **Use the Faltings form of Mumford, with λ = det RΓ:** λ(ω)^{⊗13} ⊗ λ(ω^{⊗2})^{−1} ≅ O(Δ).
   - This is Mumford's λ₂ = 13λ₁ − δ, i.e. λ_n = λ₁ + C(n,2)κ₁ with κ₁ = 12λ₁ − δ.
   - Our RR then turns λ(ω²) into λ(ω) plus ω̂², so no Deligne-pairing metric is needed.
6. **omega_rel: instantiate it, don't rewrite.** The endpoint is ∀ (omega_rel, eOmega).
   - M2 constructs K with O(K) ≅ ω.
   - After admissibility (M4), K̂ := K + Σ_w c_w F_w makes the residue metric equal to the Green metric of Ô(K̂).
     Then δ(E) ≡ 0 and κ_ω(D) = (D, K̂).

## (a) Dependency chain (X → B = Spec O_K regular, X_K smooth and geometrically irreducible, of genus g)

**Conventions, fixed here once:**
- Places w ∈ InfinitePlace K, with ε_w = `w.mult` (1 if real, 2 if complex). A sum Σ_σ over embeddings equals
  Σ_w ε_w, because all metrics are conjugation-invariant.
- deg L̂ = Σ_p ord_p(s) log Np − Σ_w ε_w log‖s‖_w, for any rational section s ≠ 0.
- O(Δ) := O(Σ_p δ_p·[p]). Its canonical section 1_Δ has ord_p = δ_p ≥ 0 and norm 1 at every w.
- δ_p is the number of singular points of the geometric fibre X_{p̄}. On a regular semistable X every node has
  thickness 1.
- h(X) := deg(det π_*ω, L²) is *unnormalized*: no 1/[K:ℚ].

| node | § / pp. | statement |
|---|---|---|
| N1 | §1 | **Green function** g_μ on X_w: ∂∂̄/πi log g(·,Q) = μ − δ_Q, ∫ log g μ = 0, g(P,Q) = g(Q,P). ‖1‖_{O(P)}(Q) = g(P,Q). A metric is admissible iff c₁ = deg·μ. |
| N2 | §1 | μ_Ar = (i/2g) Σ_j ω_j∧ω̄_j (L²-orthonormal ω_j). It is positive for g ≥ 1. |
| N3 | §1 | **Residue metric** ‖dz‖(P) = lim_{Q→P} \|z(Q)−z(P)\|/g(P,Q). It is admissible for μ = μ_Ar (Arakelov). For general μ: c₁(ω̂_res) − (2g−2)μ = 2g(μ_Ar − μ) [conj; sign to check]. |
| N4 | §2, 389–392 | D = D_fin + Σ_w r_w F_w. (D,E) = Σ_p (D,E)_p log Np + Σ_w ε_w(−log g_w(D_w,E_w)). (D,F_w) = ε_w·deg D_K, (F_w,F_v) = 0, (div̂f, D) = 0, where div̂f includes its F_w parts. |
| N5 | §2/§4 | Adjunction: (E, E+ω̂) = log N(𝔇_{O_E/O_K}) (the different of the *order* O_E). For a section: (P,P) = −(P,ω̂). |
| N6 | §3, 392–400 | **Thm 1.** For admissible L on X_w there is a metric on λ(L) = det RΓ(X_w,L) satisfying (i) isometry invariance, (ii) scaling a ↦ a^{χ(L)}, (iii) the point-insertion isometry, and (iv) L² on λ(Ω) with H¹(Ω) ≅ ℂ by trace. It is unique. |
| N7 | §3, ~p.402 | δ(X_w): the Thm 1 metric on λ(L)^{−1} ≅ O(Θ)\|_{[L]} (deg L = g−1) equals exp(−δ/8)·‖θ‖ [paper?: sign and normalization]. |
| N8 | §4, 404–406 | **Thm 3.** χ(L̂) = ½(L̂, L̂ − ω̂) + χ(Ô), for admissible L̂ and A = μ_Ar. Hence χ(ω̂) = χ(Ô). |
| N9–N10 | §5 | Thm 4 (Hodge index), Thm 5 (ω̂ nef, ω̂² ≥ 0). Off path. |
| N11 | §6 | Faltings height h(X) as above [paper?: placement]. |
| N12 | §6, 411–416 | **Thm 6**, X semistable: 12 h(X) = (ω̂,ω̂) + Σ_p δ_p log Np + Σ_w ε_w δ(X_w) − 4g[K:ℚ] log 2π. [paper?: Faltings has an unspecified a(g); −4g log 2π is Moret-Bailly 1989.] |
| N13 | §7 | Elliptic curves. Used as the g = 1 regression in M10. |

**Chain to N12, with consistent signs (corrects critic S3; re-derived independently):**
1. **Mumford.** s ∈ λ(ω)^{13} ⊗ λ(ω²)^{−1} is the Mumford section, with div s = Δ (ord_p s = δ_p). Using fold or
   Faltings metrics on both λ's: 13χ(ω̂) − χ(ω̂²) = Σ_p δ_p log Np − Σ_w ε_w log‖s‖_w.
   - Rev 1 used μ = s⁻¹ with ord_p μ = +δ_p. Under λ(ω²) ≅ λ(ω)^{13}⊗O(−Δ) this is wrong: ord_p μ = −δ_p.
2. **RR at K̂ and 2K̂.** These need M4, so that δ(E) ≡ 0. χ(K̂) = χ(Ô) and χ(2K̂) = (4ω̂² − 2ω̂²)/2 + χ(Ô). Hence
   χ(ω̂²) − χ(ω̂) = (ω̂,ω̂).
3. **Normalization.** (iv) + H¹(X,ω) ≅ O_K (trace) + H¹(X,O_X) torsion-free together give χ(ω̂) = h(X).
   - Without torsion-freeness, duality gives H¹(ω) ≅ O_K ⊕ Ext¹(H¹(O)_tors, O_K) and step 3 fails.
   - Torsion-freeness holds when the fibres are reduced and connected, in particular when they are semistable.
4. **Combine.** From 1–3: 12 h(X) = (ω̂,ω̂) + Σ_p δ_p log Np − Σ_w ε_w log‖s‖_w.
   - Define **δ^Mum_w := −log‖s‖_w + 4g log 2π**. Then
     12 h(X) = ω̂² + Σ δ_p log Np + Σ_w ε_w δ^Mum_w − 4g[K:ℚ] log 2π. **This is M7.**
   - Changing s by a unit u ∈ O_K^× changes Σ_w ε_w log‖s‖_w by Σ_w ε_w log|u|_w = 0, so M7 is independent of the
     choice of s. The individual δ^Mum_w need the canonical s, which M9 requires.
5. **AN.** δ^Mum_w = δ(X_w), i.e. log‖s⁻¹‖_w = δ(X_w) − 4g log 2π. **This is M9**, and M7 + M9 give N12.

**g = 1 paper check of the signs** [paper?, from memory of Faltings §7 and Silverman]:
- δ(E) = −log(|Δ(τ)|·(Im τ)^6) − 8 log 2π, δ_p = v_p(Δ_min), ω̂² = 0.
- Then 12 h = log|NΔ| − Σ_w ε_w log(|Δ(τ_w)|(Im τ_w)^6) − 12[K:ℚ] log 2π. This is the classical formula, so the
  "+Σδ" sign is consistent.

## (b) What exists (updated)

| node | existing objects | status |
|---|---|---|
| N8 now | `rr/FaltingsRRFinalTheorem.lean` `faltingsRiemannRoch` (D : private `actualRRDivisor`). Hypotheses: hregular, hdim, hSmooth, P, A, ν0, omega_rel, eOmega, σ (unused), hGI. R3 is discharged by `actualRRTraceFrameCartierFactor_holds` (…CartierFactorInstance.lean:225) | [built][V] |
| N8 now | κ_ω = `actualRRLineBundleCanonicalPairing` (LineBundleFinalAssembly.lean:80) = (D, omega_rel) + Σ d_p δ(E_p), with δ = log(Green/residue) | [built] |
| N8 now | no Lean inhabitant of the hypothesis bundle: omega_rel/eOmega are never constructed (S1) | [V] |
| N8 word | `lbRRFixedWord_riemannRoch` (LineBundleFinalAssembly.lean:94) holds for *every* list `ps`. Its RHS (`actualRRFixedWordDivisor`, TerminalFold.lean:71, plus the δ-sum) is permutation-invariant, so numeric word independence is about 20 lines. Per-place norm equality is open | [V] |
| names | `actualRRPrime` is declared `private` in 4 files (SignedDivisorLines:28, DistinctPrimeMeeting:25, NativeCycleAffine:25, VerticalGeometricDegree:24); `actualRRDivisor` (:542). Reached through `mkPrivateNameCore` (S7) | [V] |
| ω | `omegaAdj` (RelativeCanonical/OriginalRelativeAdjunctionLineCore.lean:64) = det N ⊗ i*omegaPN, with omegaPN := O(−N−1). Docstring: "adjunction candidate … intrinsic comparison still required". It is not proved to be dualizing (S2) | [V] |
| ℙ¹ | `p1SerreLCICurve` (SerreLambda/P1SerreGeometricSetup.lean:60); `p1SerreOmegaAdjIso : omegaAdj ≅ P1Twist (−2)` (:102) | [src] |
| N1 | `complexFibreMultiplicativeGreen` (Archimedean/ComplexFibreMultiplicativeGreen.lean:46), `_reciprocity` | [built] |
| N1 | depends on the partition P (area measure is a sum over P; correction chosen by `Classical.choose`). P-independence is *unproven* | |
| N2 | `complexFibreCanonicalBergmanDensity` (…CanonicalBergmanDensity.lean:39): `_integral_one`, `_pos_iff`. Built from *analytic* forms; no base-point-freeness | [src] |
| N3 | `actualOriginalOmegaPointCore` (rr/FaltingsRRActualOriginalOmegaPointMetric.lean:71) = ‖coord‖·e^{Re R} = lim \|z\|/G_A, via `complexFibreMultiplicativeGreen_chart_eventuallyEq` (critic M2). The limit is not stated as a lemma. Admissibility absent | [built]/[src] |
| N4 | `actualRRIntersection` (rr/FaltingsRRActualIntersection.lean:188) : `AdditiveIntersection`; (D,rF) = deg·Σ ε_w r_w via `archFibreMass`. (div̂f,·) = 0 absent (only the number-field product formula, `Calculus/ArakelovPrincipalProductFormula.lean`) | [built] |
| N5 | `actualRRHorizontalConstant_trace_intersection` (TraceRestrictionIntersection.lean:243): 2b_E + (E,E) + κ_ω(E) = 0. b_E = −½ log N(𝔇_{O_E}) unproven | [built]/[conj] |
| N6 | the fold: `actualRRGreenLambdaNorm` (NumericalInfinity.lean:63), `actualRRFiniteSignedNorm` (FiniteSignedNorm.lean:257); (ii) = `_infinite_action`. Legacy abstract `Calculus/DetCohomologyDefs.DetSystem` | [built]/[hyp] |
| N7 | none on Faltings' definition. `m5DeltaF` (Archimedean/M5DeltaDefect.lean:66, Deligne form, shared; name must stay stable); Wentworth field `faltingsDelta` | [src]/[hyp] |
| N7 | `Archimedean/ThetaFamily/` (310 files, 28.7k lines): Abel periods and characters; no Riemann theta function, no Θ = W_{g−1} | [V] |
| N11 | `ComplexFibreIntrinsicHolomorphicFormPairing.lean:107` (+ `_partition_independent`); (i/2) normalization [conj] | [src] |
| N12 | numeric ledgers only (`MumfordNoetherLedger`, `DRR/Noether/{Boundary,Comparison}`, `Calculus/NoetherReverse`). Deligne session: genus 0 and 1 Mumford proved (up to sign), hyperelliptic conditional, g ≥ 2 none (their reply, entry point `ArithCoh.Deligne.drr_curve`, RequestProject/Deligne/DRRCurve.lean on codex/mumford-branch) | [src] |
| semistable | no `Semistable…` structure anywhere | [V] |

**Size calibration** [V, my own import-closure count from the import lines]:

| scope | files | lines |
|---|---|---|
| `faltingsRiemannRoch` closure | 2072 | 280k (rr 90k, Archimedean 72k, SerreLambda 37k) |
| Green function + reciprocity closure | 333 | 46.7k (39.7k Archimedean) |
| Bergman density closure | 302 | 43.3k (mostly shared) |

## (c) Owners (user decision 2026-10-30 applied; the Deligne addendum is merged here)

| concept | competing objects | owner | others become |
|---|---|---|---|
| Arakelov pairing | `AdditiveIntersection`+`actualRRIntersection`; `CalcPairing`; `ArakelovData`; muse `ArakelovPairing` | **this branch** (built; FRR stated in it) | adapters only when a consumer is ported. The Deligne session advises building the degree bridge natively on our surface: P1Cover fails when Cl(K) ≠ 1 |
| Green function | HEAD `complexFibreMultiplicativeGreen`; Jorgenson `arakelovGreen`; `M5ArakelovGreenData` | **HEAD** | a bridge only if a consumer needs it |
| ω metric | `actualOriginalOmegaPointCore`; `FaltingsRRResidueMetric`; M5; Jorgenson h_A (area-dual, a *different* metric) | **`actualOriginalOmegaPointCore`** | `FaltingsRRResidueMetric` **retired** from roots in M0 (no consumer; a bridge would cost 1–3k, per FRR_ARCH_HALF_PLAN §2) |
| λ metric | fold; `DetSystem`/`FaltingsTheorem1` (abstract MetrizedBundle classes); Quillen | **fold, via d3** | `DetSystem` legacy (no new consumers; it is over abstract classes, so no instance without a new adapter) |
| Faltings δ | `m5DeltaF`; Wentworth field; Quillen definitions | **this branch: `faltingsDelta` (theta, M8)** | `mumfordNormDefect` (M7) is our concrete defect; `m5DeltaF` (name stable) and the Wentworth field become theorems relating them |
| Mumford iso, g ≥ 2 | mumford/drr/HEAD Moduli files | **Deligne session**; **permanent named hypothesis** `FaltingsMumfordInput` in M7, no proof milestone | stale mirrors (zhang, muse, Aristotle, parshin) are never imported |
| Mumford, g = 0, 1 | Deligne session (proved, up to sign) | **Deligne session** | imported for the M10 regression |
| semistability, δ_p | none | **Deligne session** (node charts are theirs) | we import `Semistable`/`nodeCount` |
| LCI relative duality for `omegaAdj`; H¹(X,ω) ≅ O_K; H¹(X,O) torsion-free | none (theirs is Čech/P1Cover only) | **Deligne session** | hypotheses of M6/M7 until imported |
| canonical divisor K | mumford `MumfordCanonicalDivisor*` (divisor given as data) | **this branch (M2)** | they import ours |
| OmegaAdjKaehler | Jorgenson originals; ported Codex copies | **HEAD's ported copies** | never import both |

**Where relative duality for `omegaAdj` is needed (S2):**
- Step 3: integral H¹(X,ω) ≅ O_K by trace.
- (iv): H¹(X_w,Ω) ≅ ℂ, on the complex side via `omegaAdjKaehlerIso`.
- Identifying λ(ω) ≅ λ(O) inside the Mumford hypothesis: the producer must use `omegaAdj`, or supply an iso to its
  own ω.

**RR itself does not need it.** κ_ω is numerically forced by RR, since κ_ω(D) = D·D − 2(χ(D) − χ(0)).

**Plug-in rule:** the Deligne session's objects arrive by `import` once they are in HEAD, moved once into a `…Core`
module if their closure is too heavy. Until then they are typed hypotheses with *their* field names.

## (d) Interfaces (compiled together with their instances in M0; rev 1's "freeze before compile" is withdrawn)

**d1. Pairing** (`rr/FaltingsIfacePairing.lean`, Noether lane)
```
structure ArakelovPairingSpec (C) extends AdditiveIntersection (RR.Divisor C) where
  fibre_right  : ∀ D w, pair D (F w) = (w.mult : ℝ) * genericDegree D
  fibre_fibre  : ∀ v w, pair (F v) (F w) = 0
  horiz_kernel : ∀ p q, p ≠ q → pair p q = finiteLength p q + Σ_w w.mult * (−log G_w(p,q))
-- separate Prop (M5b): ∀ f D, pair (arakelovPrincipal f) D = 0, with arakelovPrincipal f containing its F_w parts
```
Instance: `actualRRIntersection`.

**d2. ω metric** (`rr/FaltingsIfaceOmegaMetric.lean`, arch lane)
```
structure ArakelovOmegaMetric (C w hSmooth P A) where
  norm    : ∀ p, pointFibre (omegaAdj C) p → ℝ        -- homogeneous, positive
  residue : ∀ p z, Tendsto (fun q => ‖z q − z p‖ / G_A(p,q)) (𝓝[≠] p) (𝓝 (norm p (dz p)))
def OmegaAdmissible : Prop := c₁(ω̂) = (2g−2)·μ_Ar      -- M4, with A = μ_Ar
```
Instance: `actualOriginalOmegaPointCore`. The residue limit is about 30 lines, in M0.

**d3. λ metric** (`rr/FaltingsIfaceLambdaMetric.lean`, Λ lane)
```
structure FaltingsLambdaMetric (C w …) where
  N        : ∀ D, pointLambda (complexLine (O D)) → ℝ
  scale    : N (D + t•F v) = exp(−[v=w]·t·χgeom D) · N D                 -- (ii)
  insertH  : ∀ horizontal prime E, N (D+E) = transport (insertion iso) (N D ⊗ ‖·‖_{O(D+E)|E})   -- (iii)
  insertV  : ∀ vertical prime V, N (D+V) = transport (O(V)_w ≅ O) (N D)   -- missing in rev 1 (critic M7)
theorem unique : N 0 = N' 0 → N = N'        -- from scale + insertH + insertV, with every word
-- separate Props: isometry (M5f, per place, requires A = μ_Ar); normalized (iv) at K̂ (M5d)
```
Instance: the fold, for the fixed word. `insertH`/`insertV` for an arbitrary word need M5(f) per place. Numeric
consequences need only M0.

**d4. Mumford hypothesis** (`rr/FaltingsIfaceMumford.lean`, Noether lane; producer: Deligne session; permanent
for g ≥ 2)
```
structure FaltingsMumfordInput (C) [Semistable C] where       -- Semistable, nodeCount: Deligne session
  s       : λ(ω)^{⊗13} ⊗ λ(ω^{⊗2})^{⊗−1}  (generic section; λ = det RΓ on the original lines)
  isMumford : s restricts on X_K to the canonical Mumford iso (up to sign)
  ord     : ∀ p, ordAt p s = nodeCount C p                    -- div s = Δ, δ_p ≥ 0
def mumfordNormDefect (I) (M : FaltingsLambdaMetric) (w) : ℝ := −log ‖I.s‖_{w,M} + 4g·log(2π)
```
`isMumford` keeps the hypothesis from being "any section with divisor Δ". M7's Σ_w is unit-invariant anyway; the
per-place values need it.

**d5. δ and height** (`rr/FaltingsIfaceDelta.lean`, Noether lane)
```
def faltingsHeight (C) : ℝ := arakelovDegree (det H⁰(X,ω), L² (i/2)∫ω∧η̄)    -- unnormalized
structure FaltingsDeltaSpec (M) where δ : InfinitePlace K → ℝ; theta : …   -- M8 only
theorem FaltingsDeltaSpec.unique : S.δ = S'.δ        -- theta at one L with θ(L) ≠ 0 determines δ
```
No theorem may take a `FaltingsDeltaSpec` as a free hypothesis until M8 provides an instance.

## (e) Work plan

**FRR leftovers in our tree** (rev 1 list, updated):
1. R3 is done.
2. omega_rel/eOmega are uninstantiated: M1 (ℙ¹) and M2.
3. ν0 is free: M5(d).
4. P-independence of G_A is unproven: M5(g).
5. The ∀A corollary and the μ_Ar instance: M0 and M3.
6. The private names: M0.
7. b_E = −½ log N(𝔇_{O_E}): optional.
8. Retire `FaltingsRRActualFinalAssembly03` and `FaltingsRRResidueMetric`, and the root-level copies that differ
   from rr/ (critic N4).
9. Speed debt: `VerticalFixedPowerChi`, 565 s.
10. Re-word claims and docstrings as in decision 0.1 (FRR_STATUS was already corrected in `ba59021cd`).

**M0. Hygiene, cheap corollaries, compiled interfaces** (1–2k; ~3 days).
- (a) Lane F, `rr/FaltingsRRPublicNames.lean`: public abbrevs `ArithCoh.Faltings.RR.{Prime, Divisor, divisorSheaf}`.
  The four private `actualRRPrime` copies are rewritten to it, and `faltingsRiemannRoch` is restated with them.
- (b) Lane F, `rr/FaltingsRRCorollaries.lean`:
  - κ_ω independent of (omega_rel, eOmega), from RR (≈10 lines);
  - numeric word independence, from `lbRRFixedWord_riemannRoch` (≈20 lines);
  - the ∀A corollary.
- (c) d1–d3 with their instances, and the d2 residue limit (≈30 lines).
- (d) Retirements: leftover item 8.
- Risk: low. The public-name restatement may disturb elaboration; budget 1 day.

**M1. Smoke test on ℙ¹_{O_K}** (1–4k; Lane F).
- File: `rr/FaltingsRRSmokeP1.lean`.
- Prove hregular, hdim, `IsIntegral`, hSmooth and hGI for `p1SerreLCICurve`.
- omega_rel := −2·[∞], where ∞ is the horizontal prime of the ∞-section.
- eOmega := O(−[∞])^{⊗2} ≅ P1Twist(−2) ≅ omegaAdj, via `p1SerreOmegaAdjIso` and a new O(−[∞]) ≅ O(−1).
- Instantiate `faltingsRiemannRoch`.
- Risks:
  - hregular (spanFinrank = Krull dimension at the closed points of ℙ¹ over a Dedekind ring) has no donor [conj].
  - It is genus 0, so it checks only that the hypotheses are consistent.

**M2. Cartier divisor for ω** (3–8k; Lane K).
- Files: `rr/FaltingsCanonicalCartier{Section,Divisor,Iso}.lean`.
- Content: a rational section s of `omegaAdj`; div s with finite support; O(div s) ≅ omegaAdj (S2/normality).
- Reuse `actualRRPrimeIdeal_locallyRankOne`, `Calculus/{RegularLocalHeightOneGenerator, ForwardReverseS2Glue}.lean`.
- Risk: high. Mathlib has no Hartogs/UFD result [conj]; probe for 1 day first.

**M3. μ_Ar as an area density** (5–20k, was 2–6k; arch lane).
- File: `Archimedean/ComplexFibreArakelovAreaDensity.lean`.
- Content: no common zeros of holomorphic forms for g ≥ 1, plus smoothness.
- The existing density uses *analytic* forms, so this needs analytic RR on X_w, h⁰(Ω(−P)) = g−1, or a GAGA
  comparison. Look first at `Calculus/Theorem1ActualAnalyticSerreGaga.lean`.

**M4. Admissibility of ω̂_res for μ_Ar** (30–80k, was 5–15k; arch lane). The main analytic risk.
- Content: Hodge decomposition of L² one-forms; the identity relating ∂_z∂̄_w log G to the Bergman kernel;
  diagonal regularization; c₁(ω̂_res) = (2g−2)μ_Ar.
- Calibration: the Green function alone is ≈40k lines of Archimedean closure.
- Prerequisite of M5(c,e,f) (critic S5.3).

**M5. "Faltings' RR as in the paper"** (critical path; Λ lane; pieces).
- (a) Numeric word independence: done in M0.
- (b) `rr/FaltingsArakelovPrincipal.lean`: (div̂f, D) = 0, from the Green equation, the finite product formula on
  K(E) and `ArakelovPrincipalProductFormula`. 3–10k.
- (c) `rr/FaltingsLambdaNumericInvariance.lean`: χ(D + div̂f) = χ(D) for A = μ_Ar, from RR + (b) + M4.
  Under 0.5k.
- (d) `rr/FaltingsLambdaNormalization.lean`: fix ν0 by (iv) at K̂, using the L² pairing and M2. 1–3k.
- (e) `rr/FaltingsRRPaper.lean`: `faltingsRR_paper` (A = μ_Ar, ω̂ := Ô(K̂), κ_ω(D) = (D, ω̂), χ well defined on
  admissible L̂ ≅ Ô(D)). 0.5–1k.
- (f) `rr/FaltingsLambdaPerPlace.lean`: per-place word and isometry invariance of the fold norm. This is Theorem 1
  (i)–(iii) for arithmetic bundles. 5–20k. Needed only for M9.
- (g) `Archimedean/ComplexFibreGreenPartitionIndependence.lean`: P-independence of G_A. 1–5k.
- Prerequisites: (c) and (e) need M2, M3, M4.

**M6. Height and normalization** (ours 1–3k; duality is the Deligne session's).
- File: `rr/FaltingsHeight.lean`: `faltingsHeight`, and χ(ω̂) = h(X).
- Hypotheses: trace iso H¹(X,ω) ≅ O_K and H¹(X,O) torsion-free (Deligne session, imported when ready).
- Pin all conventions here: (i/2) vs 1/2π, and χ's deg Ô_K = 0 normalization (critic M6; it affects the
  ½ log|d_K| term).

**M7. Noether with the Mumford defect (reduction)** (1–2k; Noether lane).
- File: `rr/FaltingsNoether.lean`: `faltingsNoether_mumfordDefect`.
- Hypotheses:
  - **permanent**: `[Semistable C]` and `I : FaltingsMumfordInput C` (g ≥ 2);
  - **to be discharged**: the outputs of M5(e) and M6.
- Conclusion: 12·faltingsHeight C = pair ω̂ ω̂ + Σ_p nodeCount p · log Np + Σ_w w.mult · mumfordNormDefect I M w
  − 4g[K:ℚ] log 2π. (Rev 1's spurious [K:ℚ] on the left side and the missing `w.mult` are fixed.)
- It can be written right after M0 with the M5 and M6 outputs as hypotheses; these are discharged as they land.
- Risk: low.

**M8. Faltings δ via theta** (80–200k, was 10–30k; Λ + arch lanes).
- Content:
  - Theorem 1 on X_w for every admissible L, not just O(D_arith);
  - Riemann's θ on the period torus (Abel periods exist in ThetaFamily);
  - Θ = W_{g−1};
  - θ-metric curvature;
  - `faltingsDelta` and `FaltingsDeltaSpec.unique`.
- Research-scale in Lean.

**M9. AN: mumfordNormDefect = faltingsDelta** (no credible estimate, ≥100k).
- Faltings' proof uses moduli (pluriharmonicity on M_g, boundary growth) plus Moret-Bailly for the constant.
  Nothing on any branch builds M̄_g for our X.
- Needs M5(f), M8 and the canonical s.
- Recommendation: ask the user whether AN, like Mumford, should become a permanent named hypothesis.

**M10. g = 1 regression** (2–5k; Noether lane, using the Deligne session's genus-1 Mumford).
- Instantiate d4 for semistable elliptic X.
- Check M7's sign convention against δ(E) = −log(|Δ|(Im τ)^6) − 8 log 2π.
- Do this before any further change to d4.

**M11. §5** (off path, optional): Thm 4(a) geometric fibre matrix to `WeightedFibreHodge` (2–5k); 4(c) and Thm 5
later.

**Order:**
- M0 → M1 → {M2, M3, M5(b), M5(g), M6, M7 statement} in parallel → M4 → M5(c–e) → M7 discharged.
- Then M10.
- M8, M5(f) and M9 are long-term, and M11 is optional.

**Honest endpoint.** Within reach: M7 with permanent hypotheses (Mumford g ≥ 2, semistability, duality) and with
δ^Mum in place of δ. Faltings' δ in the formula needs M8 + M9.

## (f) Coordination rules

1. **One owner per file and full name.** Prefixes:

   | lane | prefix |
   |---|---|
   | Noether | `faltingsNoether…`, `faltingsHeight…`, `faltingsDelta…`, `mumfordNormDefect`, `FaltingsIface*` |
   | Λ | `faltingsLambda…` |
   | K | `frrCanonical…` |
   | arch | `arakelov…` |
   | F | `actualRR…`, `ArithCoh.Faltings.RR.*` |

   Before adding a name, run `git grep -n "def <n>\|theorem <n>\|structure <n>\|abbrev <n>"` over HEAD and over
   mumford, drr, faltings and jorgenson. **No new `private` declaration may be reached by `mkPrivateNameCore`
   from another file**; make the declaration public instead (S7). Do not reference new `_proof_N` names (critic
   M1).
2. **Re-export, never copy.** Port byte-identical, or log the port with its source commit. Keep the names
   `m5DeltaF` and `drr_curve` stable.
3. **Interfaces with instances.**
   - Concrete defs are unfolded only in their instance file.
   - A second construction of an existing concept needs an equality theorem in the same commit, or it is
     retired.
   - **No hypothesis structure may carry a free field that also occurs in the conclusion** (the S4 lesson).
4. **Compile as you go.**
   - No file over 400 lines without a green `lake build <module>`; at most one unbuilt file per agent.
   - Every theorem has a written type.
   - `#print axioms` goes in the paired Audit file.
   - Check with `lake` (8M heartbeats), not `tl.sh` defaults (critic N6).
5. **Budgets.**
   - ≤ 60 s per declaration and ≤ 300 s per file.
   - ½ day per theorem attempt. After 2 failures, write an obstacle note here.
   - Re-estimate a milestone at 50% of its budget.
6. **Freezing.** An interface is frozen only after it has compiled together with its instance. A change after
   that needs a note here and a check of every consumer.
7. **Status words:** built / checked (receipt re-run) / src / hyp / conj. A conditional theorem must list its
   hypotheses in its docstring.

## (g) Disposition of FRR_CRITIC_REVIEW.md

**Accepted after my own check:**

| item | how I checked it | what changed in the roadmap |
|---|---|---|
| B1 | grep of Green lemmas in rr/ plus my closure script | decision 0.1; M5 |
| S1 | read FinalTheorem.lean and `p1SerreOmegaAdjIso` | M1 |
| S2 | read the omegaAdj and omegaPN sources | §(c) note |
| S3 | re-derived from Mumford's κ₁ = 12λ₁ − δ, λ₂ = λ₁ + κ₁, and the deg convention; consistent with the g = 1 formula | chain in §(a) |
| S4 | — | M7/M9 split |
| S5.1 | duality for proper curves over a Dedekind base | H¹(ω) torsion-free added to step 3 |
| S5.2, S5.3 | AN is a statement about Faltings' metric; fold isometry invariance would force κ_ω(div̂f) = 0 | M5 before M9; M4 before M5 |
| S6 | — | M7 weights and [K:ℚ] |
| S7 | grep of the private `actualRRPrime` copies | M0(a) |
| M3 | read `lbRRFixedWord_riemannRoch` | M0(b) |
| M7, M8 | M8 recalibrated with my closure counts | d1/d3; sizes |
| N7 | — | roadmap made current |

**Rejected or qualified:**
- **B1, "κ_ω(div̂f) = 0 for all f iff A = μ_Ar".** I accept the "if" direction. The "only if" direction needs two
  things that are not shown: the curvature identity N3 (whose sign I could not check), and a separation argument
  showing that log|f|_w for f ∈ K(X)^× (all places at once) detects a nonzero exact (1,1)-form. I keep it
  [conj]. The plan does not depend on it.
- **S4 fix "MumfordNormFormula takes S explicitly".** Not adopted. Threading a free δ through a hypothesis is exactly
  what S4 objects to. Instead δ^Mum is computed from s, and the theta δ enters only in M9.
- **S5 "assign owners / UNOWNED".** Superseded by the user's decision: semistability, LCI duality and Mumford
  g ≥ 2 belong to the Deligne session, and Mumford g ≥ 2 is a permanent hypothesis with no proof milestone.
- **M9 "plan conflicts with `DetSystem`".** Qualified. `DetSystem` is stated over abstract `MetrizedBundle` classes,
  so instantiating it would need a new adapter with no consumer. It is marked legacy instead.
- **S3's "add the g = 1 check before freezing d4".** Accepted, but it is not blocking: the paper check above
  already confirms the sign, and the Lean regression is M10.
- **M8 "M3 plausible only with algebraic forms".** Agreed, and I re-estimated M3 upward: the existing density uses
  analytic forms.
