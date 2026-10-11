# Scan record, 2026-10-10 (fifth pass): new commits, three-step exercise

This record follows `DISCUSSION_RECORD_2026-10-10_FOURTH_SCAN.md` (`8eee1be`). It covers the commits after that, in three steps:

1. mechanisms;
2. Deligne-pairing forms;
3. extension to all of M₃.

It also records the target in h-form and the slope table from the discussion between the two scans (§2.0). No Lean code is added.

**Status tags:**

- **[repo]** cites a module with a focused-check log or a passing CI run; axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **[note]** is a paper-level note.
- **[unaudited]** is Lean with no passing check when this was written.
- **[derived]** was derived for this record and is not machine-checked.

**Conventions** (as in the fourth record):

- h = h_F, W = ⟨ω̄,ω̄⟩, Δ = Δ₀ + Δ₁, δ = δ_F.
- Noether in genus 3: 12h = W + Δ + δ − 12 log 2π.
- H := H_Petri; L := log‖j_ν‖, summed over archimedean places.
- Ξ = j_ν ⊗ 1_Δ ∈ λ⁹, which needs gate D and the Mumford isomorphism.
- Target (T): W ≤ 3(Δ + δ_F) + (field term) + C.

---

## 0. What was scanned

Scan points:

- `codex/parshin-ramification`: `8eee1be` to `d204c5d`;
- `main`: `73b2095` to `211638e`;
- `research/picard-serre-node-…`: `1eb66a8` to `b30edd7`;
- `codex/faltings-two-papers-20261010`: to `5719c25`;
- `codex/drr-spectral-determinant-line-bridge-20261010`: to `fc63f4e`.

| Location | Commits | Content | Check status |
|---|---|---|---|
| `codex/parshin-ramification` | `2c1f045` (+ merge `d204c5d`) | `DoubleConicSections`; source note archived under `sources/double_conic_sections_20261010/` | [repo] 57 declarations, 3520 jobs |
| `main` | `cde6de7`, `211638e` (from the new branch `codex/wentworth-trace-l1-20261010`) | Wentworth annulus and transfer Fourier ℓ¹ bounds | [repo]: CI passed; 15-endpoint axiom audit |
| `research/picard-serre-node-…` | `e593f4d`, `f5dc7be`, `b30edd7` | `ParameterRegularity`: s is regular in the completed node, in any characteristic | CI passed at `e593f4d`; failed at `f5dc7be` and `b30edd7` |
| `codex/faltings-two-papers-20261010` | `5f4c6da`, `d911322`, `5719c25` | fixes for Lean elaboration errors | [unaudited]; later head `6f05db3` CI in progress |
| `codex/drr-spectral-determinant-line-bridge-20261010` | `aabdb44`…`fc63f4e` | full degree-one Hilbert basis (harmonic plus positive); note `THIRD_ITERATION_FULL_DEGREE_ONE_2026-10-10.md` | [unaudited]; CI runs in progress |

**Appeared after the scan points; not covered here.** Contents are taken from commit titles only.

- `codex/double-conic-jacobian-bezout-20261010`: a discriminant Bezout certificate in the chart, and a denominator-free canonical transition.
- `research/picard-node-normalization-closure-20261010`: a Hensel cube unit, and an assembled Picard completed normalization in which node normality is the only remaining premise.
- `codex/wentworth-harmonic-energy-20261010`: finite harmonic Galerkin energy.

---

## 1. Step 1: mechanisms

Labels continue from N15–N20 of the fourth record.

### N21. Double-conic sections (`DoubleConicSections` [repo]; source note [note])

**In Lean** (`Tower`, `Charts`, `Differentials`):

- **Coordinate ring.** A = R[X,Y,Z,U]/(XZ − Y² − aU, U² − X⁴ − Z⁴) is built as two successive `AdjoinRoot` steps: first U² = x⁴ + z⁴, then Y² = xz − aU. `towerBasis` and `fourBasis` give a basis of size 4 over B = R[x,z]. No free-basis, splitting or flatness hypothesis is supplied. The universal property and the uniqueness of algebra maps are proved.
- **Chart.** The chart x = 1 is flat over R (`chart_flat`, `chartProjection_flat`). The eliminated equation u² − 1 − (y² + au)⁴ = 0 holds (`chart_elimination`).
- **Differentials.** Every R-derivation D satisfies:
  - 2Y·dY = dz − a·dU;
  - 2U·dU = 4z³·dz;
  - (2U − 4az³)·dU = 8Yz³·dY.

  These hold in particular for the universal Kähler derivation.

**In the note only** (not in Lean):

1. A = B ⊕ BY ⊕ BU ⊕ BYU, with A₁ = R³ and A₂ = R⁶.
2. D₊(X) and D₊(Z) cover Proj A, and H⁰(C, O(d)) = A_d (by comparing the two charts).
3. Čech table:

   | | H⁰ | H¹ |
   |---|---|---|
   | O | R | R³ |
   | O(1) | R³ | R |
   | O(2) | R⁶ | 0 |

   The surviving monomials are U/XZ, YU/X²Z and YU/XZ² for d = 0, and YU/XZ for d = 1. I re-checked these by degree count.
4. Over ℤ₅ with a = 5ᵐ, C is smooth, and ω_{C/R} ≅ O(1) through explicit frames η_X and η_Z with η_Z = z·η_X.
5. The Petri map Sym² H⁰(ω) → H⁰(ω²) is equivalent to diag(1,1,1,1,1,a), so its cokernel is ℤ₅/(5ᵐ), of length m.

### N22. Node parameter regularity (research branch; [repo] at `e593f4d`)

- `completed_node_parameter_regular`: s is left-regular in SeriesNode s = R[[U,V]]/(UV − s), in any characteristic.
- `completed_node_parameter_ne_zero`, `completed_node_parameter_power_regular`: s is nonzero there, and so is every power of s.
- `completed_node_divisor_regular`: every r ∈ R with r | s acts regularly. For a uniformizer this gives the torsion-free step behind flatness over a DVR.

### N23. Wentworth annulus ℓ¹ bounds [repo, `main`]

- For 0 ≤ r < 1: E_n(r) = 4(n+1)r^{n+1}/(1 − r^{n+1}), and 0 ≤ Σ_n E_n(r) ≤ 4r/(1 − r)³.
- The transfer weight is H_m(ε) = 4m·εᵐ/(1 − ε^{2m}), tied to the literal U⁻ multiplier, and 0 ≤ Σ_m H_m(ε) ≤ 4ε/(1 − ε)³.
- Still missing: the operator norm of the harmonic-extension map and the trace-ideal product bound.

### N24. DRR degree-one basis [unaudited]

- A draft Hilbert basis for the degree-one forms: positive range eigenmodes plus the finite harmonic part.
- The note corrects an earlier claim: finite weak harmonic H¹ was proved and checked on 9 Oct (`ComplexFibreIntegratedFiniteWeakH1`).

### N25. Faltings branch [unaudited]

Elaboration fixes only. `OneLoopDelta` still models δ as +6·log det Y + ((4g − 1)/(3g))·s; see §4.

---

## 2. Step 2: Deligne-pairing forms

### 2.0 The target in h-form, and the slope test on fixed curves [derived]

**Using Noether alone** (no Petri section, no gate D):

  **(T) ⇔ 3h_F ≤ Δ + δ_F + (field term) + C.**

The known direction is Faltings' W ≥ 0, which gives 12h_F ≥ Δ + δ_F − C. So h_F lies between (Δ + δ_F)/12 and the target upper bound (Δ + δ_F)/3.

**On a fixed curve B ⊂ M̄₃** with points x_t:

- The height machine gives h_F(x_t) = (λ·B)·h(t) + O(log), and Δ + (archimedean proximity) = (δ·B)·h(t) + O(1).
- The δ_F slopes near Δ₀ and Δ₁ are 11/9 and 8/3, both greater than 1. So under (T), archimedean proximity to ∂ adds to the right-hand side rather than subtracting from it.
- At leading order: **(T) on B ⇔ 3·λ·B ≤ δ·B**, which is the first record's c_B ≤ 3.

| Family B | 3λ·B / δ·B |
|---|---|
| Picard pencil | 1 (equality: 3h = Δ + O(1)) |
| double conic (fourth record, §2.3) | 3/8 |
| general quartic pencil (3,27) | 1/3 |
| (3,21) | 3/7 |
| (3,26) | 9/26 |
| complete curve B ⊂ M₃ | δ·B = 0: only the field term can pay |

**Function-field check.** For a genus-3 fibration S → B over a base of genus q:

- K_S² = 12λ·B − δ·B + 16(q − 1);
- e(S) = δ·B + 8(q − 1).

Miyaoka–Yau, K_S² ≤ 3e(S), then gives 3λ·B ≤ δ·B + 2(q − 1).

**What remains:**

- a constant C that is independent of B (a point x is t = 0 on its own pencil, so all of its height sits in C_B);
- complete curves, where only the field term can pay.

### 2.1 Explicit integral frames for the double-conic family [derived, from the N21 note]

- **Frames.** All entries of the Čech table are free with monomial bases. So:
  - λ = det H⁰(ω) has frame X∧Y∧Z (via ω ≅ O(1));
  - λ₂ = det H⁰(ω²) has the determinant of the six monomials;
  - λ(O) = R ⊗ (R³)⁻¹ has an explicit frame from the Čech classes.

  This makes the algebraic part of gate D, K ≅ λ₂ ⊗ λ⁻¹ through K = λ(ω²)⊗λ(O)⊗λ(ω)⁻², an explicit module identity on this family. The metric part is not covered.
- **Petri section.** In these frames j_ν = ±a, matching cokernel R/(a).
- **Boundary section.** Over each root of 4a⁴ − 1 there are two nodes (`two_singular_points`), so 1_Δ = (4a⁴ − 1)². Hence

  **Ξ_a = c·a·(4a⁴ − 1)²·(X∧Y∧Z)^{⊗9},**

  with c a power of 2 times the normalization of the Mumford isomorphism.
- **Checks.**
  - The divisor has degree 1 + 8 = 9 = 9·λ·B on the a-line.
  - X∧Y∧Z has a zero of order 1 at a = ∞ in the displayed complete-intersection frame; this is a frame-transition calculation, not a consequence of λ·B = 1 alone. So Ξ is regular and nonzero there, matching the smooth Fermat limit.
  - With a = 5ᵐ, the finite part of the divisor of Ξ is m·log 5 + 2·log M with M = 4·5^{4m} − 1. This is 9h from the fourth record, §2.3, and `finiteLedger`.

### 2.2 A test bed for the archimedean slopes [derived]

With j_ν = ±a we get L = log|a| + log‖e_P‖, where e_P is the monomial frame of P. The fourth record (§2.2) predicts L = (2/9)ℓ + O(log ℓ) near 2a² = ±1, the nonseparating degenerations. The frames are explicit, so this can be computed from period integrals of the forms X, Y, Z (via ω ≅ O(1)) on C_a(ℂ). The family has Δ₁·B = 0, so the slope −(1/3)ℓ near Δ₁ is not tested here.

### 2.3 Other terms [derived reading]

- **N22** is gate A on the local side (flatness of the stable model at a node). It adds no pairing term.
- **N23.** The plumbing error in the archimedean gluing is O(r), exponentially small in ℓ. It leaves the δ_F slopes of §2.0 unchanged.
- **N24** would supply the degree-one half of the constant-scaling DRR check in the third record (§2.7): that the L² norm on H¹ does not change under area scaling.

---

## 3. Step 3: extension to all of M₃

### 3.1 The weighted canonical model near H₃ [derived]

**The model.** Every genus-3 curve has a canonical ring presented as a weighted complete intersection of type (2,4) in P(1,1,1,2):

  q(X,Y,Z) = a·U,  U² = f(X,Y,Z).

- For a ≠ 0, eliminating U gives the plane quartic q² = a²f.
- For a = 0 it is the hyperelliptic double cover of the conic q = 0, branched along f = 0.

**The cokernel.** The only relation in degree 2 is q = aU. So Sym² A₁ → A₂ has cokernel R/(a) whenever q is a smooth conic.

**Normal form.** Over ℤ_p with p odd, a smooth conic is equivalent to XZ − Y². After a coordinate choice with V(X, Z) ∩ C = ∅, A is free of rank 4 over R[X,Z], and the N21 Čech argument goes through with f in place of X⁴ + Z⁴.

**Consequence.** At a prime p of smooth reduction:

- the local equation of H_Petri is a = 0;
- the contact is e_p = v_p(a);
- for non-hyperelliptic reduction a is a unit, and e_p = 0.

**What this depends on:**

- the weighted canonical-ring presentation over ℤ_p for general (q, f) (N21 treats only f = X⁴ + Z⁴);
- ω ≅ O(1) for general f, through frames like η_X and η_Z.

### 3.2 Table

| Piece | Holds on | All of M₃? |
|---|---|---|
| N21 Lean (tower, basis, chart flatness, differential relations) | (q, f) = (XZ − Y², X⁴ + Z⁴) | no |
| N21 method: canonical weighted model, Petri determinant = a (§3.1) | every curve with smooth reduction at odd p | yes, on the interior in odd residue characteristic (derived) |
| §2.0 (T) in h-form | every x | yes, as an equivalence (Noether only) |
| §2.0 slope test | fixed curves B | per curve; the constant C_B is not uniform |
| §2.1 frames and Ξ_a | the double-conic line | no; it is a test bed |
| N22 | every node R[[U,V]]/(UV − s), any characteristic | yes |
| N23 | every node degeneration at a complex place | yes (error terms) |
| N24, N25 | every fibre and dual graph | once compiled |

### 3.3 Local equation of H_Petri by stratum

| Stratum | Local equation | Source |
|---|---|---|
| interior (smooth reduction) | a = 0 in the canonical weighted model; e_p = v_p(a) | §3.1 (derived) |
| open part of Δ₁ | w − φ, with φ ∈ (s); min(e_p, n_p) = min(v_p(w), n_p) | `PetriContactNormalForm` (third record) |
| open part of Δ₀ | not derived | — |

**Open, unchanged:** 3h_F ≤ Δ + δ_F + (field term) + C, with C independent of x. None of N21–N25 gives an upper bound.

---

## 4. Consistency notes

1. **§2.1 agrees with the Lean ledger.** The finite divisor of Ξ_a is m·log 5 + 2·log M, which matches `DoubleConicCompensation.finiteLedger_exact` and the fourth record's 9h ≈ 9m·log 5.
2. **§3.1 contains the double conic as a special case.** It recovers N21 (Petri cokernel R/(a)) and the iteration-28 regression (contact N at a good prime) with (q, f) = (XZ − Y², X⁴ + Z⁴).
3. **The `OneLoopDelta` sign question is unchanged.** The branch head models δ with +6·log det Y. In genus 1, δ(E) = −log(|Δ(τ)|·(Im τ)⁶) − 8·log 2π, which gives −6·log Im τ.
4. **The research branch is red again** at `b30edd7`; its last green commit is `e593f4d`.

---

## 5. To verify before use

- **The weighted canonical-ring presentation over ℤ_p for general (q, f),** and ω ≅ O(1) there (§3.1).
- **The constant c in Ξ_a:** its powers of 2 and the normalization of the Mumford isomorphism (§2.1).
- **The δ_F slopes and the edge-length normalization** in §2.0. This is inherited from the fourth record (§2.2, §5).
- **The archimedean behaviour of the frame X∧Y∧Z** as a → ∞ (zero of order 1 in the displayed complete-intersection frame), checked numerically.

---

## 6. Concrete next steps

1. **Lean.** Formalize N21 steps 2–5: H⁰(C, O(d)) = A_d by comparing the two charts; the Čech H¹ table; ω ≅ O(1) via η_Z = z·η_X; and the Petri map equal to `IterationTwentyOne.weightedPetri`. The branch `codex/double-conic-jacobian-bezout-20261010`, not covered here, appears to start on the transition step.
2. **Paper, then Lean.** The canonical weighted model for general (q, f) over ℤ_p (§3.1). This gives the interior local equation of H_Petri for all of M₃ in odd residue characteristic.
3. **Paper.** The local equation of H_Petri at a nonseparating node: det ν = h with h ≡ unit·ev_{p,q} (mod s), the Δ₀ analogue of `PetriWronskianBoundary`. This is the remaining stratum in §3.3.
4. **Numerical.** On the double-conic family, compute L = log|a| + log‖e_P‖ near 2a² = ±1 and compare with (2/9)ℓ (§2.2).
5. **Faltings branch.** Resolve the `OneLoopDelta` sign against p. 83 and the genus-1 formula.
