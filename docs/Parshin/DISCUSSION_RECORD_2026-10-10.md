# Discussion record, 2026-10-10: repository scan, mechanisms, Deligne-pairing forms, extension to M₃

> **Target correction (see `DISCUSSION_RECORD_2026-10-10_FOURTH_SCAN.md`, §2.1).** Where this file says "BMY(3)", it means target (B): W ≤ 3Δ + C, equivalently H ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C. The repo's Picard theorem, `PicardGeneralMechanism.signed_defect` and `DoubleConicCompensation.target_iff` use target (T): W ≤ 3(Δ + δ_F) + C, equivalently H ≤ 2Δ₀ + 2δ_F + log‖j_ν‖ + C. (B) implies (T) when δ_F is bounded below.

This file records a review conversation held on 2026-10-10. It contains no new Lean code.

**Status of statements.**

- **[repo]** cites a repository module or report. Kernel status is whatever that report says.
- **[lit]** cites the literature. These were checked only through search snippets, not full texts.
- **[derived]** was derived in the discussion. It is not machine-checked and needs verification before use.

**Scan points.**

- `main` and `claude/gifted-allen-66nogn` at `436d668`.
- `codex/parshin-ramification` at `74b657f`.

This branch has since gained 8 commits (`a90fde7` … `cead65c`), including `PicardGeneralMechanism`. Section 7 notes where that work overlaps this record.

**Environment.** No Lean toolchain was available in the scanning session. Kernel results quoted below come from the recorded focused-check logs, not from a fresh build.

---

## 1. Repository state at the scan

### 1.1 Size and gates

- **`main`:** 2,142 Lean files, about 265k lines. `scripts/check_source.py` passes (no `sorry`, `axiom` or `native_decide`), and the 13 Python tests pass.
- **Working Parshin branch (`codex/parshin-ramification` at `74b657f`):** 2,510 Lean files. The source scan passes.

### 1.2 Established with receipts [repo]

- **Finiteness:** `H^q(X,L)` is finite over `𝓞_K`, and `H^q = 0` for q ≥ 2.
- **Class-level DRR algebra in `Pic 𝓞_K`:**
  - determinant classes;
  - conditional Serre duality;
  - horizontal CUBE (`crossB_twistUpUnit_eq_normLine`) and insertion (`lambdaClass_insertion`);
  - GML step 1;
  - MUM-0 (`mum_zero`, `mumford_lambda_n`) and the local node models;
  - Mumford root/generic-section descent from explicit hypotheses;
  - relative RR for horizontally presented lines (`relativeRR_word`, `cube_of_horizontalPresentation`).
- **Archimedean analysis:**
  - closed global ∂̄ with closed range;
  - compact Laplacian resolvent;
  - finite-dimensional H⁰ and weak H¹ with harmonic representatives;
  - a ported compact self-adjoint spectral theorem.
- **Mumford local geometry:** plane residue naturality, surface determinant insertion, tensor unipotence, affine diagonal, conormal frames, smooth plane adjunction.

### 1.3 Open for DRR [repo]

- **Global Mumford:** the inputs to the global isomorphism are not formalized: Eriksson–Freixas's integral power theorem, their comparison with Deligne, Deligne's smooth isomorphism, and the lines realized as lattices.
- **Quadraticity:** GML steps 2–6 → CUBE-class → instantiation of VAR2.
- **Line-level objects:** the line-level λ, Deligne-pairing and ⟨c₂⟩ lines.
- **Canonical Serre duality (S6):** partial.
- **Analysis:** weak-to-smooth regularity, GAGA bijectivity, and the Quillen/zeta normalization.

### 1.4 The 2026-10-09 evening layer on `main` (24 modules, roadmap labels M1–M6)

None of these modules has a status report, focused-check script or receipt. Their content:

- **`ExternalInputs.arithmetic_noether`, `petri_modular_ledger`:** `linarith` over fields that together state the conclusion.
- **`EndToEndCurve`:** the "curve" is a record of numbers with `nonhyperelliptic := True`. Its (N) and (M) are supplied through `EndToEndData` (`hMumSplit`, `hDPdeg`, `hDDdeg`).
- **`PetriChiLedger`:** `chi_finite_discharge` is `rfl`. `ChiProductFormula.realizes` quantifies over arbitrary `SectionDegreeData` and is equivalent to its own conclusion. The product-formula lemmas in `ChiProductFormula.lean` are genuine.
- **`M5GagaRR.CurveRRData`:** Serre duality, the twist step, χ factoring and the normalizations are all fields; `h0` and `h1` are arbitrary functions. `M5GagaOmega.M5GagaDimensionIdentity` changed from `True` to an unproved existential over such data.
- **`ModuliProblem.IsStack`:** ends in `∃ …, True`. `Trivialization` has no base-change compatibility.
- **`MumfordRigidity.MUM_glob_conditional`:** assumes the trivialization `τ_can`, and requires the units of the base ring to be ±1, which fails for most `𝓞_K`.
- **`MumfordCanonical`:** claims to be the canonical MUM-glob. It proves that two generators of a free rank-one module over a ring with units ±1 differ by sign.
- **`DetCohomology.hodgeSystem`:** returns the trivial class over non-Dedekind bases, including `ℤ[a₁..a₆]`.
- **`DelignePairingGeom`:** defines the pairing symbol as `l * m` in `K`; its identification is the hypothesis `hsym`.
- **References:** the code cites `MUMFORD_ROUTE_DECISION.md` and an M1–M6 roadmap. Neither file is in the repository.

---

## 2. Parshin branch map at the scan

- **`codex/parshin-ramification` is the working branch.** It was 57 commits ahead of `main` and 21 behind, with merge base `04a1c63`. It adds 458 Lean files (37k lines, about 1,950 theorems). There are 56 focused-check logs. Each records a successful build, a passed kernel check and only `propext`, `Classical.choice`, `Quot.sound`, about 6,164 declarations in all.
- **15 side branches** (`codex/picard-*-20261009`, `codex/parshin-*-20261009`): each adds 1–3 commits containing a markdown note only. 14 of the 17 notes are archived on the working branch under `docs/Parshin/sources/`, as markdown that is identical or differs only in its title line. Of the remaining three, Kummer-toric and thickness-canonical are archived as PDF or extracted text with near-identical content. The Iteration XL audit note (`parshin-picard-xl-20261009`) overlaps its archived source by only about 60%.
- **`codex/parshin-bmy`:** fully merged into `main`.
- **`codex/parshin-fixed-model-realization`:** one commit, superseded by a later version on `main`.
- **Merging into `main`:** `git merge-tree` reports no conflict, no file is changed on both sides, and no declaration names collide. One semantic duplicate needs resolving: `main`'s `Parshin/StableArithmeticCurve.lean` (`Dthick`, `Rcontracted`) and this branch's `ThicknessErratum/Boundary.lean` (`D_thick`, `R_contracted`) define the same quantities.
- **Index:** `docs/Parshin/README.md` on this branch mentions only iterations 36–37; there is no index of the 2026-10-09 reports.

---

## 3. Research status recorded in the repository

- **Picard family** `C_t : y³ = x⁴ + x + t`, Δ_t = 256t³ − 27: the paper-level result is W − 3(D_th + δ_F) = O(1) (`short_cut_round`). It is not certified end to end.
- **Original Parshin form on the Picard family** (`PARSHIN_SZPIRO_SHADOW`): assume uniform thickness defect and the geometric inputs called P0. Then the coefficients (3, 3/4) hold if and only if `|Δ_min(E_t)| ≪ N(E_t)^6` for `E_t : Y² = X³ − 4tX + 1`. The current literature does not supply this. On the sub-family where Δ_t is sixth-power free (Hooley gives positive density), the radical side holds.
- **Double-conic radical problem**, R_N ≥ cN: open. Proven so far:
  - R_N ≫ log N·log log N/log log log N (Stewart–Yu);
  - R_{2^k} ≥ (log N)²/log 2 (cyclotomic ladder);
  - R_N ≥ 2N log 5 − 2·(Wieferich part) − 4 log N − C (`OrderStrataWieferich.explicit_radical_bound`, unconditional).
- **Negative results** (now regression tests):
  - Fubini–Study / P_N wall: choosing a section separately at each place fails.
  - Good-reduction family `XZ − Y² = p^N W, W² = X⁴ + Z⁴` (iteration 28): Δ_p = 0 while the Petri cokernel is `R/(p^N)`.
  - D.01, the no-quotient-monotone-dimension theorem.
  - D.02: additive length cannot truncate multiplicity.
  - `MetricDependence`: the budget is unbounded with zero cokernel.
  - `thick_not_controlled_by_reduced`.
  - ε superadditivity follows from height-jump theory, and its strict saving along proportional rays is zero.
- **Double-conic C_N:** W/D → 5/13.

---

## 4. Mechanisms extracted from the repository's work

### 4.1 Common skeleton

1. Take one global section s of a metrized line M whose class is known in λ, ⟨ω,ω⟩, Δ.
2. Product formula: deg M = Σ finite ord(s) − Σ log‖s‖_∞.
3. Bound the finite orders by local algebra and the archimedean norms by degeneration asymptotics plus compactness.
4. Convert with Noether, `12h = W + Δ + δ − 4g log 2π`. The absorption criterion requires the witness cost to satisfy E ≤ βW + …, β < 1/12 (`absorb`, `thick_absorption`).

### 4.2 Global sections that bound h_F [repo]

| Mechanism | Modules | Output (conditional on listed inputs) |
|---|---|---|
| Multipoint evaluation determinant | `multipoint_bmy`, Frey, `Ramification` | e ≤ 12E − Δ − δ + c; Frey coefficients 23 → 5 → 2; Belyi version O(gn³) |
| Same-frame Gram plus compactness | K4 pencil, `Atlas`, `ModuliChart`, iterations 12 and 27, `PrymAllRational` | 5/7; 13/18 and 77/225 + ε (Roth); compact chart 1/3; W − 3D < −72 log k + C; W − 3D + 68 log N bounded; W ≤ (7/3)D + C |
| χ₁₈ / Klein | `Horikawa/Results.intrinsic_from_local` | e = Δ₀/3 + 3Δ₁ + (4/3)Hyp + Φ∞, with Φ∞ = 12 log 2π − δ_F − (2/3) log‖χ′₁₈‖ |
| Deligne–Petri three norms | `PicardDelignePetri`, `DeligneThreeNorms` | W − 3(D+δ) = log Q − log P − (log S)/3 − 3δ |
| Elliptic quotients | `Absorption` | ΔE₀ + ΔE₁ + ΔE₂ ≤ 2Δ₀, hence e ≤ Δ₀ − Δ₁ + C (Ciani locus, compact quotient j) |

### 4.3 Finite-place tools [repo]

- **Redundancy and minors:** the order of the full minor ideal is the minimum over minors; Cauchy–Binet det(AA*) = Σ\|det A_I\|²; minimum-lift quotient norm (`Envelope`).
- **Design averaging:** 8·cost ≤ 2Σw, and the product of the 560 determinants is ±disc⁷⁰ (`PrymDesign`).
- **Graph energy:** ε, resistance, Ψ(T), tripod Green.
- **Ramification bookkeeping:** R_p + d_{L,p} = log p (+ wild part); D_th − R_red = Σ(m−1)w; `reduced_acceptance_iff`.
- **Local Petri computations:** cokernel `(R/s)²`; `Ann(Q_section) = Ann(Q_Petri)²·Ann(Q_cot) = (s³)`; trace(g) = τ(f′(root)·g).

### 4.4 Archimedean tools [repo]

- Collar Parseval identity.
- Single node: log‖e‖_Q − log L → −½ log c.
- Separating budget B_∞ = −(4/3)L + (15/7) log L + O(1).
- Compactness transport over complex and p-adic compact parameter sets.

### 4.5 Radical tools [repo]

- radicalLog plus excess decomposition.
- LTE criterion: `q² | 5^N − 1 ⟺ q | N or q² | 5^{q−1} − 1`.
- Zsigmondy and the cyclotomic ladder.
- Stewart–Yu; fixed-S excess ≤ C log N, conditional on Yu.
- Function field: deg rad(256P³ − 27) ≥ 2 deg P + 1 (`SzpiroShadow/FunctionField`).

### 4.6 The two residual quantities [derived from repo statements]

1. **Geometric: Hyp − 2Δ₀.** It is the same quantity in four places:
   - the `HORIKAWA_DEFECT` equivalence;
   - `energy_slack_identity`;
   - `horikawa_danger_iff`, which proves κ − 3δ = (4/3)(H − 2δ₀) from H = 9λ − δ₀ − 3δ₁;
   - `reduced_acceptance_iff`.

   Its finite part is the hyperelliptic contact; its archimedean part is ‖χ₁₈‖ near H₃.
2. **Radical: high contact at moving primes.** Fixed primes are handled (conditionally, via Yu); for moving primes, only the Wieferich part remains open.
   - The Fermat quotient (5^{q−1} − 1)/q equals Buium's p-derivation δ_q(5) up to a unit, so the Wieferich part is the set of q with δ_q(5) ≡ 0 mod q.
   - In the function-field analogue the corresponding term is gcd(G, G′), whose zeros are bounded by degree.
   - In the geometric ledger the conductor enters through the different, f′(root), via R_red + d_L = log rad.

---

## 5. Deligne-pairing forms of the repository results

Inputs [lit]:

- Deligne–RR with Faltings metrics: `deg λ(L) = h + ½⟨L, L − ω⟩`.
- Insertion: `λ(L) ≅ λ(L(−P)) ⊗ P*L`.
- The projection formula and Faltings–Hriljac.
- Faltings' formula: `‖θ‖(P₁+…+P_g − Q) = e^{−δ/8} ‖det ω_k(P_l)‖ / ∏_{k<l} G(P_k,P_l) · ∏_k G(P_k,Q)`.

### 5.1 The quadratic structure of λ generates every ledger [derived]

- `deg λ(ω^n) = h + n(n−1)/2·W` (cf. `mumford_lambda_n`). For n = 2: 12q₂ = 13W + Δ + δ − const.
- `deg λ(ωη) = h + ½V_η`, so 12q_η = W + Δ + δ + 6V_η.
- The four-term identity ⟨ω,ω⟩ = λ₂λ₁⁻²λ₀ is the case L = M = ω of the cross-effect.
- **V_η is explicit.** Normalize η̄ so that η̄² ≅ O(V) isometrically, with V vertical. Then `V_η = ½ ω·V + ¼ V·V`. Write V = Σ aᵢΓᵢ and L_p for the thickness-weighted Laplacian; then `V_η,p = [½ Σ aᵢ(2gᵢ − 2 + valᵢ) − ¼ aᵀ L_p a]·log p`. This vanishes at good primes, including p = 2.

### 5.2 Divisor identity for any section on M̄_g [derived]

Let s_E be an integral metrized section of aλ − Σbᵢδᵢ with divisor E. Write N_E for the finite contact and m_E = −Σ_∞ log‖s_E‖. Assume an arithmetic divisor formula on stable models (the de Jong 9.3 type). Then:

- `a·h = N_E + Σ bᵢΔᵢ − m_E + const`;
- `W = (12/a)(N_E − m_E) + Σ(12/sᵢ − 1)Δᵢ − δ + c`, with sᵢ = a/bᵢ;
- BMY with constant c ⟺ `h_{κ−cδ}(x) ≤ δ_F + (field term) + C`, where κ = 12λ − δ.

Instances:

- **E = H₃** (9λ − δ₀ − 3δ₁): coefficients 1/3 on Δ₀ and 3 on Δ₁, and BMY(3) becomes Hyp ≤ 2Δ₀. This matches the repo.
- **Theta-null product F_g** (weight w_g = 2^{g−2}(2^g+1)), using Teixidor's class: `W = (24/w_g)N_θ + c₀Δ₀ + Σcᵢ Δᵢ − (12/w_g)m − δ + c`, with
  - c₀ = (2^{g−1}−1)/(2^g+1);
  - cᵢ = 12(2^i−1)(2^{g−i}−1)/(2^g+1) − 1.

  At g = 3 this gives 4/3, 1/3, 3 and 2/3, matching the repo.
- **Brill–Noether divisors:** Δ₀-coefficient (g−1)/(g+3).
- **Hyperelliptic locus**, from (8g+4)λ = gξ₀ + Σ2(j+1)(g−j)ξⱼ + Σ4i(g−i)δᵢ and δ₀|_H = ξ₀ + 2Σξⱼ: the coefficients per thickness unit are
  - ξ₀: (g−1)/(2g+1);
  - ξⱼ: 24(j+1)(g−j)/(8g+4) − 2;
  - δᵢ: 48i(g−i)/(8g+4) − 1.

  For g = 2: W = Δ₀/5 + 7Δ₁/5 + archimedean terms. The discriminant section has no interior zeros here; compare Kausz 1999 [lit].
- **No-go [derived].** For g ≥ 3, no finite cover of M̄_g carries a section of aλ − Σbᵢδᵢ (a ≠ 0) whose divisor lies in the boundary. Proof: pushing forward would put λ in the span of the δᵢ, contradicting the Arbarello–Cornalba independence of λ, δ₀, …, δ_{⌊g/2⌋}. The Prym packet line has class 441λ on the interior.

### 5.3 Pencil slope formula [derived]

For a pencil B → M̄_g: `c_B = κ·B / δ·B = 12/s_B − 1`. Checks against the repo:

| Pencil | (λ·B, δ·B) | κ·B / δ·B | Repo value |
|---|---|---|---|
| Lefschetz plane quartics (compact chart) | (3, 27) | 9/27 | 1/3 ✓ |
| K4 integer parameters (6 boundary points at ∞) | (3, 21) | 15/21 | 5/7 ✓ |
| Double conic | (3, 26) | 10/26 | 5/13 ✓ |
| Picard | s_B = 3 | 3 | 3 ✓ |

Proximity term (schematic): `(κ − cδ)·B + (2+ε) max_α [(1+c)k_α − c_α]₊ ≤ 0`. Here α runs over boundary roots, k_α is the multiplicity, c_α is de Jong's δ_F coefficient, and the 2 + ε comes from Roth. The atlas result is the K4 instance.

### 5.4 Covers via the projection formula [derived]

- **Abelian G-covers Y → Z:**
  - `h(Y) = Σ_χ [h(Z) + ½⟨L_χ, L_χ ⊗ ω_Z⟩]`;
  - `W_Y = |G| W_Z + 2⟨ω_Z, f_*R⟩ + ⟨R,R⟩`.

  Both are quadratic in the branch pairings ⟨bᵢ, bⱼ⟩, plus local normalization corrections at collisions and metric corrections. Instances: hyperelliptic, Picard, Ciani, canonical double covers, étale double covers.
- **Isogeny splitting:** use h_F(E) = (log\|Δ_E\| − log‖Δ‖)/12 on each elliptic factor plus ≤ ½ log deg for the isogeny. `Absorption` is the Ciani instance.

### 5.5 Evaluation and Faltings' formula [derived]

- For every non-special D of degree g: `h = Σ h_ω(P) − I_fin(D) + Σ_σ log‖det ω_k(P_l)‖_σ`.
- With Faltings' formula the archimedean term is theta-proximity plus Green terms plus δ/8.
- Taking ΣP − Q = an even κ with θ[κ](0) ≠ 0 gives a theta-null identity.
- **Witness floor (constant to be checked).** Points outside a finite set satisfy h_{ω_a}(P) ≥ ω_a²/(4(g−1)) − ε. So generic witnesses cost at least about (g/(4(g−1)))W − O(Δ), which exceeds the 1/12 absorption threshold.

---

## 6. Which mechanisms extend to all of M₃ (corrected answer)

**First answer, superseded.** It marked rows 3–4 (χ₁₈, Petri) as failing on H₃ and most rows as tied to subloci. That conflated a line bundle with one particular section of it. The lines, their degree formulas and the target inequality exist on all of M̄₃; only certain sections vanish on H₃.

Genus-3 conventions: `12h = W + Δ + δ − 12 log 2π`, dim M₃ = 6, dim H₃ = 5.

1. **Deligne–RR ledgers on every curve, at every prime.** All of 5.1 applies, including H₃ and p = 2, where V_η = 0 at good reduction.
2. **Petri line P = λ₂ ⊗ λ⁻⁴ (class 9λ − δ), defined on all of M̄₃.**
   - `deg P̄ = W − 3h = ¾W − ¼(Δ + δ) + const`.
   - **BMY(3) on all of M₃ ⟺ `deg P̄ ≤ 2Δ − ¼δ + C`.**
   - `deg H̄₆₃ = 49 deg P̄ − 14(Δ + δ) − 3Σ_η V_η + const`, so the Prym ledger and the Petri ledger carry the same W-information on every curve.
3. **Section readings of item 2:**
   - **Off H₃, with det(Petri):** `deg P̄ = Hyp + 2Δ₁ − log‖det μ‖`, so item 2 is equivalent to `Hyp ≤ 2Δ₀ + log‖det μ‖ − ¼δ + C`.
   - **On H₃, with the hyperelliptic discriminant** (28λ = 3ξ₀ + 8ξ₁ + 8δ₁, Δ₀ = Ξ₀ + 2Ξ₁):
     - `W = (2/7)Ξ₀ + (10/7)Ξ₁ + (17/7)Δ₁ + arch`;
     - `deg P̄ = (−Ξ₀ + 16Ξ₁ + 44Δ₁)/28 + arch`.

     Item 2 holds on H₃ apart from the archimedean term.
   - **Single theta-nulls θ[κ]⁸, after adjoining J[2]:** on a smooth genus-3 curve at most one even theta-null vanishes, and exactly one iff the curve is hyperelliptic. So at least 35 identities `4h = N_κ + (boundary order)Δ − m_κ` hold on every curve. At a good prime p only κ_p (the g¹₂ of the reduction) has contact, and ord_p θ[κ_p] = ord_p χ₁₈ = 2Hyp_p. Averaging or minimizing over κ gives nothing new, because h cancels.
4. **Uniform lower bound.** Off H₃: `W ≥ Δ₀/3 + 3Δ₁ − δ − C`, since χ′₁₈ is a cusp form and sup‖χ′₁₈‖ < ∞ on A₃(ℂ). On H₃: the exact identity in item 3.
5. **Evaluation identity:** holds for every curve (5.5).
6. **Δ as counting function:** `Δ(x) = Σ_p (x·δ)_p log p` for every stable curve. With Noether: `W − cΔ = h_{κ−cδ}(x) − δ_F + const`.
7. **Projection formula via the gonal map:**
   - **Hyperelliptic (degree 2, Galois):** the full branch formula on H₃.
   - **Non-hyperelliptic (degree 3, projection from a point, non-Galois):** `W = 3W_{ℙ¹} + 2⟨ω_{ℙ¹}, f_*R⟩ + ⟨R,R⟩` on the normalized model, with deg R = 10. h_F needs λ of the rank-2 Tschirnhausen bundle, which brings in a ⟨c₂⟩ term the repository does not have.

**Does not extend:** the Ciani isogeny splitting, the Picard cyclic structure, the slopes of particular pencils.

**Open on all of M₃:** item 2, `deg P̄ ≤ 2Δ − ¼δ + C`. Off H₃ this is the contact bound for Hyp. On H₃ it holds up to the archimedean term. The explicit test case is the iteration-28 family: compute its global balance (other primes plus the archimedean χ₁₈ term).

**Prym packet across M̄₃ [repo `PRYM_M3`, paper-level].** Surjectivity holds for every smooth curve, including H₃, for all compact-type curves and for one-node curves. Still missing:

- strata with two or more nodes that are not of compact type;
- the integral image at p = 2;
- a lower bound on the degree of the rank-183 kernel, with actual Hodge metrics.

---

## 7. Overlap with commits after the scan

`f2b483d` (`PicardGeneralMechanism`) proves:

- `9λ = I + D` from `12λ = κ + D`, `12λ₂ = 13κ + D` and `I = λ₂ − 4λ`, in any rational module;
- `W − 3(D+δ) = (4/3)(I − 2D) − log Ψ/3 − 3δ + c/3`.

This is the Petri-line statement of 6.2: I is deg P̄, and BMY(3) ⟺ I − 2D ≤ B. The remaining commits concern the completed Picard node and cover algebra. They were not reviewed here.

---

## 8. Corrections made during the discussion

1. The first M₃ table mixed up a line bundle and one of its sections. Section 6 replaces it.
2. **Hyperelliptic coefficients.** The ξⱼ coefficient is `24(j+1)(g−j)/(8g+4) − 2`, not `− 1`, because a ξⱼ degeneration has two δ₀ nodes. For g = 3 the Ξ₁ coefficient is 10/7, not 17/7.
3. Pigeonhole or averaging over the 36 theta characteristics yields no bound, because h cancels.
4. Statements comparing the difficulty of open problems were removed at the user's request. This record states only content, status and gaps.

---

## 9. To verify before use

- Teixidor's θ_null coefficients for i ≥ 2. The g = 3 case agrees with H₃.
- Signs, constants and vertical corrections in Faltings' formula and its arithmetic version.
- Zhang's essential-minimum constant, and the ω versus ω_a correction (bounded by C·Δ via `EpsilonUpper`).
- The hyperelliptic coefficients against Kausz's semistable discriminant orders.
- The normalization of V_η (choice of extension of η, π*-twists, metric scaling).
- The arithmetic divisor formula, the analogue of de Jong 9.3, for θ_null and Brill–Noether sections.
- Integrality and primitivity of θ[κ]⁸ at p = 2.
- Prym multiplication surjectivity on strata with two or more nodes that are not of compact type.

---

## 10. Concrete next steps

1. Metrize `main`'s class-level cube and insertion layer (Faltings metric). Then prove the Parshin ledgers (12q₂, 12q_η, H₆₃) as theorems instead of taking them as hypotheses.
2. Formalize the V_η graph formula from 5.1.
3. Prove 5.2 as one Lean theorem in (a, bᵢ). Instantiate it with H₃ (recovering `horikawa_defect`), θ_null and Brill–Noether.
4. Prove the pencil slope formula with the four checks in 5.3.
5. Write the cyclic-cover formula for ℙ¹ and reconcile it with the Picard local modules.
6. Compute the global balance of the iteration-28 family.
7. Resolve the `Dthick` / `D_thick` duplication before merging into `main`. Add a README index for the 2026-10-09 and 2026-10-10 reports.

---

## References

- I. Kausz, A discriminant and an upper bound for ω² for hyperelliptic arithmetic surfaces, Compositio Math. 115 (1999). https://www.cambridge.org/core/journals/compositio-mathematica/article/discriminant-and-an-upper-bound-for-w2-for-hyperelliptic-arithmetic-surfaces/09FD9ED09D419B1562A733AE76E809B2
- M. Teixidor i Bigas, The divisor of curves with a vanishing theta-null, Compositio Math. 66 (1988). https://numdam.org/item/CM_1988__66_1_15_0/
- R. de Jong, Arakelov invariants of Riemann surfaces (statement of Faltings' formula). https://arxiv.org/abs/math/0312357
- R. de Jong, On the height of Gross–Schoen cycles in genus three. https://arxiv.org/abs/1711.02990
- R. Wilms, New explicit formulas for Faltings' delta-invariant. https://arxiv.org/abs/1605.00847
- S.-W. Zhang, Gross–Schoen cycles and dualising sheaves. https://arxiv.org/abs/0812.0371
- D. Eriksson, G. Freixas i Montplet, The Deligne–Riemann–Roch isomorphism. https://arxiv.org/abs/2509.05077
- L. Moret-Bailly, Hauteurs et classes de Chern sur les surfaces arithmétiques, Astérisque 183 (1990). https://www.numdam.org/item/AST_1990__183__37_0
- A. Moriwaki, Inequality of Bogomolov–Gieseker type on arithmetic surfaces. https://arxiv.org/abs/alg-geom/9305005
- T. Dupuy, D. Zureick-Brown, Deligne–Illusie classes as arithmetic Kodaira–Spencer classes. https://jtnb.centre-mersenne.org/item/JTNB_2019__31_2_371_0
- H. Pasten, Shimura curves and the abc conjecture. https://arxiv.org/abs/1705.09251 ; Improved bounds for Szpiro's conjecture. https://arxiv.org/abs/2609.17390
