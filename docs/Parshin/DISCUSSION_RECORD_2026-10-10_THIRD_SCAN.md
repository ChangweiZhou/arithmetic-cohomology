# Scan record, 2026-10-10 (third pass): new commits, three-step exercise

> **Target correction (see `DISCUSSION_RECORD_2026-10-10_FOURTH_SCAN.md`, §2.1).** Where this file says "BMY(3)", it means target (B): W ≤ 3Δ + C, equivalently H ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C. The repo's Picard theorem, `PicardGeneralMechanism.signed_defect` and `DoubleConicCompensation.target_iff` use target (T): W ≤ 3(Δ + δ_F) + C, equivalently H ≤ 2Δ₀ + 2δ_F + log‖j_ν‖ + C. (B) implies (T) when δ_F is bounded below.

This record follows `DISCUSSION_RECORD_2026-10-10_NEW_COMMITS.md` (`bbc2402`) and `SCAN_SUMMARY_2026-10-10.md` (`8f7dde2`). It covers the commits after those, in three steps:

1. mechanisms;
2. Deligne-pairing forms;
3. extension to all of M₃.

No Lean code is added.

**Corrected after review** (see §7): the Picard route has four closure gates, A, B, D and Metric; this record first omitted gate D. Node normality has two paper proofs, and the ℤ/n grading proof of 9 Oct is the earlier one.

**Status tags:**

- **[repo]** cites a module with a focused-check log: build OK, kernel pass, axioms `propext`, `Classical.choice`, `Quot.sound` only.
- **[note]** is a paper-level note on a side branch.
- **[unaudited]** is Lean on a branch with no check log in the repo.
- **[derived]** was derived for this record and is not machine-checked. The identities marked [derived] that are pure algebra were checked symbolically (SymPy) for this record.

**Conventions** (as in the earlier records):

- h = h_F, W = ⟨ω̄,ω̄⟩, Δ = Δ₀ + Δ₁, δ = δ_F.
- Noether in genus 3: 12h = W + Δ + δ − 12 log 2π.
- P = λ₂ ⊗ λ⁻⁴ = K ⊗ λ⁻³ with K = ⟨ω,ω⟩; j_ν is the Petri section of P.
- I = div(j_ν), H := H_Petri = I − 2D₁, [H] = 9λ − δ₀ − 3δ₁.
- BMY(3) ⇔ deg P̄ ≤ 2Δ − ¼δ + C.

---

## 0. What was scanned

| Location | Commits | Content | Check status |
|---|---|---|---|
| `codex/parshin-ramification` | `5d950be` | `PetriBoundaryGeneralization`: the second record's [derived] items as conditional Lean | [repo] 8 declarations, 3198 jobs |
| same | `a7f8a7c` | `PetriContactNormalForm`: Schur division, preparation, contact arcs, cokernels; contact note archived under `sources/` | [repo] 60 declarations, 3190 jobs |
| same | `a3f0731` | `ArithmeticWeierstrassContact`: F_r = x(x−1)(x−2)(x−3)(x−4) + r² over ℤ₅ | [repo] 75 declarations, 3176 jobs |
| same | `52e3ae7`, `d3b0ea4` | refresh of a check log; merge | — |
| `codex/petri-arithmetic-jet-20261010` | `3168ea3` | Note: genus-2 jet line, truncated contact, the curves M_m over ℚ | [note]; not on the trunk |
| `research/picard-serre-node-and-direct-degree-20261010` | `644e948`, `51d8675` | Note: Serre normality of the node (a second proof; the grading proof is from 9 Oct), completed integral closure, re-derivation of the 9 Oct Picard rescaling | [note]; not on the trunk |
| `main` | `e2e834b`, `3d33ba1`, `4ef448b`, `e19c784` | Heat counting, spectral gap, two-term heat expansion, spectral zeta continuation | receipts in `docs/verification/`; standard axioms |
| `muse-branch` | `accf731`…`984b165` (8) | Wentworth constants, Mumford 2-torsion, DRR isometry assembly, `ArithmeticSurface`, `MetricDefectBridge` | no receipts; tip not on `main` |
| `claude/drr-gap-attack-20261010` | `c91d1be`…`5fa5519` | Constant ledger, gap map, zeta wiring, zeta scaling law | [unaudited]; the commit message of `928461a` says its build had not finished |

---

## 1. Step 1: mechanisms

Labels continue from N1–N6 of the second record.

### N7. Boundary class restriction and ledger [repo, conditional] (`PetriBoundaryGeneralization`)

- **`separating_boundary_restriction`.** For any ℚ-linear pullback map, pullback(9λ − δ₀ − 3δ₁) = 3ψ_P − λ_M − δ₁^M. The inputs are named premises:
  - λ ↦ λ_M + λ_E;
  - δ₀ ↦ δ₀^M + δ₀^E;
  - δ₁ ↦ −ψ_P − ψ_Q + δ₁^M;
  - 10λ_M = δ₀^M + 2δ₁^M;
  - 12λ_E = δ₀^E;
  - ψ_Q = λ_E.
- **`residual_class_from_grr`.** From the two GRR relations and petri = λ₂ − 4λ: petri − 2δ₁ = 9λ − δ₀ − 3δ₁.
- **`boundary_packet_order`.** ord det(packet) = 2·ord s + ord Wr(b,c), given:
  - det O and a₀ are units;
  - s and Wr are nonzerodivisors.

  `petri_line_order_of_packet` transfers this to a line coefficient j through a named equality j = det(packet).
- **`petri_self_intersection`.** W = (4/3)H + D₀/3 + 3D₁ + δ/3 − (4/3)log j − c/3.
- **`norm_comparison_of_degree_formulas`.** log j = ½·log χ + δ + (3/4)(c_P − c_χ), from two supplied formulas.
- **Small identities.** `finite_excess_consistency`: I − 2D = H − 2D₀. `direct_degree_iff`: the direct-section and signed-excess ledgers are equivalent.

### N8. Contact normal form [repo] (`PetriContactNormalForm`)

- **`petri_schur_factorization`.** For a 4+2 block matrix [O B; C D] with O invertible, suppose every entry of D − C·O⁻¹·B vanishes in R/(s). Then D − C·O⁻¹·B = s·L and det = det(O)·s²·det(L).
- **`residual_graph_normal_form`.** Over a complete local ring A, let h ∈ A[[w]] have coeff₀ h in the maximal ideal and coeff₁ h a unit. Then h = u·(w − φ), with u a unit and φ in the maximal ideal.
- **`graph_center_mem`.** If coeff₀ h ∈ I for an ideal I, then φ ∈ I.
- **Contact arcs.** For the substitution s ↦ πⁿ, τ ↦ a·πᵐ, zᵢ ↦ 0 into k[[π]], the section u·s²·τ has exact order 2n + m. The cokernel of diag(I₄, s, s·τ) has length 2n + m.
- **Still open:** the stable genus-3 family, and transport of this form to the geometric Petri map.

### N9. Genus-2 Wronskian line and the curves M_m ([repo] for the local algebra, [note] for the geometry)

- **Line** [note]. For a smooth pointed genus-2 family (M/S, P), the first-jet evaluation H⁰(ω) → P*J¹(ω) has determinant Wr_{M,P} ∈ (P*ω)^{⊗3} ⊗ λ⁻¹. Its class on M_{2,1} is 3ψ − λ.
- **Hyperelliptic model** [note]. In odd residue characteristic, Wr = (dx)³/y². At a branch point x = a + u², y = u·g(u), the coefficient is 8u/g², so the zero is simple. The trunk has the same statement in `branchWronskian_order_one`.
- **The curves** M_m: y² = F₀(x) + 5²ᵐ with P_m = (0, 5ᵐ). Proved in Lean [repo]:
  - F′(0) = 24 and F″(0) = −100;
  - the reduction mod 5 is X⁵ − X, which is separable;
  - the jet matrix has det 5ᵐ/1728;
  - the cokernel is ℤ₅/(5ᵐ), of length m.
- **Archimedean side** [note]. Under x = Q^{2/5}X, y = QY with Q = 5ᵐ, the curves tend to Y² = X⁵ + 1 with marked point (0, 1), which is not a Weierstrass point. So ‖Wr‖_∞ stays bounded above and below.

### N10. Truncated contact [note]

Suppose (s, h) = (s, w) as ideals near a point of Δ₁. Then on any DVR arc with v(s) = n:

  **min(v(h), n) = min(v(w), n).**

So v(h) = v(w) when v(w) < n. When v(w) ≥ n, only v(h) ≥ n follows.

### N11. Normal node, completed closure, thickness base change [note]

- **Normality of the thick node: two paper proofs.**
  - **Grading proof (9 Oct, already on the trunk).** `PICARD_AB_CYCLIC_INVARIANT_NORMALIZATION_2026-10-09.md`, step A2. R[[U,V]]/(UV − πⁿ) is the degree-0 part of the regular ring R[[a,b]]/(ab − π) under the ℤ/n grading deg a = 1, deg b = −1, with U = aⁿ and V = bⁿ. No roots of unity are needed, and p may divide n.
  - **Serre proof (Prop. 1 of the 10 Oct note).** For any DVR R and s = unit·πⁿ, the ring R[[U,V]]/(UV − s) is:
    - a normal local domain, by Serre's criterion R₁ + S₂;
    - flat over R;
    - regular exactly when n = 1.

  `IsIntegrallyClosed (SeriesNode s)` is still open in Lean. The domain property is [repo] (`completed_node_domain_complete_local_pid`). For the grading route, the checked lemma `PicardInvariantNormalization.GradedNormality.zeroSubring_normal` applies once the thickness-n grading and the identification of its degree-0 part are constructed.
- **Prop. 2.** At a tame Picard collision with p ≥ 5, the node ring above is the integral closure of R[[z,q]]/(zq − s³)[y]/(y³ − z²C).
- **Base change.** (1/[L:ℚ])·Σ_{P|p} n_P·log N(P) = (k_p/6)·log p, where k_p = v_p(Δ_t). This is independent of L.

### N12. Picard direct section and rescaling ([note] of 9 Oct; Lean pieces [repo] in `e48a1cb`)

This is the route of `PICARD_DIRECT_DELIGNE_SECTION_2026-10-09.md`, with Lean in `e48a1cb` (`PicardDirectDeligneSection`: `TensorCube`, `Naturality`, `LocalOrder`, `LocalRealization`, `CompactMetric`). It is not new in this scan; the 10 Oct note re-derives the rescaling identity.

The pencil is C_t: y³ = x⁴ + x + t, with Disc = Δ_t = 256t³ − 27; t ≥ 1 and 3 ∤ t.

- **Coprimality.** Δ_t is prime to 6, so D_th = (1/6)·log Δ_t comes from primes p ≥ 5 only.
- **Rescaling.** x = t^{1/4}X and y = t^{1/3}Y give Y³ = X⁴ + εX + 1 with ε = t^{−3/4}.
  - The Hodge forms scale by t^{−5/12}, t^{−1/6}, t^{−1/12}, so Ω_t = t^{−2/3}·Ω_ε.
  - Hence Δ_t²Ω_t⁹ = (256 − 27ε⁴)²·Ω_ε⁹ has no leftover power of t.
- **Sections.** Σ_t = 3⁻¹⁸Δ_t²Ω_t⁹ ∈ λ⁹ and Ψ_t = j_ν^{⊗3}(Σ_t) ∈ K³.
  - At a node of thickness n: ord Σ = 3n and ord Ψ = 9n.
  - At other places both orders are 0.
- **Four closure gates** (as listed in the 9 Oct note and in the report for `e48a1cb`):

  | Gate | Content | Status |
  |---|---|---|
  | A | Stable model: proper flat normalization; completed node R[[U,V]]/(UV − s); genus 2 + genus 1 with one separating node | paper proof done (grading proof, N11); Lean scheme layer open |
  | B | Relative dualizing sheaf; Hodge and bicanonical bases; geometric Petri matrix diag(1,1,1,1,s,s) | paper; Lean open |
  | D | Deligne pairing on the actual model: K = ⟨ω,ω⟩ ≅ λ₂ ⊗ λ⁻¹, giving j_ν : λ³ → K | external theorem (Dolce 2022); not instantiated in the repo |
  | Metric | Adelic metric on K; the rescaled Ψ has no extra power of t; continuity on ε ∈ [0,1] | compactness step [repo] (`CompactMetric`), given a continuous positive norm |

- **Result** (conditional on gates A, B, D and Metric): 3W = 9D_th − log‖Ψ_t‖ + c, and W − 3(D_th + δ_F) is bounded for t ≥ 1.
- **What `e48a1cb` proves in Lean.**
  - Ψ = (j ⊗ j ⊗ j)(Σ) is an element of the tensor cube. Its local coefficient is v³·u·s⁹, for every element of the tensor product.
  - Its order is 9·Ring.ord(s); after normalizing over places, the finite degree is 9D.
  - Given a positive continuous norm on the compact family, the defect has a uniform bound and a finite limit.
  - The composite norm (P·e^{−B})³·S reproduces the same defect profile. This checks the sign of B. It does not identify the composite with the intrinsic norm.
  - Ring.ord = DVR valuation, which this commit left open, is now `LooseEnds.ord_eq_addVal` (on the trunk; no check log).

### N13. Spectral zeta of the constructed Laplacian (`main` [repo]; `ZetaScalingLaw` [unaudited])

- **Heat expansion.** The heat trace is (Area/π)·t⁻¹ + (constant) + O(√t).
- **Zeta function.** ζ is defined as Σ μ^{−s} for Re s > 1 and continued meromorphically. It is regular at 0, with residue Area/π at s = 1.
- **Value at 0:**

  ζ(0) = −(1/24π)·Σᵢ∫ρᵢ·Δ log Aᵢ − (1/8π)·Σᵢ∫ρᵢ·Δ log Hᵢ − #(zero modes).

  Here Δ is the flat chart Laplacian, Aᵢ is the area weight and Hᵢ is the line-metric weight.
- **Scaling law** (`5fa5519`). Scaling every eigenvalue by c multiplies ζ(s) by c^{−s}.

### N14. Constant ledger [unaudited] (`claude/drr-gap-attack`)

These are checks of the Wentworth relations as quoted on the branch:

- **Prop. 3.3.** With the factor 4π(g+1) it is inconsistent with c₁ = −8·log 2π. With 4(g+1) it is consistent and gives a₀ = 24ζ′(−1) − 1 + 2·log 2 + 2·log 2π.
- **Remark 1.5.** Its a₀ = c₀ − c₁ would force ζ′(−1) = (1 − 2·log 2)/24.
- **Addendum (9).** It has the wrong sign on the λ exponent.
- **Closed form.** κ_{g,2} = (2π)^{4−2g}·e^{(1−g)c₀/2}.

---

## 2. Step 2: Deligne-pairing forms

### 2.1 BMY(3) written with H_Petri: Δ₁ drops out [derived from N7]

Substitute the [repo] formula W = (4/3)H + D₀/3 + 3D₁ + δ/3 − (4/3)log‖j_ν‖ + c into W ≤ 3Δ + C, which is equivalent to deg P̄ ≤ 2Δ − ¼δ + C. This gives

  **BMY(3) ⇔ H_fin ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C**   (for x not inside H₃).

Here H_fin = Σ_p e_p·log N p is the finite contact with H_Petri. Δ₁ has coefficient 0. Per prime, the contribution to H_fin and the allowance on the right are:

| Reduction type at p | Contribution to H_fin | Allowance on the right side |
|---|---|---|
| smooth reduction | contact of the reduction with H₃ (hyperelliptic reduction) | 0 |
| separating node of thickness n | e_p, with min(e_p, n) = min(w_p, n) (N10) | 0 |
| nonseparating node of thickness n | e_p (see §3.2) | 2n |

### 2.2 The λ⁹-section Ξ and the formula for 9h [derived]

**Definition.**

- K ≅ λ₂ ⊗ λ⁻¹ is gate D of N12 (the Deligne pairing via determinants of cohomology, plus relative duality). It is an external theorem and is not instantiated in the repo. Together with the Mumford isomorphism λ₂ ≅ λ¹³ ⊗ O(−Δ) it gives K ≅ λ¹² ⊗ O(−Δ).
- Hence P ≅ λ⁹ ⊗ O(−Δ).
- Set **Ξ := j_ν ⊗ 1_Δ ∈ H⁰(M̄₃, λ⁹)**.

**Inputs.** Ξ, its divisor and the two formulas below need gate D and the Mumford isomorphism. Neither is in the repo. The N7 formula also uses gate D, through its premise P = W − 3h.

**Divisor.** div Ξ = I + Δ = H + Δ₀ + 3Δ₁. This is the line-level form of `residual_class_from_grr` / `grr_class_relation`: those prove only the class 9λ = I + D. Ξ is a section that realizes it.

**Eliminating W instead of h.** Do this in the N7 formula using Noether (checked symbolically):

  **9h_F = H + Δ₀ + 3Δ₁ + δ_F − log‖j_ν‖ + c.**

**Comparison with Ξ.** Computing deg λ̄⁹ = 9h from Ξ directly gives 9h = (H + Δ₀ + 3Δ₁)_fin − log‖Ξ‖. Comparing the two:

  **log‖Ξ‖ = log‖j_ν‖ − δ_F + c.**

The δ_F term comes from the norm of 1_Δ in K ≅ λ¹²(−Δ).

### 2.3 N12 is the Picard case of 2.2 [derived]

**Every Picard node is separating, and its attachment point is not a Weierstrass point.**

- At a tame double-root collision, the cubic cover of the bubble is branched over 3 points, so it has genus 1. The other component is branched over 4 points, so it has genus 2.
- They meet in one point, over the totally ramified collision point. So the node is separating, and D_th = Δ₁ while Δ₀ = 0.
- The μ₃-generator σ fixes the attachment point P on the genus-2 component M. σ commutes with the hyperelliptic involution ι, so it induces σ̄ of order 3 on M/ι = ℙ¹, which has exactly 2 fixed points (p ≥ 5).
- The 6 branch points form a σ̄-stable set. Removing 1 or 2 fixed points would leave 5 or 4 points, which are not unions of 3-orbits. So 6 = 3 + 3, and no branch point is fixed.
- Hence P is never a Weierstrass point. So w_p = 0, e_p = 0, and the node contributes 0 to H. This is the reason for the Smith form diag(1,1,1,1,s,s), i.e. I = 2D, on the Picard locus.

**Consequences on the pencil** (conditional on gates A, B, D and Metric of N12; H = Δ₀ = 0, δ_F bounded, ‖Σ_t‖ bounded above and below):

- **Height:** h_F(C_t) = (1/3)·D_th − (1/9)·log‖Σ_t‖ = **(1/18)·log(256t³ − 27) + O(1)**.
- **Self-intersection:** W(C_t) = 3·D_th + O(1) = **½·log(256t³ − 27) + O(1)**.
- **Noether check:** 12·(D/3) = 3D + D. Both sides agree.
- **The N12 formula and the N7 formula agree on the pencil.** Substituting log‖Σ‖ = 3D_th − 9h into (1/3)log‖Ψ‖ = log‖j_ν‖ + (1/3)log‖Σ‖ turns 3W = 9D_th − log‖Ψ‖ + c into W = 3D_th + δ/3 − (4/3)log‖j_ν‖ + c (Noether used to eliminate h). This is the N7 formula with H = Δ₀ = 0.

**Σ_t is a constant multiple of Ξ_t over ℂ** [derived; Ξ needs gate D and the Mumford isomorphism].

- Over the compactified pencil base, after the base change that makes t = ∞ smooth, both are sections of λ⁹ with divisor 3n at each collision and nothing else:
  - Σ has no zero at ∞ by the rescaling identity;
  - Ξ has no zero at ∞ because Y³ = X⁴ + 1 is smooth and not hyperelliptic.
- So their ratio is a constant.
- Consequence: the second record's predicted relation log‖j_ν‖ = ½·log‖χ′₁₈‖ + δ_F + const is equivalent to ‖Ξ‖² = const·‖χ₁₈‖, i.e. Ξ² = const·χ₁₈ as sections of λ¹⁸.
- On the pencil this becomes ‖Σ_t‖² = const·‖χ₁₈(C_t)‖. This can be checked numerically from period matrices.

### 2.4 N8 gives N10: the local equation of H near Δ₁ [derived]

Let w be the attachment-point coordinate (moving P on M), and let A be the complete local ring of the other versal coordinates, s among them.

- By N9 and the second record, h ≡ a·Wr (mod s), and Wr has a simple zero in the w-direction at a Weierstrass point (`branchWronskian_order_one`). Choose w so that Wr = unit·w on Δ₁. Then coeff₀ h ∈ (s) ⊂ m_A and coeff₁ h is a unit.
- `residual_graph_normal_form` then gives h = u·(w − φ).
- `graph_center_mem` with I = (s) gives φ ∈ (s).

On an arc with v(s) = n:

  (H·x)_p = v_p(w − φ),  (Δ₁·x)_p = v_p(s) = n_p,  and v_p(φ) ≥ n_p.

The ultrametric inequality then gives min(e_p, n_p) = min(v_p(w), n_p). This is N10. It follows from the two [repo] lemmas plus the identification h ≡ a·Wr mod s, which is still a [note]. The same equation shows that H is smooth and transverse to Δ₁ at every Weierstrass attachment where M and E are smooth and the residue characteristic is odd.

### 2.5 N9 as a Deligne pairing [derived]

**The line.**

- P*ω = ⟨ω, O(P)⟩, and by adjunction ⟨O(P), O(P)⟩ = −⟨ω, O(P)⟩.
- So Wr ∈ ⟨ω, O(P)⟩^{⊗3} ⊗ λ⁻¹ = ⟨O(P), O(P)⟩^{⊗(−3)} ⊗ λ⁻¹.
- DRR check: deg λ(ω) − deg λ(ω(−2P)) = −½⟨ω − 2P, −2P⟩ = 3⟨ω, P⟩. This is deg det P*J¹(ω), as the exact sequence requires.

**Degree identity:**

  3·(ω̄·P̄) − h_F(M) = Σ_v ord_v(Wr)·log N v − Σ_σ log‖Wr‖_σ + (corrections at bad places).

**For M_m:**

- **At 5:** ord_5 Wr = m.
- **At ℓ ∤ 2·5·Disc_m:** ord_ℓ Wr = 0. Using x as the parameter there, Wr = 5^{−2m}·(dx)³, a unit. This includes ℓ = 3, because Disc_m ≡ 1 mod 3.
- **Consistency of the two parameters:** dx = (2·5ᵐ/24)·dy turns 5^{−2m}(dx)³ into (5ᵐ/1728)(dy)³.
- **Archimedean:** log‖Wr‖_∞ stays bounded.

So:

  **3·(ω̄·P̄_m) − h_F(M_m) = m·log 5 + O(1) + (terms at 2 and at ℓ | 3125t⁴ − 47500t² + 82944, t = 5²ᵐ).**

The signs of the bad-place terms are not determined here.

### 2.6 N11 in pairing terms [derived reading]

- **No resolution needed for K.** The stable model is normal at every node (N11, either proof). So K = ⟨ω,ω⟩ can be formed on the stable model itself, and gate D (K ≅ λ₂λ⁻¹) can be instantiated there.
- **W is the ordinary self-intersection.** The minimal resolution of an A_{n−1} point is crepant (ω_reg = π*ω), so W on the regular model equals ⟨ω,ω⟩ on the stable model, not Zhang's admissible version.
- **Base change.** The N11 formula is the boundary part of the base-change invariance of the normalized degree of a Deligne pairing.

### 2.7 N13 and Deligne–Riemann–Roch [derived]

**Gauss–Bonnet and Chern–Weil.** With K_curv = −Δ log A/(2A), ∫Δ log A = −8π(1−g). With c₁ = −(1/4π)·Δ log H, ∫Δ log H = −4π·deg L. Hence

  **ζ(0) = (1−g)/3 + deg L/2 − h⁰(L).**

For L trivial this is χ/6 − 1, the standard value. The factor π instead of 4π in the residue only reflects a ¼ normalization of the Laplacian; it does not change ζ(0).

**Constant scaling of the area form** (A ↦ c·A):

- Δ ↦ Δ/c, so det′Δ ↦ c^{−ζ(0)}·det′Δ (scaling law).
- The L² norm on det H⁰ gains c^{h⁰/2}; the norm on H¹ is unchanged.
- With ‖·‖_Q = ‖·‖_{L²}·(det′Δ)^{−1/2}, the Quillen norm gains c^{(h⁰ + ζ(0))/2} = c^{(1−g)/6 + deg L/4}. This is independent of h⁰.
- On the other side of DRR, 12λ_Q(L) = 6⟨L, L−ω⟩ + ⟨ω,ω⟩ + const. The metric on ω changes by Ō(a) with a = ½·log c, so the right side changes by a·(4g − 4 − 6·deg L).
- The left side changes by −12·((1−g)/6 + deg L/4)·log c, which is the same amount (checked symbolically).

So `main`'s ζ(0) constant, once Gauss–Bonnet and Chern–Weil are applied, is exactly the one that keeps DRR invariant under constant scaling. Neither Gauss–Bonnet nor Chern–Weil for the chart data is on `main`.

### 2.8 N14 enters only the constants [derived reading]

N14 changes no coefficient in §2.1–2.3. It enters only through:

- the Noether constant −12·log 2π (= −4g·log 2π at g = 3);
- the constants c in §2.2;
- the constant in log‖j_ν‖ = ½·log‖χ′₁₈‖ + δ_F + const.

At g = 3 the ledger's closed form gives κ_{3,2} = (2π)⁻²·e^{−c₀}, using the corrected relations as quoted.

---

## 3. Step 3: which new pieces extend to all of M₃

### 3.1 Table

| Piece | Holds on | All of M₃? |
|---|---|---|
| N7 class restriction to Δ₁ | any linear pullback; the inputs hold on M̄_{2,1} × M̄_{1,1} | all of Δ₁ (class level) |
| N7 packet order 2·ord s + ord Wr | separating nodes with invertible ordinary block | all of Δ₁, after the geometric transfer |
| N7 W formula; §2.1 BMY H-form; §2.2 formula for 9h | every x not inside H₃ | yes, as identities; on H₃ use the hyperelliptic discriminant |
| Gate D: K ≅ λ₂ ⊗ λ⁻¹ on an actual stable model | every stable family | yes; it is the input shared by the Picard route and §2.2 (not instantiated) |
| Ξ = j_ν ⊗ 1_Δ, div Ξ = H + Δ₀ + 3Δ₁ | M̄₃, given gate D and the Mumford isomorphism | yes, once those two are available |
| N8 Schur factorization | any 4+2 block with O invertible | every point of Δ₁ |
| N8 preparation; §2.4 transversality | Weierstrass attachments with M, E smooth, odd residue characteristic | the open part of Δ₁ ∩ H; not the deeper strata (M singular); not characteristic 2 |
| N8 contact arcs | formal arcs at Weierstrass attachments | local statement only |
| N10 truncated contact | arcs through the open part of Δ₁ | the open part of Δ₁ |
| N9 jet line, class 3ψ − λ, Wr = (dx)³/y² | all of M_{2,1} in odd residue characteristic | covers the genus-2 side of every point of the open part of Δ₁ |
| N9 curves M_m | one family over ℚ | no; it enters M̄₃ only through a smoothing of M_m ∪_{P_m} E, which is not constructed |
| N11 normality of the node (grading or Serre proof) | every node R[[U,V]]/(UV − πⁿ) | yes: every node of every stable model |
| N11 crepancy, base-change invariance | every stable model | yes |
| N11 Prop. 2 | cyclic triple covers at tame collisions | no: Picard locus only |
| §2.3 "attachment not Weierstrass" | separating nodes whose genus-2 side has an order-3 automorphism fixing P | no: μ₃-equivariant locus |
| N12 direct section, rescaling, height formula, Σ ∝ Ξ | Picard pencil, given gates A, B, D and Metric | no; its M₃ form is §2.2 |
| N13 ζ, scaling, DRR check | every compact Riemann surface and line bundle | yes (archimedean, every fibre) |
| N14 constants | universal in g | yes |

### 3.2 Restriction of H to the nonseparating boundary [derived]

Pull back along ξ₀ : M_{2,2} → Δ₀ (interior, M smooth of genus 2). The pullback formulas are:

- ξ₀*λ = λ_M;
- ξ₀*δ₀ = −ψ₁ − ψ₂ (normal bundle T_p ⊗ T_q);
- ξ₀*δ₁ = 0.

Since λ = 0 in Pic(M₂) ⊗ ℚ, this gives

  [H]|_{Δ₀°} = 9λ_M + ψ₁ + ψ₂ ≡ ψ₁ + ψ₂.

**Geometric side.** On C = M/(p ∼ q), H⁰(ω_C) = H⁰(K_M) ⊕ ⟨η₀⟩. When q = ι(p), K_M(p + q) = 2·g¹₂, so the canonical image is a conic and the Petri map fails. Otherwise the Petri map is an isomorphism (`quartic_no_quadratic` at the generic point). So H ∩ Δ₀° = D_conj := {q = ι(p)}.

**Evaluation determinant.** The map ev_{p,q} : H⁰(K_M) → K_M|_p ⊕ K_M|_q degenerates exactly on D_conj, and has class ψ₁ + ψ₂ − λ ≡ ψ₁ + ψ₂. This matches the restriction.

**Pairing form** (the Δ₀ analog of §2.5):

  (ω̄·p̄) + (ω̄·q̄) − h_F(M) = Σ_v ord_v(ev_{p,q})·log N v − Σ_σ log‖ev_{p,q}‖_σ + corrections.

**Caveat.** On the interior λ ≡ 0, so this check does not fix the multiplicity of H along D_conj. That needs the boundary of M̄_{2,2}.

**Where H meets each stratum** (the finite side of §2.1):

| Stratum | H meets it along | Local equation |
|---|---|---|
| interior | H₃ | — |
| open part of Δ₁ | Weierstrass attachments | w − φ with φ ∈ (s) (§2.4) |
| open part of Δ₀ | conjugate attachments q = ι(p) | not yet derived; the analog of N8 and N10 is open |

The open inequality is unchanged: H_fin ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C.

---

## 4. Consistency notes

1. **N12 and the N7 formula agree on the Picard pencil** (§2.3): both reduce to W = 3D_th + δ/3 − (4/3)log‖j_ν‖ + c.
2. **N10 follows from N8:** `residual_graph_normal_form` + `graph_center_mem` (I = (s)) + the ultrametric inequality (§2.4).
3. **I = 2D on the Picard locus** follows from §2.3 (a σ-fixed point is never a Weierstrass point), with no Picard-specific Smith-form computation.
4. **Two-parameter check for M_m:** 5^{−2m}(dx)³ = (5ᵐ/1728)(dy)³ at P_m, consistent with the [repo] determinant 5ᵐ/1728.
5. **The gap map is out of date.** `docs/DRR/GAP_MAP_2026-10-10.md` (drr-gap-attack) still lists heat asymptotics and zeta continuation as not done. `main` now has both (`4ef448b`, `e19c784`).
6. **Unchanged:** the duplicate `completedBaseMap_injective` (LooseEnds and trunk) is still present.

---

## 5. To verify before use

- **Gate D.** K ≅ λ₂ ⊗ λ⁻¹ on an actual stable model. §2.2, §2.3, the N7 premise P = W − 3h and the Picard result (N12) all depend on it.
- **h ≡ a·Wr (mod s) at the geometric level.** §2.4 depends on it; it is still [note].
- **The divisor of Ξ.** That div Ξ = H + Δ₀ + 3Δ₁ holds with multiplicity one along H₃. This needs the Petri determinant to vanish to order 1 on H₃.
- **Σ ∝ Ξ on the Picard pencil.**
  - The extension of the pencil over t = ∞ after base change.
  - ord Ξ = 3n at each collision. This needs the geometric Smith form.
- **The metric constants** in §2.2 (norm of 1_Δ, the Mumford isomorphism with Faltings and L² metrics).
- **The Gauss–Bonnet and Chern–Weil signs** for `main`'s chart weights A and H in §2.7.
- **The multiplicity of H along D_conj** (§3.2), using the boundary of M̄_{2,2}.
- **The quoted Wentworth relations** (N14) against the papers.
- **The bad-place terms** for M_m in §2.5.

---

## 6. Concrete next steps

1. **Lean: truncated contact.** Add `truncated_contact` from `residual_graph_normal_form` + `graph_center_mem`: for an arc with v(s) = n, min(v(h), n) = min(v(w), n). Pure valuation algebra.
2. **Lean: the 9h elimination.** Add `hodge_from_petri`: 9h = H + D₀ + 3D₁ + δ − log j + c, in the style of `petri_self_intersection`. Add the BMY equivalence W ≤ 3(D₀ + D₁) + C ⇔ H ≤ 2D₀ − δ/4 + log j + C′.
3. **Lean: no fixed branch point.** An order-3 permutation of a 6-element set, with at most 2 fixed points in the ambient ℙ¹, has no fixed point in the set. Then: the Picard attachment point is not a Weierstrass point.
4. **Lean: restriction to Δ₀.** Apply `separating_boundary_restriction` with the ξ₀ inputs of §3.2. Then derive the local Petri factorization at a nonseparating node: det ν = h with h ≡ unit·ev_{p,q} (mod s). This is the Δ₀ analog of `PetriWronskianBoundary`.
5. **`main`: Gauss–Bonnet and Chern–Weil** for the chart data, to turn ζ(0) into (1−g)/3 + deg L/2 − h⁰. Then the scaling exponent (1−g)/6 + deg L/4, using `ZetaScalingLaw`.
6. **Numerical test of the second record's relation.** Compute ‖Σ_t‖² / ‖χ₁₈(C_t)‖ from period matrices for several t. It should be constant if Ξ² ∝ χ₁₈.
7. **Gate D.** Instantiate ⟨ω,ω⟩ ≅ λ₂ ⊗ λ⁻¹ from the DRR pairing and determinant modules on an actual stable model. It is the one input shared by the Picard route (N12) and §2.2.

---

## 7. Corrections (after review, 2026-10-10)

1. **Gate D was omitted.** N12 first stated the Picard result as conditional on "the global model and the metric identifications"; the scan reply listed three conditions (global model, Smith form, metrics). The repo's route has four gates: A, B, D and Metric. Fixed in N12, §2.2, §2.3, §3.1, §5 and §6.
2. **K ≅ λ₂ ⊗ λ⁻¹ was treated as available.** §2.2 cited it as "N11 note, A3, integral". It is gate D: an external theorem, not instantiated in the repo.
3. **Node normality.** N11 credited only the 10 Oct Serre proof. The ℤ/n grading proof (step A2 of `PICARD_AB_CYCLIC_INVARIANT_NORMALIZATION_2026-10-09.md`) is earlier and already on the trunk.
4. **Picard rescaling.** N12 presented it as new in this scan. It is from the 9 Oct direct-section note, with Lean in `e48a1cb`.
