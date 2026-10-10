# Scan summary, 2026-10-10 (third pass): results

> **Target correction (see `DISCUSSION_RECORD_2026-10-10_FOURTH_SCAN.md`, §2.1).** Where this file says "BMY(3)", it means target (B): W ≤ 3Δ + C, equivalently H ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C. The repo's Picard theorem, `PicardGeneralMechanism.signed_defect` and `DoubleConicCompensation.target_iff` use target (T): W ≤ 3(Δ + δ_F) + C, equivalently H ≤ 2Δ₀ + 2δ_F + log‖j_ν‖ + C. (B) implies (T) when δ_F is bounded below.

This is the short summary of `DISCUSSION_RECORD_2026-10-10_THIRD_SCAN.md` (commit `9be989f`). That record has the derivations, status tags, items to verify and next steps.

**Corrected after review** (see §6): the Picard route has four closure gates, A, B, D and Metric; this summary first omitted gate D.

**Status tags:**

- **[repo]**: a focused-check log exists; build OK, kernel pass, only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- **[note]**: a paper-level note on a side branch.
- **[unaudited]**: Lean with no check log in the repo.
- **[derived]**: derived for the record and not machine-checked. The pure-algebra identities were checked with SymPy.

---

## 1. Scanned

| Location | Commits | Status |
|---|---|---|
| `codex/parshin-ramification` | `5d950be` `PetriBoundaryGeneralization` (8 declarations); `a7f8a7c` `PetriContactNormalForm` (60); `a3f0731` `ArithmeticWeierstrassContact` (75) | [repo] |
| `codex/petri-arithmetic-jet-20261010` | `3168ea3` | [note], not on the Parshin branch |
| `research/picard-serre-node-and-direct-degree-20261010` | `644e948`, `51d8675` | [note], not on the Parshin branch |
| `main` | `e2e834b`, `3d33ba1`, `4ef448b`, `e19c784`: heat counting, spectral gap, two-term heat expansion, zeta continuation | receipts in `docs/verification/` |
| `muse-branch` | `accf731`…`984b165` (8 commits) | no receipts; tip not on `main` |
| `claude/drr-gap-attack-20261010` | constant ledger, gap map, zeta wiring, zeta scaling law | [unaudited] |

The contact-normal-form note is now archived on the Parshin branch under `docs/Parshin/sources/petri_contact_normal_form_20261010/`.

---

## 2. Step 1: mechanisms N7–N14

| Label | Content | Status |
|---|---|---|
| N7 | Restriction 9λ − δ₀ − 3δ₁ ↦ 3ψ_P − λ_M − δ₁^M; packet order 2·ord s + ord Wr; W = (4/3)H + D₀/3 + 3D₁ + δ/3 − (4/3)log j − c/3 | [repo], with geometric inputs as named premises |
| N8 | Schur division det = det(O)·s²·det(L); preparation h = u(w − φ), with φ in any ideal containing h(w=0); contact arcs and a cokernel of length 2n + m | [repo] |
| N9 | Genus-2 Wronskian line (P*ω)³ ⊗ λ⁻¹, class 3ψ − λ; the curves M_m: y² = F₀ + 5²ᵐ with cokernel ℤ₅/(5ᵐ) | [repo] local algebra; [note] geometry |
| N10 | Truncated contact: min(v(h), n) = min(v(w), n) | [note] |
| N11 | R[[U,V]]/(UV − s) is a normal domain: grading proof (9 Oct, on the trunk) and Serre proof (10 Oct); completed integral closure; base-change formula for thickness | [note]; Lean normality open |
| N12 | Picard direct section Ψ = j_ν^{⊗3}(Σ) with finite degree 9D, and rescaling: Δ_t²Ω_t⁹ has no leftover power of t; the defect W − 3(D_th + δ_F) is bounded | 9 Oct note; Lean pieces in `e48a1cb`; conditional on gates A, B, D, Metric |
| N13 | ζ(0) = −(1/24π)∫Δ log A − (1/8π)∫Δ log H − #(zero modes); scaling law ζ_{cΔ}(s) = c^{−s}ζ_Δ(s) | `main` receipts; scaling law [unaudited] |
| N14 | The Wentworth relations as quoted contain inconsistencies; κ_{g,2} = (2π)^{4−2g}·e^{(1−g)c₀/2} | [unaudited] |

---

## 3. Step 2: Deligne-pairing forms [derived]

### 3.1 BMY(3) written with H_Petri

  **BMY(3) ⇔ H_fin ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C.**

Δ₁ has coefficient 0. The allowance on the right side is 0 at smooth reduction, 0 at a separating node, and 2n at a nonseparating node of thickness n.

### 3.2 The λ⁹-section Ξ

- **Definition.** K ≅ λ₂λ⁻¹ (gate D: external, not instantiated in the repo) and the Mumford isomorphism give K ≅ λ¹²(−Δ), hence P ≅ λ⁹(−Δ). Set Ξ := j_ν ⊗ 1_Δ ∈ H⁰(M̄₃, λ⁹). Everything in this subsection needs gate D and the Mumford isomorphism.
- **Divisor.** div Ξ = H + Δ₀ + 3Δ₁. This is a section realizing the class identity 9λ = I + D.
- **Height formula.** Eliminating W instead of h:

  9h_F = H + Δ₀ + 3Δ₁ + δ_F − log‖j_ν‖ + c,  and  log‖Ξ‖ = log‖j_ν‖ − δ_F + c.

### 3.3 Picard pencil y³ = x⁴ + x + t (t ≥ 1, 3 ∤ t)

The results below are conditional on the four closure gates of the 9 Oct direct-section route:

| Gate | Content | Status |
|---|---|---|
| A | stable model | paper done; Lean scheme layer open |
| B | Hodge and Petri bases, Smith form diag(1,1,1,1,s,s) | paper; Lean open |
| D | K ≅ λ₂ ⊗ λ⁻¹ on the actual model | external; not instantiated |
| Metric | adelic metric on K; rescaled Ψ; compactness | compactness step in Lean (`CompactMetric`) |

- **Separating, non-Weierstrass attachment.** Every Picard node is separating (genus 2 + genus 1). An order-3 automorphism of ℙ¹ fixes at most 2 points, so it cannot fix any of the 6 branch points. So the attachment point is never a Weierstrass point. Hence H = 0 there, and I = 2D.
- **Height and self-intersection.**
  - h_F(C_t) = (1/18)·log(256t³ − 27) + O(1).
  - W(C_t) = ½·log(256t³ − 27) + O(1).
  - Both agree with Noether.
- **Σ_t is a constant multiple of Ξ_t over ℂ.**
  - So the second record's predicted relation log‖j_ν‖ = ½·log‖χ′₁₈‖ + δ_F + const becomes ‖Σ_t‖² ∝ ‖χ₁₈(C_t)‖.
  - This can be tested numerically from period matrices.

### 3.4 Near Δ₁

- **Truncated contact from Lean.** N10 follows from `residual_graph_normal_form` + `graph_center_mem` (with I = (s)) + the ultrametric inequality, given h ≡ a·Wr (mod s).
- **Transversality.** H is transverse to Δ₁ at every Weierstrass attachment with M and E smooth, in odd residue characteristic.

### 3.5 The curves M_m

  3(ω̄·P̄_m) − h_F(M_m) = m·log 5 + O(1) + (terms at 2 and at ℓ | 3125t⁴ − 47500t² + 82944, t = 5²ᵐ).

The two local parameters agree: 5^{−2m}(dx)³ = (5ᵐ/1728)(dy)³ at P_m.

### 3.6 `main`'s ζ(0) and Deligne–Riemann–Roch

- **Value.** After Gauss–Bonnet and Chern–Weil, ζ(0) = (1−g)/3 + deg L/2 − h⁰(L).
- **Scaling.** Under constant scaling of the area form, the Quillen norm changes by c^{(1−g)/6 + deg L/4}.
- **Match.** This change is exactly the change on the Deligne-pairing side of DRR.

---

## 4. Step 3: extension to all of M₃

| Extends to all of M̄₃ | Only on the open part of Δ₁ (odd residue characteristic) | Does not extend |
|---|---|---|
| gate D (shared input); Ξ and div Ξ, given gate D and Mumford; the BMY H-form; the 9h formula; normality of the node; crepancy; base change; the ζ/DRR check; the constants | truncated contact; transversality of H and Δ₁ | completed integral closure (Prop. 2); Picard rescaling; the non-Weierstrass argument (μ₃-locus); the curves M_m (one family) |

**New, on the nonseparating boundary Δ₀ [derived]:**

- H meets the interior of Δ₀ along D_conj = {q = ι(p)}, with class ψ₁ + ψ₂.
- This matches the evaluation determinant ev_{p,q}.
- The multiplicity is not fixed by this check, because λ ≡ 0 on the interior; it needs the boundary of M̄_{2,2}.
- The Δ₀ analog of truncated contact is open.

**Open inequality (unchanged):** H_fin ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C.

---

## 5. Other findings

- **`claude/drr-gap-attack-20261010` gap map is out of date.** `docs/DRR/GAP_MAP_2026-10-10.md` still lists heat asymptotics and zeta continuation as not done; `main` has both (`4ef448b`, `e19c784`).
- **The duplicate `completedBaseMap_injective`** (LooseEnds and the trunk) is still present.

---

## 6. Corrections (after review, 2026-10-10)

1. **Gate D was omitted.** The Picard result was stated as conditional on three items (global model, Smith form, metrics). The repo's route has four gates: A, B, D (K ≅ λ₂ ⊗ λ⁻¹ on the actual model) and Metric.
2. **K ≅ λ₂ ⊗ λ⁻¹ was treated as available in §3.2.** It is gate D, not instantiated in the repo.
3. **Node normality.** The ℤ/n grading proof (9 Oct, `PICARD_AB_CYCLIC_INVARIANT_NORMALIZATION_2026-10-09.md`, step A2) precedes the 10 Oct Serre proof.
4. **Picard rescaling.** It is from the 9 Oct direct-section note, with Lean in `e48a1cb`, not new in this scan.
