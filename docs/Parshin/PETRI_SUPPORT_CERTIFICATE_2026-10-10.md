# Primitive genus-3 Petri ideal: support, contact at fixed boundary, certificate cost

**10 October 2026.** Checked against `codex/parshin-ramification` at `a9a1ae8` and `main` at `066be9b`. No Lean is added. Scripts are archived under [`sources/petri_support_20261010/`](sources/petri_support_20261010/). They need Python 3 and SymPy.

This record answers the three questions of an external review: support, size of contact, and arithmetic cost. The review proposed a local certificate b^C ∈ I_prim, where b is a boundary quantity that the target permits.

**Tags.**

| Tag | Meaning |
|---|---|
| [script] | checked by an archived script |
| [hand] | derived here |
| [repo path:line] | stated in the repo |
| [open] | not established |

**Correction and current scope (10 October 2026).** The three-stratum table below records proposed geometric witnesses supported by symbolic calculations, not completed adversarial verification or Lean proofs of stable models and integral Petri lattices. No finished verifier receipts are supplied here. In particular, agreement of two scripts does not establish that their chosen bases are the actual stable canonical lattices. The stable-source assertions and the integral-closure obstruction remain conditional on those identifications.

The independently kernel-checked results at `19a1353` prove a parameter-ring obstruction for `(a)` versus `1−4a⁴`, explicit DVR certificate bounds retaining vertical costs, coefficient-norm bounds, and a homogeneous Bézout identity. They do **not** prove the three arithmetic geometric witnesses. See [formalization scope](PETRI_SUPPORT_CERTIFICATE_FORMALIZATION_2026-10-10.txt). Its receipt is historical: this documentation correction changes a frozen documentary input, without changing the verified Lean statements.

**Verification status at push time (historical).** The workflow ran one computation agent per item, each to be followed by an adversarial verifier.

- §2.1, §2.2 and §5 were computed by agents and spot-checked by me. Their adversarial verifiers had not run yet.
- §2.3 was computed twice, independently: by me (`main/s2_lattice.py`) and by an agent (`D1_witness/witness_core.py`). The two agree.
- §6 is [hand].

---

## 0. Results

**R1. Proposed geometric support obstruction [pending geometric/adversarial verification].** The primitive Petri divisor is H_Petri = div(det ν) − 2D₁. Its support is H̄, the closure of the hyperelliptic locus. H̄ is not contained in D₀ ∪ D₁.

The proposed witnesses on the three strata are smooth plane quartics over Q (p ≥ 5, N ≥ 1), with the following claimed stable quantities:
- the contact at p is v_p(I_prim) = N;
- the finite budget 2Δ₀ at p does not depend on N.

| Stratum | Curve over Q | Ind_p | Δ₀ at p | Δ₁ at p | H_p | 2Δ₀,p |
|---|---|---|---|---|---|---|
| interior H | (XZ−Y²)² = p^{2N}(X⁴+Z⁴) | N | 0 | 0 | N | 0 |
| H̄ ∩ Δ₀ | (XZ−Y²)² = p^{2N}(Z−pX)(X³+Z³) | N | 1 | 0 | N | 2 |
| H̄ ∩ Δ₁ | (XZ−Y²)² = p^{2N}(YZ−p^{6j}X²)(X²+Z²), N > 3j | N+2j | 0 | j | N | 0 |

The calculations propose stable models over Z_p without a field extension. Properness, stable fibres, and the integral canonical/Petri lattice identification still need verification.

**R2 [conditional on the stable-source witness identification].** Write (1) for the inequality v_γ(I_prim) ≤ C·v_γ(b), with b the local equation of Δ₀. Then:
- (1) is false on the actual stable source, for every C;
- no relation b^C ∈ I_prim exists;
- no relation b^C ∈ the integral closure of I_prim exists, because it has the same radical;
- no "finite contact bound on the full actual source" exists.

**R3. The conditional global ledger identity.** It is exact algebraically under the listed ledger identities; realizing those identities on the actual Hermitian lines remains necessary. It is not an independently constructed global certificate or height bound. From (N), (DP) and Ind = H + 2D₁:

  **H = 9h − D₀ − 3D₁ − δ − A + c**, with A = −Σ_σ log‖j_ν‖_σ.

So the H-form of (T), H ≤ 2D₀ + 2δ − A + c/4 + 3C/4, is equivalent to **3h ≤ D + δ + (C − c)/4**. Bounding the finite Petri contact is the same statement as the height bound.

**R4. Fixed base curve.** On the double-conic line B there is a principal-divisor certificate, div_B(a⁸/(4a⁴−1)²) = 8H|_B − Δ₀|_B. With the product formula it gives a claimed identity for the sum over odd primes (not a prime-by-prime equality):
- H_odd(a) = D0_odd(a)/8 − ½ log 2 − ¼ log(1 − 1/(4a⁴)) − v₂(a) log 2.

**R5. Function field.** On a base curve B of genus q, the target in H-form reads:
- H̄·B ≤ 2δ₀·B (slope form), or
- H̄·B ≤ 2δ₀·B + 6(q − 1) (Miyaoka–Yau form).

On a complete curve B ⊂ M₃, δ·B = 0 and H̄·B = 9λ·B > 0.

---

## 1. Frozen statement

**Source.** The moduli stack M̄₃ of stable genus-3 curves, in odd residue characteristic; p ≥ 5 where an elliptic tail occurs. An arithmetic curve over O_K is a point x of M̄₃ after stable reduction.

**Objects.**

| Object | Definition |
|---|---|
| E | f_*ω, rank 3 |
| F | f_*ω², rank 6 |
| ν | the Petri map Sym²E → F |
| I | Fitt₀(coker ν) = (det ν); principal, since ν is square |
| Ind_v | length coker ν_v = ord_v det ν |
| I_prim | I·O(2D₁), with zero divisor H_Petri = I − 2D₁ |
| H_v | Ind_v − 2·n_v(D₁) |

**Classes** [repo `PetriBoundaryGeneralization/Classes.lean` `residual_class_from_grr`]:
- [I] = 9λ − δ₀ − δ₁;
- [H_Petri] = 9λ − δ₀ − 3δ₁.

**Target (T)** [repo `LooseEnds/LedgerRelations.lean:47–49`, `DoubleConicCompensation/Ledger.lean:10–14`]. The ledger identities are:
- (N) 12h = W + D + δ − c;
- (DP) W = 3h + Ind + A.

The equivalent forms of the target are:

| Form | Statement |
|---|---|
| W-form | W ≤ 3(D + δ) + C |
| index form | Ind ≤ 2(D + δ) − A + c/4 + 3C/4 |
| H-form (Ind = H + 2D₁) | H ≤ 2D₀ + 2δ − A + c/4 + 3C/4 |
| h-form | 3h ≤ D + δ + (C − c)/4 |

All four were re-checked symbolically [script `freeze/check_target_forms.py`]. D₁ has coefficient 0 in the H-form. So the only finite quantity on the right is 2Δ₀:
- 2n·log p at a nonseparating node of thickness n;
- 0 at smooth reduction;
- 0 at a separating node.

The permitted b is therefore the local equation of Δ₀.

**Repo status of the Petri objects** [freeze F8–F24]. Every Lean Petri statement concerns a supplied matrix, a presented module or a supplied power series. The modules are `PetriDVR`, `WeightedPetri` (`weighted_petri_det : det = −s`), `IterationTwentyEight`, `PetriWronskianBoundary`, `PetriBoundaryGeneralization` and `PetriContactNormalForm`. The identification with the actual f_*ω, f_*ω² and ν is open in all of them.

**Side finding** [freeze F3]: the docstring of `LedgerRelations.lean:15` reads `S = 24 c − 2A − 2δ`. The theorems prove `S = 2c − 2A − 2δ`, which is the correct one.

---

## 2. Support, stratum by stratum

### 2.1 Interior: smooth hyperelliptic reduction

**Weighted canonical model.** The curve is XZ − Y² = aU, U² = f in P(1,1,1,2).

- The Hilbert function is 1, 3, 6, 10, 14, 18 over Q, F₅, F₇ and F₁₁ [script `interior_D0/a1_hilbert.py`].
- ω = O(2 + 4 − 5) = O(1), and C avoids [0:0:0:1] [script `a3_adjunction.py`].
- The Petri matrix is the identity except for the XZ column (0,0,1,0,0,a)ᵀ. This holds with f symbolic, with 15 coefficients [script `a2_petri_det.py`]:
  - det ν = −a;
  - the cokernel is R/(a);
  - at a = 0 the kernel is spanned by XZ − Y².

  This matches `WeightedPetri.weighted_petri_det`.

**Witness** D_m: (XZ − Y²)² = 5^{2m}(X⁴ + Z⁴).
- Over Z₅ the weighted model is smooth: s⁸ + t⁸ is squarefree mod every odd p, since disc = 2²⁴.
- At 5: Δ₀ = Δ₁ = 0, the field term is 0, and Ind₅ = m [script `d_double_conic.py`; repo `FIFTH_SCAN.md:85`].
- At this point b is a unit and I_prim = (a).

### 2.2 H̄ ∩ Δ₀: two branch points collide

**Slice.** z − y² = aU, U² = (z − ε)(1 + z³). On the conic the branch form is (t² − εs²)(s⁶ + t⁶).

- **Discriminant locus** [script `b1_discriminant.py`]: ε = φ(a) with
  - φ(a) = a²/4 + a⁸/32 + 21a¹⁴/1024 + O(a²⁰);
  - φ(a) = a²·ψ(a⁶), with ψ ∈ Z[½][[b]].
- **Transversality.** (a, ε − φ(a)) is a regular system of parameters. So {a = 0} = H̄ and D₀ are reduced and transverse on the slice. The pullback of I_prim is (a) and the pullback of b is (ε − φ(a)).
- **Arcs** [script `b2_arcs.py`]: (a, ε) = (π^N, π) gives thickness 1 and Petri index N. General arcs realize every pair (Petri index, thickness) = (N, T) with N, T ≥ 1.
- **Node equation:** uv = π·(unit), so the total space is regular there.

**Witness** C_{N,p}: (XZ − Y²)² = p^{2N}(Z − pX)(X³ + Z³), p ≥ 5.

- **Generic fibre.** It is a smooth plane quartic over Q. This was checked for p ∈ {5, 7, 11, 13} and N ≤ 3, and argued for all N [scripts `c1_smooth_quartic.py`, `c3_petri_index.py`].
- **Special fibre** of the weighted model over Z_p is U² = Z(X³ + Z³) on XZ = Y² [script `c2_stable_model.py`]. It has one node and is otherwise smooth.
- **Total space at the node:** G ≡ p mod (p, y, U)². So the thickness is 1, and the model is the stable model with no extension.
- **At p:** Ind = N, Δ₀ = log p, Δ₁ = 0.
- **Cross-check:** v_p(R1(p^N, p)) = 1 for N ≤ 5.
- **Excluded prime:** p = 3, because s⁶ + t⁶ = (s² + t²)³ mod 3.

This gives the local equation of H_Petri on the Δ₀ stratum. The fifth record's §3.3 listed it as "not derived".

### 2.3 H̄ ∩ Δ₁: Weierstrass attachment

**Witness.** (XZ − Y²)² = p^{2N}(YZ − p^{6j}X²)(X² + Z²), with p ≥ 5 and N > 3j.
- f restricted to the conic is (t³ − p^{6j}s³)·s(s⁴ + t⁴): three branch points coalesce at t = 0.
- The generic fibre is smooth over Q: it reduces smoothly mod 101, 103, 107, 109 and 127, for (p, N, j) = (5,4,1), (5,5,1), (7,4,1) and (11,7,2) [script `main/s2_smooth.py`].

**Stable reduction at p** [hand]. The special fibre is M ∪_P E:
- M: U₁² = t(1 + t⁴), genus 2, with P at t = 0, a branch point, so P is Weierstrass.
- E: U'² = c(t'³ − 1), genus 1. The tail coordinates are t = p^{2j}t' and U = p^{3j}U'.

The tail equation is unperturbed mod p because N > 3j. The node is uσ = p^j, so its thickness is j. No extension is needed.

**Lattices** [hand + script `main/s2_lattice.py`]. The stable lattice is Λ_st = {v_M ≥ 0, v_E ≥ 0}, and the weighted lattice is Λ_w = {v_M ≥ 0}. The Gauss valuations along E of the weighted bases are:
- for H⁰(ω), the basis X, Y, Z: −j, j, 3j;
- for H⁰(ω²), the basis X², XY, Y², YZ, Z², U: −2j, 0, 2j, 4j, 6j, j.

So:
- [Λ_w : Λ_st] = p^j for ω and p^{2j} for ω²;
- det ν_st = det ν_w · p^{4j} / p^{2j} = ±p^{N+2j}.

**Result.** Ind_p = N + 2j, n(D₁) = j, H_p = m = N.

**Independent check** [script `D1_witness/witness_core.py`]. It covers p ∈ {5, 7} and j ≤ 3 over three lifts of f.
- The lattice exponents are [j,0,0] and [2j,0,0,0,0,0].
- v(det ν) = N + 2j and m = N, for N up to 10.

Two of the lifts sometimes give a different tail scaling when N ≤ 3j. The canonical lift gives m = N throughout the tested range.

This is the global arithmetic genus-3 smoothing with Petri length 2n + m. The contact note on `codex/petri-contact-normal-form-20261010` (§1) and the arithmetic-jet note (§0 item 3) say such a smoothing was not yet exhibited.

### 2.4 Conclusion on support [hand; conditional on stable lattice identification]

- **No certificate.** Suppose b^C = r·g with g a generator of I_prim. Pulling back along an arc gives C·ord(b) ≥ ord(I_prim). The witnesses give (ord I_prim, ord b) = (N, 0), (N, 1) and (N, 0) with N unbounded.
- **Collision strata.** They do not change this, because failure already occurs at generic points of each stratum.

---

## 3. Size of contact at fixed b

Assuming the claimed stable-source identification, the proposed witnesses give unbounded contact at fixed b:

| Stratum | b at p | Contact |
|---|---|---|
| interior | unit | N |
| H̄ ∩ Δ₀ | thickness 1 | N |
| H̄ ∩ Δ₁ | unit for Δ₀; D₁ thickness j | N |

Under that identification there is no finite exponent to evaluate. The parameter-ring obstruction has already been proved independently; the full stable-source version has not.

---

## 4. What replaces a local certificate

The contact N·log p at a prime of good or Δ₀-thin reduction can only be paid by other places. The exact form is R3 [hand, linear algebra on the ledger]:

  H = 9h − D₀ − 3D₁ − δ − A + c.

This is the arithmetic degree of one section, Ξ = j_ν ⊗ 1_Δ ∈ λ⁹, with div Ξ = H̄ + D₀ + 3D₁.

**Cost of this certificate.**

- **Finite.** These are now explicit on every stratum in odd characteristic. The local equations of div Ξ are:

  | Stratum | Local equation |
  |---|---|
  | interior | a |
  | H̄ ∩ Δ₀ | a·(ε − φ(a)) |
  | open Δ₁ | s²·τ, plus s for Δ₁ |
  | open Δ₀ | unit for H; the node equation for Δ₀ |

  Plus a 2- and 3-adic constant c in Ξ [open].
- **Integrality of Ξ.** It needs gate D (K ≅ λ₂ ⊗ λ⁻¹) and the Mumford isomorphism. These are DRR items I4, I5, I7 and I8 of `docs/DRR/DRR_OPEN_ITEMS_2026-10-10.md`.
- **Archimedean.** The cost is A = −Σ log‖j_ν‖ and δ. These are DRR items M1–M8.

The inequality left after paying these costs is the h-form 3h ≤ D + δ + (C − c)/4, which is unchanged.

---

## 5. Fixed base curve: the double-conic line

B is the line C_a: (XZ − Y²)² = a²(X⁴ + Z⁴). Script `double_conic_global/*`.

**Degenerations.**

- **Singular locus** [G1–G3]: C_a is singular iff a = 0 or 4a⁴ = 1.
  - Over each root of 4a⁴ = 1 there are 2 ordinary nonseparating nodes, at (1:0:±z₀) with z₀² = 2a².
  - Hence Δ₀·B = 8, Δ₁·B = 0, H·B = 1 and λ·B = 1.
- **a = ∞** [G5–G7]. The Fermat quartic appears after a = ν⁻², Y = W/ν, so a = ∞ is a μ₂ orbifold point. B is P(1,2).
  - In the complete-intersection frame, X∧Y∧Z has a **zero** of order 1 there, not a pole.
  - **Correction:** FIFTH_SCAN.md:163 and :243 say "pole of order 1"; it should read "zero". The numbers λ·B = 1, H·B = 1 and Δ₀·B = 8 stand.
- **Nodes mod p** [G9–G11]. The checks cover 66 pairs (a, odd p | 4a⁴ − 1).
  - Each pair has two ordinary nodes, each of thickness v_p(4a⁴ − 1).
  - The nodes are conjugate (residue degree 2) exactly when p ≡ 3 mod 8.
  - The plane model is the stable model there; it has A_{k−1} singularities when k > 1.

**Resultants** [G14]:
- Res(a, 4a⁴ − 1) = −1 and Res(u, 4u⁴ − v⁴) = −1;
- v⁴ = 4u³·u − (4u⁴ − v⁴).

So no prime, 2 included, divides both a and 4a⁴ − 1. The prime 2 enters only through Res(v, 4u⁴ − v⁴) = 4, disc(4a⁴ − 1) = −2¹⁴, and the fact that both models are squares mod 2.

**Certificate** [G16–G18]. div_B(a⁸/(4a⁴ − 1)²) = 8H|_B − Δ₀|_B.

- **Integers a, |a| ≥ 1.** The exact identity is:
  - H_odd = D0_odd/8 − ½ log 2 − ¼ log(1 − 1/(4a⁴)) − v₂(a) log 2.
- **Rationals a = u/v.** Let M = max(|2u|, |v|) and Λ_∞ = log(M⁴/|4u⁴ − v⁴|). Then:
  - H_odd + log max(1, |v|/|2u|) = D0_odd/8 + Λ_∞/4 − log 2 − v₂(u) log 2 + ¼ v₂(4u⁴ − v⁴) log 2.
- Both identities were checked exactly on 235 integers and 309 rationals.

**Comparison with (T)** [G19]. H·B / 2Δ₀·B = 1/16. For integers:
- H_odd − 2·D0_odd = −(15/4) log(4a⁴ − 1) + O(1).

This matches `DoubleConicCompensation.finite_compensation`.

**Costs** [G20–G21].

- **Finite:** exact at odd primes; 2-adic terms [open].
- **Archimedean:** Λ_∞/4. This is bounded for integers and unbounded near a = ±1/√2 and ±i/√2.

It has not been checked whether 2δ_F + L covers Λ_∞/4 on B.

**FOURTH_SCAN.md:211 (G22, revised 11 Oct).** The earlier G22 text, copied into FOURTH_SCAN by `c557f3c3`, misread the scope. The line concerns the family a = 5^m, where |a − c|₂ is constant for every listed c: |5^m|₂ = 1 and |5^m ∓ 1/√2|₂ = |5^m ∓ i/√2|₂ = 2^{1/2}. The counterexample a = 2^k is not on that family. What remains open is the claim that the 2-adic terms are bounded, which was never proved. See `HOSTILE_AUDIT_2026-10-11.md` item 16.

---

## 6. Function-field version [hand; conditional geometric inputs]

For a relatively minimal semistable genus-3 fibration S → B with B of genus q:
- K_S² = 12λ − δ + 16(q − 1);
- e(S) = δ + 8(q − 1).

When S is minimal of general type, Miyaoka–Yau (K_S² ≤ 3e) gives 3λ ≤ δ + 2(q − 1). With 9λ·B = H̄·B + δ₀·B + 3δ₁·B this is:

  **H̄·B ≤ 2δ₀·B + 6(q − 1)**, i.e. the H-form, with 6(q − 1) in place of the field term.

**Complete curves.** Take B ⊂ M₃ complete; these exist because the Satake boundary of M₃ has codimension ≥ 2.
- Then δ·B = 0 and H̄·B = 9λ·B > 0, so every such family has hyperelliptic fibres.
- The inequality reads 3λ·B ≤ 2(q − 1).
- Arakelov's inequality only gives λ·B ≤ 3(q − 1).

**Slope table, H-form.** H·B = 9λ·B − δ₀·B − 3δ₁·B:

| Family | λ·B | δ₀·B | δ₁·B | H·B | H·B ≤ 2δ₀·B? |
|---|---|---|---|---|---|
| Picard pencil | λ | 0 | 3λ | 0 | equality case, 0 ≤ 0 |
| double conic | 1 | 8 | 0 | 1 | 1 ≤ 16 |
| general quartic pencil | 3 | 27 | 0 | 0 | yes |

For the Picard pencil, the splits δ₀·B = 0 and δ₁·B = 3λ·B follow from H·B = 0 and 3λ·B = δ·B. This agrees with its degenerations being cusps → elliptic tails at 256t³ = 27.

A local Petri certificate cannot hold on complete curves, since D·B = 0 there while H̄·B > 0.

---

## 7. Provenance of the review [freeze F25–F27, script `freeze/grep_provenance.sh`]

- **a9a1ae8.** It updates `docs/DRR/DRR_OPEN_ITEMS_2026-10-10.md`. It does not add a Petri/thickness remaining-gaps audit.
- **Terms not in the repo.** The historical script reports 0 matches in its 66 fetched branch snapshots; this is not a claim about the current checkout, which now includes the quoted review:
  - "no-two-face", "subset-face", "descendant", "thickness outlet";
  - "jet estimate", "common-divisor", "primitive Petri ideal".
- **"zero-sum".** It occurs once, in `PrymM3/CompactTrees.lean:51`, dated 6–7 Oct.
- The review's description of the branch history does not match the repo.

---

## 8. Next theorem statements

1. **Lean.** The weighted canonical model over Z_p for general (q, f), p odd: ω ≅ O(1), H⁰(O(d)) = A_d, and Petri = `weightedPetri a`. This gives the interior and H̄ ∩ Δ₀ local equations of H_Petri (§2.1, §2.2).
2. **Lean.** The H̄ ∩ Δ₀ slice: ε − φ(a) is the node parameter, with φ = a²ψ(a⁶), and (a, ε − φ) is regular.
3. **Lean.** The Gauss-valuation lattice index for an elliptic tail (§2.3): index j on ω and 2j on ω², so Ind = N + 2j. This is the first arithmetic instance of `PetriContactNormalForm.arc_cokernel_length`.
4. **Paper.** The 2-adic reduction of the double-conic line, and the comparison Λ_∞/4 ≤ 2δ_F + L + O(1) on B (§5).
5. **Unchanged.** 3h ≤ D + δ + (C − c)/4 with C independent of x. No local Petri statement reduces it (R2, R3, §6).

The parameter-ring boundary-only certificate is rigorously excluded by the Lean results. Before asserting that the three witnesses refute a bound on the actual stable source, verify their stable models and integral lattice identifications. A global height bound is a separate problem and is not refuted by this local obstruction.
