# Faltings 1984 §6 (pp. 412–416): moduli rows N05, N06, N07, N12, N13 (node geometry)

Shared coordination file for the two Deligne-session workers. Each worker edits only its own
sections. Status words: **proved** (Lean, receipted, axioms ⊆ [propext, Classical.choice,
Quot.sound]), **open** (not proved; what remains is listed). A theorem with explicit premises
is proved *relative to those premises*; every such premise is listed as open below.

Row definitions: `FRR_ROADMAP_NOETHER.md` and
`docs/FALTINGS_1984_POST_RR_ALL_ASSERTIONS_2026-10-11.md` on `claude/gifted-allen-66nogn`;
analysis in `M9M_PROBE.md` there.

---

## N05, N06 (Koecher principle, boundary codimension) — other worker's section

(Reserved for the N05/N06 worker.)

---

## N07 — theta-divisor and theta-characteristic covers (worker wN)

### N07-F2: the finite fibre (proved)

Statement (fibre of `P → M_g` and of `Q → A_g` as a set with its `Sp(2g)`-action):
the quadratic refinements `q(u+v) = q(u) + q(v) + ω(u,v)` of the Weil form `ω` on
`𝔽₂^{2g} = (Fin g → ZMod 2)²` are exactly the forms `q_{[a;b]}(x,x') = Σ xᵢx'ᵢ + aᵢx'ᵢ + bᵢxᵢ`;
there are `2^{2g}` of them; the Arf invariant (sign of the Gauss sum `Σ(−1)^q = ±2^g`) of
`q_{[a;b]}` is `a·b`; for `g ≥ 1` there are `2^{g−1}(2^g+1)` even and `2^{g−1}(2^g−1)` odd
ones; an even (odd) form has `2^{g−1}(2^g ± 1)` zeros; `Sp(2g, 𝔽₂)` (Mathlib's
`Matrix.symplecticGroup (Fin g) (ZMod 2)`) acts by `q ↦ q ∘ A`, preserving parity.

| Lean name | file |
|---|---|
| `thetaRefinementEquiv`, `card_thetaRefinement` | RequestProject/Deligne/Noether/ThetaRefinementF2.lean |
| `gaussSum_charForm`, `gaussSum_refinement`, `thetaParity_charForm`, `thetaParity_eq_dot`, `two_mul_card_zeros`, `two_mul_card_even_char`, `two_mul_card_odd_char` | RequestProject/Deligne/Noether/ThetaParityF2.lean |
| `card_even_thetaRefinement`, `card_odd_thetaRefinement`, `isThetaRefinement_comp`, `thetaParity_comp_equiv` | RequestProject/Deligne/Noether/ThetaCountF2.lean |
| `f2Symp_eq_J`, `f2Symp_matAct`, `f2SpEquiv`, `thetaRefinement_sp` | RequestProject/Deligne/Noether/ThetaSymplecticF2.lean |

Namespace `ArithCoh.Deligne.Noether`. Receipt:
`verification/universal_weierstrass/RECEIPT_2026-10-31_N07F2_theta_characteristics.txt`,
audit `Verification/DeligneN07F2Audit.lean` (19 declarations, all
[propext, Classical.choice, Quot.sound]).

Link to the Θ lane: `F2Char g` is definitionally the carrier of `ArithCoh.Theta.HalfChar (Fin g)`
(on `claude/gifted-allen-66nogn`), and `f2Dot c.1 c.2 = (HalfChar.dot c : ZMod 2)`; so
`thetaParity_charForm` says the Arf parity of `q_c` is the parity of `θ[c]` in
`HalfChar.theta_neg`. (The adapter lemma is not written, because the two branches do not yet
share a build; it is a one-line cast lemma once they do.)

### N07-HP: half periods (proved)

Statement: for `Ω` with `Im Ω` positive definite (`(Ω.map Complex.im).PosDef`):
`r + Ωs = 0` (r, s real) ⇒ `r = s = 0`; for every `z` with `2z ∈ Λ_Ω = ℤ^g + Ωℤ^g` there is a
unique `[a;b] ∈ F2Char g` with `z − ½(b + Ωa) ∈ Λ_Ω`; and
`½(b+Ωa) + ½(b'+Ωa') − ½((b+b') + Ω(a+a')) ∈ Λ_Ω`.

| Lean name | file |
|---|---|
| `realC_add_mulVec_eq_zero`, `halfPeriod_two_smul`, `halfPeriod_injective`, `halfPeriod_exists`, `halfPeriod_existsUnique`, `halfPeriod_add` | RequestProject/Deligne/Noether/HalfPeriods.lean |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N07HP_half_periods.txt`, audit
`Verification/DeligneN07HalfPeriodsAudit.lean` (6 declarations, all [propext, Classical.choice, Quot.sound]).

### N07-C: consumer shape and curve-side torsor (proved)

* **Consumer shape** `ArithCoh.Faltings.Noether.FaltingsModuliThetaCharacteristics g`
  (rr/FaltingsIfaceModuli.lean, gifted-allen 2bd4baeb4) is proved as
  `faltingsModuliThetaCharacteristics_proof` (RequestProject/Deligne/Noether/ThetaCharIface.lean),
  stated with `HalfChar (Fin g)` and `HalfChar.dot` unfolded (`HalfChar` is an `abbrev`, `dot` a
  plain def), so the consumer closes the Prop by `faltingsModuliThetaCharacteristics_proof g`
  (definitional unfolding). **N07 pointwise row: proved.**
* **Curve side, algebraic** (RequestProject/Deligne/Noether/ThetaTorsorP1.lean), for any
  `C : P1Cover R`: sections of `L_u` (`sec`), `L_u ≅ L_{u ρ₀α ρ₁β}` (`secEquiv`),
  `L_u ⊗ L_v → L_{uv}` (`secMul_mem`); `PicCT C = A₀₁ˣ / ⟨ρ₀A₀ˣ, ρ₁A₁ˣ⟩`; theta characteristics
  `thetaChars C w = {σ | σ² = [w]}` are a torsor under `PicCT C [2]` (`thetaTorsor`); an actual
  `s` with `s·s = w` is one (`thetaChar_of_sq`; e.g. `hyp_theta_odd` for odd genus).

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N07C_iface_torsor.txt`, audit
`Verification/DeligneN07CurveAudit.lean` (8 declarations; axioms ⊆ [propext, Classical.choice, Quot.sound]).

Still open on the curve side: `secEquiv` is on global sections, not yet an isomorphism of the
`CBun` bundles `C.L u`.

**Correction (wN, 2026-10-31): `PicCT C [2] ≅ 𝔽₂^{2g}` is false in general and is withdrawn as
a target.** `PicCT C = A₀₁ˣ/⟨ρ₀A₀ˣ, ρ₁A₁ˣ⟩` only sees line bundles trivial on *both* charts
`X∖π⁻¹(∞)` and `X∖π⁻¹(0)`. For a generic genus-2 curve `y² = f(x)`, `deg f = 5`, over `ℂ`:
`A₀ˣ = A₁ˣ = ℂˣ` (a unit of `A₁` has divisor supported on `π⁻¹(0) = {P₊,P₋}`, and `P₊ − P₋` is
not torsion), `A₀₁ˣ = ℂˣ × x^ℤ`, so `PicCT ≅ ℤ` and `PicCT[2] = 0 ≠ 𝔽₂⁴`. The classes
`P_i − ∞` of Weierstrass points are nontrivial on the chart `A₀` (`Pic(A₀) ≅ J`). The count
`J[2] ≅ 𝔽₂^{2g}` needs all of `Pic⁰`, i.e. bundles not trivial on the charts (D3c-2 / a
Picard functor); it stays inside N07-pt (curve side) below.

### N07 — what remains open

1. **N07-pt (curve side).** For a compact Riemann surface X: theta characteristics
   (L with L² ≅ K_X) form a torsor under J(X)[2] ≅ 𝔽₂^{2g}, and `L ↦ (α ↦ h⁰(L⊗α) + h⁰(L) mod 2)`
   is a bijection onto the quadratic refinements of the Weil pairing (Atiyah, Mumford,
   Johnson), with parity `h⁰(L) mod 2`. Needs: Jacobian, Weil pairing on J[2], Mumford's
   parity-invariance theorem. Nothing in the tree. **Open.**
2. **N07-pt (ppav side).** *Proved part* (below, N07-HP): half periods of `ℂ^g/Λ_Ω` mod `Λ_Ω`
   ↔ `F2Char g`, additively; `2^{2g}` classes. *Open part:* "a translate `Θ + c` is symmetric
   iff `2c ∈ Λ_Ω`" (needs that Θ has trivial translation stabilizer, i.e. ampleness /
   irreducibility of Θ), and "`div θ[a;b] = Θ + ½(b + Ωa)`" (the Θ lane has
   `thetaChar_eq_shift` on `claude/gifted-allen-66nogn`; adapter not yet written because the
   branches do not share a build).
3. **Riemann's theorem** `Θ = W_{g−1} + κ` identifying (1) and (2) fibrewise — Θ lane T10/T11.
   **Open.**
4. **The covers and the cartesian square over ℤ[1/2].** Algebraic stacks `Q → A_g`,
   `P → M_g`, finite étale of degree `2^{2g}` over ℤ[1/2], Torelli map, cartesian square.
   No stacks, A_g, M_g in Mathlib or any branch (M9M_PROBE §3). **Open, research-scale.**
   The finite combinatorics above is the fibre of these covers.

---

## N13 — one-node geometry (node part; worker wN)

The theta/spin part of N13 (generic vanishing of spin cohomology) belongs to the Θ session.

### N13-node (proved, relative to the listed intersection-theory premises)

Setting: regular model, special fibre `F = Y + Z`, `Y ∩ Z = {p}` a node with local branch
equations `x, y`, `𝔪_p = (x, y)`, `π = x·y` (`Ô_p ≅ Λ[[x,y]]/(xy − π)`, thickness one).

| statement | Lean name | file |
|---|---|---|
| `(Y·Z)_p = ℓ_{O_p}(O_p/(x,y)) = 1` when `(x,y)` is maximal | `node_localIntersection_eq_one` | RequestProject/Deligne/Noether/NodeGeometry.lean |
| `ord_Y(π) = ord_Z(π) = 1` (for `ord_Y x = 1`, `ord_Y y = 0`, sym.), i.e. `div π = Y + Z` | `node_fibreMultiplicity` | same |
| `Y·F = Z·F = 0`, `Y·Z = 1` ⇒ `Y² = Z² = −1` on `IntersectionPairing` | `node_selfIntersection` | same |
| the same with `Y·Z` given as the local length at the single node | `node_geometry_of_local` | same |
| the component matrix with multiplicities `(1,1)` and `M₀₁ = 1` is `!![-1,1;1,-1]` | `nodeMatrix_unique` | same |
| Theorem 4(a) (`fibreIntersection_zero_iff_multiple_of_full_fibre`) applies: radical = `ℝ·F` | `nodeMatrix_radical`, `nodeMatrix_reachable` | same |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13N12_node.txt`, audit
`Verification/DeligneN13N12NodeAudit.lean` (11 declarations, all [propext, Classical.choice, Quot.sound]).

Model node (non-vacuity of the local premise): in `k[x,y]`, `(x,y) = ker(constantCoeff)` is
maximal and `ℓ(k[x,y]/(x,y)) = 1` — `span_X01_eq_ker`, `modelNode_localIntersection`,
RequestProject/Deligne/Noether/NodeModel.lean; receipt
`verification/universal_weierstrass/RECEIPT_2026-10-31_N13M_model_node.txt`, audit
`Verification/DeligneN13ModelAudit.lean` (2 declarations, [propext, Classical.choice, Quot.sound]).

### N13-L: local algebra at a rational ordinary double point (proved)

Statements (all for a Noetherian local **domain** `A`; the surface stalks are domains since
`X` is integral):

| statement | Lean name | file |
|---|---|---|
| Noetherian local, `𝔪 = (t)`, `dim ≥ 1` ⇒ domain, `t ≠ 0` | `isDomain_of_maximalIdeal_span_singleton` | RequestProject/Deligne/Noether/Regular2Gr.lean |
| `𝔪 = (x,y)`, `dim A = 2` ⇒ `A/(x)` domain with `ȳ ≠ 0` (`b y^m ∈ (x) ⇒ b ∈ (x)`) | `quot_cancel_of_regular2` | same |
| `spanFinrank 𝔪 = 2` ⇒ `𝔪 = (x,y)`, `x, y ≠ 0` | `exists_regular2_params` | same |
| `(x,y)^{n+1} ⊆ x(x,y)^n + (y^{n+1})`; `(x,y)^d` spanned by `xⁱy^{d−i}` | `pow_succ_le_span_mul_sup`, `exists_form_of_mem_pow` | same |
| colon: `x w ∈ 𝔪^{n+1} ⇒ w ∈ 𝔪^n` | `mem_pow_of_mul_mem_pow_succ` | same |
| **`gr_𝔪 A ≅ κ[X,Y]`** (degreewise: `Σ aᵢxⁱy^{d−i} ∈ 𝔪^{d+1} ⇒ all aᵢ ∈ 𝔪`; with the spanning lemma, `κ^{d+1} ≅ 𝔪^d/𝔪^{d+1}`) | `coeff_mem_of_form_mem_pow_succ` | same |
| `0 → κ^{d+1} → A/𝔪^{d+1} → A/𝔪^d → 0` exact (`formMap`); **`ℓ(A/𝔪^n) = n(n+1)/2`** | `length_pow_succ`, `length_quot_pow` | RequestProject/Deligne/Noether/Regular2Length.lean |
| `φ : A ↠ R`: `ℓ_A(M) = ℓ_R(M)`; `φ(𝔪_A) = 𝔪_R`; `ℓ_R(R/𝔪_R^k) = ℓ_A(A/(𝔪_A^k + ker φ))` | `length_compHom_of_surjective`, `map_maximalIdeal_of_surjective`, `length_quot_maximalIdeal_pow_of_surjective` | RequestProject/Deligne/Noether/LocalLengthTransfer.lean |
| `OrdinaryDoublePointLocal` = consumer's `FaltingsModuliOrdinaryDoublePoint` (verbatim body; adapter is `Iff.rfl`) | `OrdinaryDoublePointLocal` | RequestProject/Deligne/Noether/NodeODP.lean |
| regular dim 2, `A/(π)` an ODP, `π = u f h`, `f,h ∈ 𝔪` ⇒ `u` unit, **`𝔪 = (f,h)`**, `ℓ(A/((f)+(h))) = 1` | `node_presentation_of_odp` | same |
| distinct height-one primes `P = (f)`, `Q = (h)` ∋ `π` ⇒ `P + Q = 𝔪`, `ℓ(A/(P+Q)) = 1`, `π = u f h` | `node_localLength_of_odp` | RequestProject/Deligne/Noether/NodeODPBranches.lean |

Proof of the ODP step: `ℓ(A/𝔪³) = 6` vs `ℓ(R/𝔪_R³) = 5` gives `π ∉ 𝔪³`, so `u` is a unit and
`f, h ∉ 𝔪²`; if `h ≡ γ f mod 𝔪²` then `f² ∈ 𝔪³ + (π)`, and the reduced tangent cone (`n = 1`)
gives `f ∈ 𝔪²`. Only the `n = 2` length and the `n = 1` tangent-cone clause of the ODP are used.
The principal generators `P = (f)`, `Q = (h)` are supplied on the consumer branch by
`ArithCoh.Faltings.Calculus.local_heightOne_principal_of_regular_dim_le_two`.

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13L_regular2_odp.txt`, audit
`Verification/DeligneN13LAudit.lean` (24 declarations, all ⊆ [propext, Classical.choice, Quot.sound]).
This closes open premise 3 below (the local presentation), modulo the scheme-side bridge
"stalk of the fibre at x ≅ O_{X,x}/(π)" (open, item 5 below).

### N13-FC: fibre connectedness, end steps (proved)

| statement | Lean name | file |
|---|---|---|
| `S` preconnected, covered by finitely many nonempty closed `Z i ⊆ S` ⇒ any `i, j` joined by a chain of distinct indices with `Z a ∩ Z b ≠ ∅` | `chain_of_isPreconnected` | RequestProject/Deligne/Noether/FibreChain.lean |
| a finite `R`-subalgebra of `Frac R` (`R` integrally closed) is `R` | `subalgebra_eq_bot_of_finite` | same |

Receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13FC_fibre_chain.txt`, audit
`Verification/DeligneN13FCAudit.lean` (2 declarations, [propext, Classical.choice, Quot.sound]).

### Fibre connectedness (`FaltingsHodgeFibreConnected`) — what remains open

The chain `H⁰(X,O_X) = O_K` ⇒ `X_v` connected ⇒ chain form, step by step:
1. `H⁰(X,O_X)` is a finite `O_K`-module (properness; the consumer branch has
   `originalCurveIntegralH0_finite` for invertible sheaves on projective flat curves — applies to
   `O_X`), it is torsion-free and embeds in `H⁰(X_K, O) ` (flat base change of `H⁰` to the
   generic point) and `H⁰(X_K,O) = K` (proper, geometrically integral). **Open** (the last two).
   Then `subalgebra_eq_bot_of_finite` gives `H⁰ = O_K`. **Proved.**
2. **Zariski connectedness**: `f_*O_X = O_{Spec O_K}` ⇒ every fibre `f⁻¹(v)` connected.
   Route (a) closes without completions or the theorem on formal functions. Base change of the
   perfect model to fibres is **not** needed (and is not available: CurveCoherence.lean lists
   "`C ⊗_R S` = Čech complex of `X ×_R S`" as open). Only finiteness of `H¹(X,O_X)` is used.
   *Algebraic core proved*: `cech_fibre_not_split` (RequestProject/Deligne/Noether/ZariskiCore.lean;
   receipt `verification/universal_weierstrass/RECEIPT_2026-10-31_N13ZC_zariski_core.txt`, audit
   `Verification/DeligneN13ZCAudit.lean`, 5 declarations, ⊆ [propext, Classical.choice, Quot.sound]).
   The argument: let `X_v = S ⊔ S'` be a nontrivial clopen decomposition. Pick `π ∈ 𝔭_v` and put
   the other fibres in `V(π)` into `S'`. On each chart `Spec Bᵢ`, `S` gives an idempotent
   `εᵢ ∈ Bᵢ/π^{1+c}`, and these agree on overlaps. Their lifts satisfy `d e ∈ π^{1+c}Z¹`. Artin–Rees
   (`exists_artinRees_twoTerm`, from Noetherian `H¹`) and `H⁰ = O_K` give `e ≡ a (mod π)` with
   `a ∈ O_K`, and then `a` is both a unit and zero in `κ(v)`. No reducedness of the fibres or
   geometric connectedness of `X_K` enters beyond `H⁰ = O_K`.
   *Open: the scheme-level application* to a finite affine cover `𝔘` of `X ⊂ ℙᴺ_{O_K}`, which
   needs (G1)–(G5):
   (G1) `Bᵢ = Γ(Uᵢ)`, `Bᵢⱼ = Γ(Uᵢ∩Uⱼ)` as `O_K`-algebras with the restriction maps;
   (G2) `ker d = Γ(X,O_X)` (sheaf axiom), then `= O_K` (item 1);
   (G3) `Z` = Čech cocycles, `π`-saturated because `Γ(Uᵢ∩Uⱼ∩U_k)` is torsion-free (flatness);
   (G4) `Z/d(C⁰)` Noetherian: `cech_H1_finite` (CurveCoherence.lean) for `L = O_X` with its
   trivial `LineBundleAtlas`, matched with `cechRingD0` (the repo's `cechComplexR` has target
   `RZ1`);
   (G5) transport of the clopen decomposition of `f⁻¹(v)` along `Uᵢ ≅ Spec Bᵢ` (`IsAffineOpen`
   homeomorphisms), compatibly with `Uᵢⱼ ⊆ Uᵢ`, plus a point of each piece over `𝔭_v`.
3. Components: the closures of the vertical primes over `v` cover `f⁻¹(v)` and are nonempty closed
   subsets of it (finitely many: `F.components`). Then `chain_of_isPreconnected`. **Proved**
   (the topological step); the covering statement is **open** (consumer-branch API).
4. Meeting ⇒ positive term: `x ∈ Y ∩ Z` ⇒ `ℓ(O_x/(I_Y+I_Z))` finite and `≥ 1`.
   *Algebra proved*: `length_quot_sup_finite_pos` (RequestProject/Deligne/Noether/NodeMeetLength.lean;
   Noetherian local, `dim ≤ 2`, distinct height-one primes ⇒ `ℓ < ∞`, `toNat ≥ 1`; receipt
   `verification/universal_weierstrass/RECEIPT_2026-10-31_N13ML_meet_length.txt`, audit
   `Verification/DeligneN13MLAudit.lean`, 1 declaration, [propext, Classical.choice, Quot.sound]).
   *Open*: `log #κ(x) > 0`, and identifying the private `actualRRPrimeIdealAt C p x` with a
   height-one prime of `O_{X,x}` (consumer-branch API).

### N13-node — what remains open

The consumer objects (`IntersectionPairing`, component matrices) are abstract: the tree has
no intersection theory on an actual regular arithmetic surface. Hence these premises are open:
1. `C·F = 0` for a vertical component `C` (`O(F) = π^*O` restricts trivially) — needs Cartier
   divisors/degree on the special fibre of an actual model.
2. `Y·Z = Σ_{p∈Y∩Z} ℓ(O_p/(x_p,y_p))` (local-length definition of the intersection number).
3. Existence of the local presentation `𝔪_p = (x,y)`, `π = xy` at a node of a regular model
   (structure of the complete local ring at an ordinary double point of thickness one).
4. Valuations `ord_Y`, `ord_Z` with the stated values (DVR at the generic points of Y, Z).
5. (from N13-L) the bridge `O_{X_v,x} ≅ O_{X,x}/(π_v)` (stalk of the fibre as a quotient of the
   surface stalk, with `π_v` a local generator of `𝔭_v O_{X,x}`) feeding
   `node_localLength_of_odp`'s `φ`, `hker`.

Premise 3 (local presentation `𝔪 = (x,y)`, `π = u x y`) is **proved** by N13-L given item 5.

---

## N12 — boundary coefficients c_j = 1 (worker wN)

### N12 — proved (relative to the listed premises)

| statement | Lean name | file |
|---|---|---|
| separating node, `p_a(Y)=j`, `p_a(Z)=g−j`, adjunction, `2𝓛 = ω+Y`: `ω·Y = 2j−1`, `ω·Z = 2(g−j)−1`, bidegree of 𝓛 is `(j−1, g−j)`, `deg 𝓛 = g−1` | `node_spin_bidegree` | RequestProject/Deligne/Noether/N12NodeLocal.lean |
| Deligne-RR quadratic term `4⟨𝓛, 𝓛−ω⟩ = Y² − ω²` | `node_spin_quadratic` | same |
| `ord_{Δ_j} = c_j + Y²`, `ord_{Δ_j} = 0` ⇒ `c_j = 1` (j ≥ 1) | `boundaryCoeff_sep_eq_one` | same |
| Δ₀: `λ₁₃ = λ₂ + ΣΔ_i`, `λ₁₃ = λ₂ + Σc_iΔ_i` in a ℚ-space, `c_i = 1` (i ≥ 1), `Δ₀ ≠ 0` ⇒ `c₀ = 1` | `boundaryCoeff_zero_eq_one` | same |

Same receipt/audit as N13-node.

### N12 — what remains open

1. **The order formula** `ord_{Δ_j}(comparison) = c_j + Y²` near a generic point of Δ_j:
   family Deligne–Riemann–Roch `λ(𝓛)^2 = λ(O)^2 ⊗ ⟨𝓛, 𝓛⊗ω^{-1}⟩` over a disc/DVR through Δ_j,
   with `ord⟨O(Y),O(Y)⟩ = Y²`; Faltings' extended isomorphism with coefficients `c_i`. **Open**
   (needs DRR in families over a degenerating base and Deligne pairings of vertical divisors).
2. **The order is 0**: spin cohomology of `𝓛|_{Y∪Z}` vanishes generically (Θ session, N13 spin
   part) and `θ[κ_Y]·θ[κ_Z] ≠ 0` for the limit period matrix `diag(Ω_Y, Ω_Z)` (Fay/Jorgenson
   block limits; separating plumbing not yet in the tree). **Open.**
3. The geometric premises of N13-node (above). **Open.**
4. **Global Δ₀ inputs**: Mumford's relation on M̄_g (GRR on M̄_g), Faltings' extension of his
   isomorphism to M̄_g with *some* `c_i ∈ ℚ` (needs N05/N06 and M̄_g), and `Δ₀ ≠ 0` in
   `Pic(M̄_g) ⊗ ℚ` (e.g. a complete test curve with `deg Δ₀ ≠ 0`). **Open, research-scale**
   (M9M_PROBE §2(b), §3: no M̄_g in Mathlib or any branch).

---

## Handoff (worker wN, 2026-10-31)

Local commits on branch `wN` (worktree `scratchpad/drr-i`, base `origin/codex/mumford-branch`
f37d4a427), not pushed (waiting for the drr merge): N07F2, N13N12, N07HP, N13M.

No consumer shape for these rows exists yet on `claude/gifted-allen-66nogn` (polled `rr/`:
Iface{Admissible,Audit,Delta,LambdaMetric,Mumford,OmegaMetric,Pairing}; no `FaltingsIfaceModuli`).
When it appears, the adapters are: `F2Char g` = `HalfChar (Fin g)` (definitional),
`f2Dot = (HalfChar.dot : ZMod 2)`; node numbers on `IntersectionPairing` /
component matrices as in `node_geometry_of_local`, `nodeMatrix_unique`.

Next steps, in order of feasibility:
1. (small) Adapter lemmas to the Θ lane once branches share a build: `f2Dot` vs `HalfChar.dot`;
   `div θ[a;b] = Θ + halfPeriod Ω [a;b]` from `thetaChar_eq_shift`.
2. (medium) Weil pairing on `½Λ/Λ` from the Riemann form `E(r+Ωs, r'+Ωs') = r·s' − s·r'`, and
   `e₂(halfPeriod c, halfPeriod c') = (−1)^{f2Symp c c'}` — ties N07-HP to N07-F2.
3. (medium) Separating plumbing family (Jorgenson `Degeneration/PlumbingFamily` is non-separating)
   and the block limit `Ω_t → diag(Ω_Y, Ω_Z)`; then `θ[κ_Y ⊕ κ_Z](diag) = θ[κ_Y]θ[κ_Z]` (product
   formula for Riemann theta of a block-diagonal period matrix) — the "order = 0" input of N12.
4. (large) Intersection theory on an actual regular arithmetic surface (removes the N13-node premises).
5. (research) Stacks `P → M_g`, `Q → A_g`, `M̄_g`, GRR on `M̄_g`, `Δ₀ ≠ 0` — N07 covers/square, N12 global.

## Consumer shapes (rr/FaltingsIfaceModuli.lean, gifted-allen 2bd4baeb4): status and plan (wN)

* `FaltingsModuliThetaCharacteristics g` — **proved** (`faltingsModuliThetaCharacteristics_proof`).
* `FaltingsModuliNodeGeometry N X` — **open**. It is about `actualRRIntersection` (their branch):
  `(Y,Z) = Σ_{x∈Y∩Z} ℓ(O_x/(I_Y+I_Z))·log #κ(x) + Σ_w ε_w·Green(Y,Z)` and
  `(Y,Y) = actualRRVerticalSelfRestrictionDegree`. A proof needs, on their objects:
  1. vertical Green terms vanish (their H02 says this is shown in FaltingsHodgeFibre);
  2. `Y ∩ Z = {x}`: two components meet only at singular points of the fibre, and **connectedness
     of the fibre** (Zariski/Stein; not in the tree, and needed: without it Y could carry the
     node and miss Z, giving `(Y,Z) = 0`);
  3. `ℓ(O_x/(I_Y+I_Z)) = 1` at a rational node of a *regular* surface whose fibre has an ordinary
     double point in their sense (Hilbert–Samuel multiplicity 2, reduced tangent cone). This is
     the commutative algebra "regular 2-dim local ring, `π = u·f·h`, `e(O/π) = 2`, distinct
     tangents ⇒ `(f,h) = 𝔪`"; it needs `gr_𝔪 O ≅ κ[X,Y]` for regular local rings (not in Mathlib).
     Our `node_localIntersection_eq_one` is the last step of it;
  4. `(Y,F_v) = 0` for `F_v = Y + Z`: their `FaltingsHodgeFullFibreInput.restrictionDegree_zero`
     is itself a typed hypothesis (row A01, not built), plus additivity of the native restriction
     degree, so `(Y,Y) = −(Y,Z)` follows as in our `node_selfIntersection`.
  Delivery: a worktree on `origin/claude/gifted-allen-66nogn` (their definitions are private
  macros there), once 2 and 3 exist; on our branch only the numeric/local parts can be proved.
* `FaltingsModuliBoundaryCoefficientsOne g N` — **open, research-scale**. It is Faltings's
  isomorphism on M̄_g evaluated at every X with all `c_j = 1` (needs N05/N06, the stacks, GRR on
  M̄_g, and the analytic θ/δ comparison at the canonical `N`, whose fields `thetaNorm`, `detNorm`,
  `lambdaOmega*` are not yet defined on their side). Our N12 lemmas are the local and Δ₀
  algebraic steps of its proof.
* `FaltingsModuliSemistable` — its ODP clause is consumed by `node_localLength_of_odp`
  (N13-L, proved): at a singular point of `X_v` lying on two components, `ℓ(O_x/(I_Y+I_Z)) = 1`
  and `𝔪 = (f,h)`, `π = u f h`. Remaining: the stalk bridge (N13-node item 5), item 2 of the
  connectedness list (Zariski), and the private-API identifications (connectedness items 3, 4).

## Handoff (worker wN, second session, 2026-10-31)

New local commits on `wN` (not pushed): N13L (`252f1d48d`), N13FC + docs (`bc120d835`), N13ML (`f218b8e2e`), N13ZC.
Order-of-work status: (1) local algebra **done** (N13-L). (2) connectedness: end steps done
(N13-FC); Zariski connectedness itself is open and large (formal functions). (3) the hyperelliptic
`PicCT[2] ≅ 𝔽₂^{2g}` is **false** as stated (see the N07 correction) — not attempted further;
`secEquiv` → `CBun` iso not started. (4) the `FaltingsModuliNodeGeometry` patch needs (2), so it
was not started (the vertical Green term vanishing is already on their branch:
`faltingsHodge_greenIntersection_vertical`). (5) N12 order formula: not started (needs family
DRR over a degenerating base).
