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

### N07 — what remains open

1. **N07-pt (curve side).** For a compact Riemann surface X: theta characteristics
   (L with L² ≅ K_X) form a torsor under J(X)[2] ≅ 𝔽₂^{2g}, and `L ↦ (α ↦ h⁰(L⊗α) + h⁰(L) mod 2)`
   is a bijection onto the quadratic refinements of the Weil pairing (Atiyah, Mumford,
   Johnson), with parity `h⁰(L) mod 2`. Needs: Jacobian, Weil pairing on J[2], Mumford's
   parity-invariance theorem. Nothing in the tree. **Open.**
2. **N07-pt (ppav side).** Symmetric translates of Θ on `ℂ^g/(ℤ^g+Ωℤ^g)` are exactly
   `Θ + ½(a + Ωb)`, `[a;b] ∈ F2Char g`, i.e. the zero divisors of `θ[a;b]`. Needs: trivial
   stabilizer of Θ (irreducibility/ampleness) — not in the tree. **Open.**
3. **Riemann's theorem** `Θ = W_{g−1} + κ` identifying (1) and (2) fibrewise — Θ lane T10/T11.
   **Open.**
4. **The covers and the cartesian square over ℤ[1/2].** Algebraic stacks `Q → A_g`,
   `P → M_g`, finite étale of degree `2^{2g}` over ℤ[1/2], Torelli map, cartesian square.
   No stacks, A_g, M_g in Mathlib or any branch (M9M_PROBE §3). **Open, research-scale.**
   The finite combinatorics above is the fibre of these covers.

---

## N13 — one-node geometry (node part; worker wN)

(in progress)

---

## N12 — boundary coefficients c_j = 1 (worker wN)

(in progress)
