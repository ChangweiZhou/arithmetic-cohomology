# S6: derived Serre duality on ℙᴺ for polynomial complexes (Gates A–D, Laurent model)

Branch `claude/dazzling-hypatia-rr4nof`. Everything below marked **proved** compiles against the pinned
Lean 4.28.0 / Mathlib and uses only `propext`, `Classical.choice`, `Quot.sound`
(`RequestProject/PNSerreDuality/LaurentDualityAudit.lean`, 23 endpoints). No whole-repository build or
GitHub CI run is claimed.

## What is proved

All statements are over an arbitrary commutative ring `R`, for `ℙᴺ_R` with `N ≥ 1`, in the Laurent
coordinates of the standard Čech cover (`ΛC`, which identifies actual Čech cochains of `O(n)` with
admissible Laurent cochains).

| Gate | Result | File |
|---|---|---|
| infrastructure | integer-graded complexes cut out of one ambient module; the `N`-shifted linear dual `Hom(K^{N-k}, R)` with its functoriality and transport of homotopies and homotopy equivalences; chain maps into it from degree-wise pairings | `GradedComplex` |
| A | the Laurent Čech complex of `O(n)` as an actual `CochainComplex (ModuleCat R) ℤ`, and the prefix–suffix trace pairing as an actual chain map into the shifted dual | `LaurentComplex` |
| B | the explicit Laurent contracting homotopy gives an actual `HomotopyEquiv` onto the harmonic subcomplex (`H⁰` in degree 0, all-negative top classes in degree `N`); on harmonic parts the trace map is the monomial residue pairing, perfect by `β ↦ -𝟙-β`; hence **the trace map `C(O(b)) → Hom(C(O(a)),R)[-N]` is a quasi-isomorphism when `a+b = -N-1`** (also shifted / sign-twisted) | `LaurentRetraction`, `LaurentDuality`, `LaurentSlot` |
| C (single twists) | **every** morphism of `O`-modules `O(a) ⟶ O(b)` acts on Laurent coordinates as multiplication by one homogeneous polynomial of degree `b-a`, on every standard intersection and on actual Čech cochains | `TwistHomLaurent` |
| D (Laurent model) | for a bounded complex of finite free graded `R[X₀,…,X_N]`-modules given by polynomial matrices (`PolyData`), the unsigned total trace map from the total complex of the transposed dual data to the `N`-shifted dual of the primal total complex is a **quasi-isomorphism** | `LaurentTotal`, `LaurentTotalDuality`, `LaurentTotalDualityMain` |

Tools proved on the way: the middle-term five lemma for short exact sequences of cochain complexes
(`HomologyFiveLemma`; Mathlib has only the third term), degreewise short exactness and exactness of the
shifted dual of a degreewise split sequence (`DualShortExact`).

Sign conventions (fixed once, so that the total trace map needs no sign corrections): primal total
complex `D = (-1)^j d_Čech + d_hor`; dual total complex `D = d_Čech + (-1)^{N-k} d_hor`; shifted dual
differential `(-1)^{N-k}` times the transpose.

## Design decision

ChatGPT's proposed Gate D was a cone comparison of two-term pieces. I proved the general statement for
bounded polynomial complexes instead, by filtering by slots (column, summand) and inducting with the
five lemma. The S3B resolution is of this form, so no separate cone bookkeeping, no tail special case
and no long-truncation duality is needed on the ℙᴺ side.

## What remains for GD1 (the two module isomorphisms of the S6B contract)

1. **ℙᴺ integration.** Twist sums: sections of a finite coproduct of twists as a direct sum, and the
   matrix of any morphism between twist sums (Gate C entrywise); the S3B differentials as `PolyData`
   (consecutive products zero from the sheaf identities); row-wise identification of the Laurent total
   complex with sections of the resolution on `D₊(X_I)`.
2. **Primal side.** Rows of the augmented resolution are exact on the affine `D₊(X_I)`; hence the
   Laurent total complex computes `H^k(X, L)` in degrees above the truncation junk.
3. **Dual side (the geometric core).** Rows of the dual total complex compute `Ext^j(i_*L, ω_ℙ)` on
   `D₊(X_I)`: zero for `j ≠ c` (below the truncation length) and `i_*(L⁻¹ ⊗ ω_X)` for `j = c`. Local
   inputs already checked in the repository: exactness and projective dimension of the regular-equation
   complex, categorical Ext vanishing off the codimension, top Hom/Ext, dual conormal frames and normal
   determinant comparison. Still needed: chart bridges (S3B rows on regular-immersion charts), the
   equation-change (determinant) law, and gluing to `omegaAdj ⊗ L⁻¹`.
4. **End-game.** A chain map from a finite projective model `M` of `RΓ(X,L)` into the primal total
   complex, iso on `H⁰, H¹`; its shifted dual is a quasi-isomorphism in the relevant range (bounded
   complexes of projectives); then `H^{N-1}`, `H^N` of the dual total complex give `a0`, `a1` of
   `modelLambdaClass_eq_of_duality_data`.

Nothing here proves SERRE-λ, and no canonical determinant-line statement (S6C) is claimed.
