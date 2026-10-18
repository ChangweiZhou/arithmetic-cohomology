# Picard–Parshin: structural audit and a general genus-three Petri-excess mechanism

**10 October 2026.** Research audit against `ChangweiZhou/arithmetic-cohomology`, branch `codex/parshin-ramification`, head `a90fde76c228e781912286c002421a11226b58d8`. This note **does not invoke any special genus-three theorem of Robin de Jong**. General relative duality, determinant of cohomology, Deligne pairing, and relative GRR are explicitly permitted. This is a paper-level structural audit, not a new Lean build or an independently reviewed proof of the global Picard stable model.

## 1. Main verdict

The local calculation `2n+n=3n` is the specialization of a natural construction on **any stable genus-three family with generically nonhyperelliptic fibre**:

- The rank-three Hodge bundle `E=f_*ω` and rank-six bicanonical bundle `F=f_*ω²` give the Petri determinant `det(Sym² E → F)` and its effective divisor `I`.
- The cotangent defect of nodal fibres gives the thickness-weighted boundary divisor `D`.
- Relative GRR yields, at first-Chern-class level, `9 c₁(det E) = [I]+[D]`.
- A genuine **integral, metrized** refinement (not automatic from Chern classes) packages `I+D` as a ninth Hodge-line section. The Picard pencil constructs this section explicitly and verifies its orders without a universal modular-form theorem.

The **general obstruction** to coefficient-three saturation is the signed finite divisor `I−2D`. The Picard genus-two/elliptic separating node with a non-Weierstrass attachment has `I=2D`. Generic nonseparating nodes have `I=0<D`, while hyperelliptic reduction creates positive Petri contact even if `D=0`. These facts show both the mechanism and why the Picard answer cannot be promoted to an unrestricted genus-three bound without new estimates.

## 2. Universal determinant-line calculation

Let `f:X→S` be a proper flat Gorenstein family of connected stable curves of arithmetic genus three over a regular one-dimensional base. Assume its generic fibre is smooth and nonhyperelliptic; use relative duality and cohomology/base change to give locally free bundles

`E=f_*ω` of rank three and `F=f_*ω²` of rank six. Let `λ=det E`, `λ₂=det F`, and `K=⟨ω,ω⟩`.

The ordinary determinant-of-cohomology definition of Deligne pairing is

`⟨L,M⟩ = λ(LM) ⊗ λ(L)^{-1} ⊗ λ(M)^{-1} ⊗ λ(O_X)`.

Relative Serre duality supplies `λ(O_X)≅λ(ω)`, whence **integrally**:

`K ≅ λ₂ ⊗ λ^{-1}`.

The generically invertible geometric Petri multiplication `ν:Sym² E→F` has determinant `detν:λ⁴→λ₂` because `det(Sym² E)≅λ⁴`. Cancelling `λ` gives

`j_ν:λ³→K`, with zero divisor `I=div(j_ν)=div(detν)`.

Over a DVR its coefficient is a unit times `π^{length(cokerν)}`. Consequently:

`K ≅ λ³ ⊗ O_S(I)`.

This step is **an integral line-bundle statement** once the actual sheaves and geometric Petri map have been constructed. The cited general Deligne-pairing identity (Dolce 2022) is not a specialized genus-three theorem.

## 3. Independent GRR computation: the universal class

Let `κ=f_*c₁(ω)^2` and `D` denote the node-thickness divisor (including residue degrees). For the relative Gorenstein lci curve, the degree-two part of `ch(ω^m) Td(T_f^{vir})` is

`[(6m²−6m+1)/12] c₁(ω)² + [node correction]/12`.

After pushforward, this gives

`12 c₁(λ₁)=κ+[D]`,   `12 c₁(λ₂)=13κ+[D]`.

Eliminating `κ` yields

`c₁(λ₂)=13c₁(λ)−[D]`.

Since `I` is the divisor of a section of `λ₂⊗λ^{-4}`,

`[I]=9c₁(λ)−[D]`, i.e.

**`9c₁(λ)=[I]+[D]`.**

This is first a rational Chow/Picard-class identity. It **does not by itself specify a primitive integral rational section** of `λ⁹`, its scalar at primes 2/3, or any Hermitian norm. Upgrading classes to actual integral isomorphisms/sections is a separate nontrivial theorem. In the special Picard pencil this issue is bypassed by the explicit `Σ=3^{-18}Δ² Ω⁹`, whose local lattice orders must nevertheless be realized on the genuine stable model.

## 4. Three model degenerations: a falsification test for naive universality

**(A) Genus-two + elliptic separating node, non-Weierstrass attachment.** For node equation `UV=s`, `n=v(s)`, the two divided mixed bicanonical products are integral and form the missing independent directions. The local Petri matrix is `diag(1,1,1,1,s,s)`, so `ord I=2n`; the cotangent defect is `R/(s)`, hence `ord D=n`. Thus `ord(I−2D)=0`. Picard lies in this critical case.

**(B) Generic irreducible nodal plane quartic.** The special fibre is a (Gorenstein) integral nodal plane quartic `C₀`. By plane adjunction `ω_{C₀}≅O_{C₀}(1)`. The canonical multiplication is the quadratic-polynomial restriction `Sym²H⁰(O_{C₀}(1))→H⁰(O_{C₀}(2))`, an isomorphism: each side has dimension six and there is no quadratic polynomial in the ideal of a degree-four plane curve. By cohomology/base change, `detν` is a DVR unit, so `I=0`, while one node of thickness `n` gives `D=n`. Therefore `I−2D=−2n`. The finite mechanism has a *strict saving*.

**(C) Smooth hyperelliptic special fibre.** For a genus-three hyperelliptic curve, choose canonical basis proportional to `dx/y, x dx/y, x² dx/y`. Then `e₀e₂−e₁²=0` in `H⁰(ω²)`, so `ν` has a nontrivial kernel and is not an isomorphism. A DVR deformation with generically nonhyperelliptic fibre and smooth hyperelliptic special fibre has `D=0` but `I>0`. Hence `I−2D>0`. This is an explicit **obstruction to a universal local bound `I≤2D`**, though not by itself a counterexample to a global arithmetic inequality (other primes, metrics and discriminant costs may compensate).

If the genus-two attachment in (A) is Weierstrass, the simple distinct-vanishing-order proof used for Picard fails; extra Petri contact must be calculated, not assumed absent. At fibres with several nodes, Petri length is an invariant of the **whole fibre** and need not decompose as independent per-node contributions.

## 5. General signed defect formula: conditional integral refinement

Assume in addition that the class identity in §3 has been refined to an integral line comparison and an effective rational section `σ∈λ⁹` with `div(σ)=I+D` (this is a genuine hypothesis for general families, not a theorem extracted solely from GRR). Compose it three times with the canonical Petri line map:

`Ψ=j_ν^{⊗3}(σ)∈K³`.

Then **as finite divisors**

`div(Ψ)=div(σ)+3 div(j_ν) = 4I+D`.

For compatible adelic Deligne metrics, a normalized arithmetic degree identity has the shape

`3W=4 deg(I)+deg(D)−log||Ψ||∞+c`.

Subtracting the proposed thickness term gives

**`W−3(D+δ_F) = (4/3)deg(I−2D) −(1/3)log||Ψ||∞−3δ_F+c/3`.**

`c` is a metric/convention constant. The formula is conditional on actual integral sections, correct number-field degree normalization, and the chosen **ordinary** Arakelov/Deligne pairing; it does not identify the admissible Zhang self-intersection without its graph correction.

For Picard, the explicit section has `divΣ=3D`, and the actual Petri calculation predicts `I=2D`, so the finite `I−2D` term vanishes. The resulting direct formula

`W−3(D+δ_F)=−(1/3)log||Ψ||∞−3δ_F+c/3`

reduces the target inequality to continuity and nonvanishing of the actual Hermitian norm on `C_ε:Y³=X⁴+1+εX`, `0≤ε≤1`. A smooth compact **Picard** family supplies this control, but arbitrary arithmetic families need not.

## 6. Audit of prior overstatements

1. `9c₁(λ)=[I]+[D]` is a **class relation**, not a canonical equality of specific finite ideals. For Picard, explicit local bases and scalar normalization produce actual ideals at all places once the geometry is constructed. For general families this refinement must be proved and may require normalization factors at 2/3.
2. Equality of zeroth Fitting ideals **does not mean the underlying modules are isomorphic**. For `n>1`, `R/(s³)` and `(R/(s))³` have equal principal zeroth Fitting ideal `(s³)` but different annihilators.
3. The `μ₃` toric normalization at tame primes is a credible rigorous local argument, and the conductor `s⁴ S⊂ B` explains the loss of injectivity on the special fibre. The **global blowup normalization atlas, completed-stalk comparison, smooth component coverage, descent, and actual relative sheaves** remain unfinished in Lean. The isolated-branch mathematical note is not a kernel certificate. **Update, commit `a90fde76`:** `PicardCompletedIntegralClosure` now proves the actual conductor containment `s⁴S⊂image(B→S)` and annihilation of its image quotient, with a focused Lean audit. However, the `μ₃` grading/invariant identification, injectivity, and actual DVR-node normality are still open in Lean.
4. The complete arithmetic proof still needs the **actual** Deligne pairing and Petri map on the same model, with normalized metrics. `DeligneThreeNorms` proves a line-ratio identity, not continuity of that line ratio for the constructed Picard family. Do not silently set the Deligne/L² ratio to one.
5. Ordinary self-intersection of `ω` and Zhang's admissible self-intersection are different metrics/invariants. Converting between them introduces graph terms that may grow with thickness. The exact inequality must lock one convention.
6. A uniform bound on `I−2D` does **not** follow from the general algebraic GRR identity. It fails even locally at smooth hyperelliptic reduction; any universal arithmetic statement must also control hyperelliptic contact and global archimedean/field-discriminant costs.

## 7. Repository verification boundary

The shared branch `codex/parshin-ramification` was checked at head `a90fde76` (2026-10-10). Key modules: `PicardCompletedIntegralClosure` (actual conductor theorem, not normalization equivalence); `PicardNormalizationClosure` (five generators and special-fibre noninjectivity); `PicardInvariantNormalization` (graded normality conditionals); `PicardTheoremBFromStableModel` (basis-lifting and actual six-coordinate transport, **assuming geometric inputs**); `PicardDirectDeligneSection` (tensor cube and local orders on supplied lines); `DeligneThreeNorms` (intrinsic line-norm ratio); `Mumford.NodeCotangentDefect` and `SemistableBookkeeping` (actual local cotangent length); `DRR.Noether.Comparison` (metrized degree ledger with integral-isomorphism and metric hypotheses).

Remaining end-to-end goals are precisely: (A) a global proper stable Picard scheme with completed normalization compatibility; (B) genuine `f_*ω`, `f_*ω²` and `ν` on it; (C) the geometric Deligne determinant line comparison and the global integral `Σ/Ψ`; (D) the intrinsic adelic metrics and ordinary-versus-admissible comparison. No new Lean kernel build is claimed here.

## 8. Generalization research gate

Rather than proving another scalar identity, choose three **actual** arithmetic one-parameter genus-three families—(A) generic separating non-Weierstrass, (B) irreducible nodal plane quartic, (C) smooth hyperelliptic specialization—and prove their geometric Petri cokernel and nodal cotangent defect on one scheme/sheaf framework. The resulting excess `I−2D` is the invariant whose global arithmetic degree must ultimately be bounded. For genus `g≥4`, `rank Sym²E − rank F=(g−2)(g−3)/2`, so this square Petri determinant disappears; the natural replacement is a determinant of a canonical-syzygy/Koszul complex, with its Fitting and node-defect corrections. That higher-genus extension is a proposal, not a theorem proved by the Picard case.

### General references only

- Paolo Dolce, *Explicit Deligne pairing*, European Journal of Mathematics 8 (2022), https://doi.org/10.1007/s40879-021-00482-9 .
- Stacks Project, Serre normality criterion, https://stacks.math.columbia.edu/tag/031S .
- Grothendieck–Riemann–Roch and classical algebraic Mumford relations for stable curves (used only for the rational class computation; no special genus-three divisor formula is invoked).
