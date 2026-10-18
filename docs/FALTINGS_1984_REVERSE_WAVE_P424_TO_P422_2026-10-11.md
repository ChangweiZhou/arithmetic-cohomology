# Faltings 1984 reverse iteration: p.424 → p.422 (2026-10-11)

Branch: `codex/faltings-branch`. The 74-assertion register is `docs/FALTINGS_1984_POST_RR_ALL_ASSERTIONS_2026-10-11.md`. We reversed from the paper's last mathematical assertion toward Theorem 8 and Riemann–Roch. The checked source is Faltings, *Calculus on arithmetic surfaces*, printed pp.422–424.

## Actual mathematical work, in descending source order

### Z21, p.424: comparison with finite fields and number fields

`FiniteFieldSquareCoverContrast.lean` proves for EVERY finite field F that the quadratic map t↦t² on affine rational points has at least half of target points in its image:

  2 · #{x² : x∈F} ≥ #F.

It proves the at-most-two-preimages fact by factorization (x−z)(x+z)=0, then double counts fibres. This gives a concrete finite-field point-count witness, not a claim about the same prime/divisor Dirichlet density as the arithmetic-surface theorem. The closed-point Chebotarev comparison on finite-field curves and the number-field comparison remain OPEN. Do not mark the full remark proved.

### Z20, p.424: strict exponent separation and complete integer range

`DivisorZetaCoverDensity.lean` already supplied the strict inequality

  μ · (μd+1−g')/(m r) < (d+1−g)/r

from d>0, μ≥1, μ²<m, r>0 and the weak Riemann–Hurwitz bound g'−1≥m(g−1). The new `DivisorZetaAllResidueDegrees.lean` constructs the exact finite set I_m={μ∈ℕ:1≤μ,μ²<m}, proves membership in both directions (using μ≤μ²), and applies the existing pole lemma for ALL such integer degrees, not an arbitrary incomplete finite set. It also derives the exact finite weighted divisor partition by degree.

### Z19, pp.423–424: the exceptional-cover count and chosen lifts

`DivisorZetaInfiniteResiduePartition.lean` constructs the actual equivalence between the exceptional divisor subtype and the sigma-disjoint union of its exact-degree fibres, hence a nonnegative infinite tsum identity by ENNReal Tonelli.

**Essential correction**: a base divisor may have several cover lifts with DIFFERENT residue-field degrees. Partitioning by 'all degrees of possible lifts' is not disjoint and can overcount. `DivisorZetaSelectedLiftDegrees.lean` explicitly chooses ONE admissible cover-divisor witness for every exceptional base divisor, proves the chosen cover image and small-degree condition, then partitions by the chosen degree. No false uniqueness of lifting degrees is assumed.

The remaining original-geometry gates are constructing base/cover effective divisors, recovering the base divisor from a chosen lift, the true degree-`μ` residue field, the weight projection `(L',E')=μ(L,E)`, and Theorem 8 convergence/positive residue on the actual quotient modulo perpendicular (−2) curves. The ENNReal-to-real Dirichlet summability bridge remains OPEN.

### Z18, p.423: actual proper bad-image locus

`QuadraticBadImageLocus.lean` treats a concrete finite map `t↦t² : P¹→P¹` and the degree-two monic linear system `f(T)=T²+aT+b` in characteristic !=2. If BOTH x and −x (x≠0) belong to the divisor of f, subtraction gives 2ax=0 hence a=0. Conversely a=0,b=−1 has roots ±1, and a=1 gives a point outside the bad locus. Thus the bad-image collision locus in coefficient space is EXACTLY the proper hyperplane a=0; no properness assertion is assumed.

This is ONE explicit case, not Faltings's general higher-genus proper algebraic subset. The missing general statement requires the incidence variety of same-fibre point pairs, independent evaluations of sections, the strict dimension estimate and proper projection to the linear system. That is the NEXT actual geometric target for Z18.

### Z17, p.423: degree d' = μ d

`ClosedPointResidueDegree.lean` proves [κ(E'):K]=[κ(E'):κ(E)]·[κ(E):K] from Mathlib's finite-dimensional field tower law. The original finite morphism of curves must furnish the tower `K→κ(E)→κ(E')`; no abstract field algebra is being substituted for its scheme-level construction.

### Z16, p.423: pole and infinitude of irreducibles

`IrreducibleDivisorPoleReverse.lean` derives the irreducible-series positive residue ρ/z0 from the full Theorem 8 residue ρ>0, a positive finite degree-zero vertical factor z0>0, the original divisor factorization, and the vanishing renormalized reducible series. It also derives infinitude of the irreducible index type: a finite set produces a finite sum of continuous exponentials, whose renormalized residue at a finite abscissa must vanish.

The ACTUAL divisor factorization and negligible reducible series are source predecessors, not proved by this module; no irreducible positive pole is assumed.

### Z15, p.422–423: strict lower-degree gap and reducible density

`ReducibleDivisorPoleGap.lean` derives: for d≥2g and 0<j<d, a low-degree Clifford/Serre bound h0max(j)≤g when j<2g and high-degree RR bound h0max(j)≤j+1−g when j≥2g imply h0max(j)≤d−g, strictly below full pole numerator d+1−g. From local boundedness of each smaller-degree zeta, a finite product-convolution and a positive main simple pole it derives density zero for reducibles. The proof explicitly bounds products and finite sums; it does not assume density zero.

The original generic-fibre Clifford/Serre statements and real-series convergence need attachment.

### Z14, p.422–423: convolution majorant is now an OUTPUT

`DivisorZetaReducibleConvolution.lean` defines degree-d reducibility by existence of a nontrivial split D=A+B of positive generic degrees, chooses one split per reducible divisor, proves the chosen-pair map is injective (since addition recovers D), and uses weight multiplicativity to derive the ENNReal weighted inequality. It then constructs an equivalence between ordered positive pairs and the sigma disjoint union indexed by every 1≤j<d. Nonnegative Tonelli gives the FULL source degree convolution:

  Σ_{reducible, deg D=d} w(D)
     ≤ Σ_{1≤j<d} (Σ_{deg A=j}w(A))·(Σ_{deg B=d−j}w(B)).

The inequality, degree partition and sum interchange are derived. Remaining source producers: construct the original semistable effective Arakelov divisor monoid modulo the (−2)-curve relation; attach degree-additivity and height-weight multiplicativity; then compare real and ENNReal series at the source convergence abscissa. The height/additivity formulas must NOT be axiomatized as an arbitrary zeta majorant.

## Scope and verification firewall

These are **nine new/extended source-only Lean modules**, not nine fully discharged paper theorems. No `lean` or `lake` exists in this runtime; GitHub Actions minutes have previously been reported exhausted. Thus the Lean code is committed as WIP, **not kernel-verified**; source scans reveal no `sorry`, `admit` or custom `axiom` declarations, but this is not a typecheck.

Focused audit: `RequestProject/Verification/FaltingsReverseWaveP424Audit.lean`, which imports each new module and prints axioms of the endpoints. The pinned Mathlib manifest revision was checked for the named key imports, including `Mathlib.Topology.Algebra.InfiniteSum.ENNReal`; no CI jobs or full-root build were triggered.

## Next iteration (continuing backwards)

**First new original-paper obligation: Z13, Theorem 8's genuine global positive pole**, followed by Z12–Z10. The current `DivisorZetaGlobalPole.lean` provides a conditional Tannery argument but assumes a UNIFORM summable envelope across divisor classes. Faltings's p.421–422 Gaussian *minimum-height lower bound* alone does NOT bound the total section-lattice zeta mass uniformly in each class. A real producer must combine: (i) the original degree-zero arithmetic class/Mordell–Weil lattice and its negative-definite height form, (ii) a class-INDEPENDENT section-count or lattice covolume bound, (iii) the Dirichlet K-unit orbit quotient and finite-index correction, and (iv) positive one-class leading residue. Do not infer (ii) merely from (i), and do not add a field hUniform as though that were already a geometric theorem.

Only when the focused modules typecheck and these original-geometry bindings are supplied may Z14–Z21 be counted fully discharged in the 74-item register.
