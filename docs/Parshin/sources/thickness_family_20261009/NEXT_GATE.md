# Lean handoff: end-to-end thickness demonstration for the double-conic pencil

**Pinned source:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification` at `ce5739e17739718` when this iteration began. **Do not overwrite other agents' work.** This note is a task specification, not evidence that the tasks are already proved in Lean.

## Fixed theorem

For every integer `a >= 2`, let `C_a : (a+1)(XZ-Y^2)^2+a(X^4+Y^4+Z^4)=0`. On any number field over which `C_a` has stable semistable reduction, with all degrees divided by `[K:Q]`, prove the existence of a constant `C` independent of `a` and of further semistable extensions such that:

```
h_F(C_a) = (3/2) log(a+1) + O(1)
D_thick(C_a) = 13 log(a+1) + O(1)
delta_F_infty(C_a) = O(1)
W_Ar(C_a) = 5 log(a+1) + O(1)
W_Ar(C_a) <= (5/13) D_thick(C_a) + C.
```

This is a **family-specific thickness theorem**. It is not original Parshin (10), which uses contracted nodes and has an additional `D-R` term.

## Producer milestones

1. **One actual stable family**: weighted `Q=sW, W^2=-G` over `A1_s` and reciprocal `G+r^2 Q^2=0` near infinity; prove flatness, proper gluing, relative adjunction, and stable fibres over `P1_Q`. Reuse formalized `UNIT_CENTRE`, `PrymDoubleConic`, `Horikawa`, `Petri_branch`, `Picard` Jacobian and completion infrastructure.
2. **Singular-fibre census**: exactly four nonzero `t=s^2` values `1/2,-1/2,-1,-3/2`, with 2,6,1,4 nodes; all nonseparating and smoothing order one on the `s`-line. Reuse the exact script as certificates, not as a Lean axiom.
3. **Petri line**: identify `f_*omega` and `f_*omega²` as the actual cohomology sheaves; show determinant `s` in stable frames, no other zero. Prove `deg H=1` without relying on the sketched part of de Jong Proposition 9.6.
4. **Class degrees**: use standard Cornalba-Harris `9lambda=H+delta0+3delta1` and Mumford `12lambda=kappa+delta` (as named published inputs if mathlib does not contain these) to derive `deg(lambda)=3`, `deg(delta0)=26`, `deg(delta1)=0`, `deg(kappa)=10`, and `deg(kappa-3delta)=-68`.
5. **Uniform arithmetic height machine**: construct the classifying map `P1_Q -> Mbar_3`, pull back the integral model metric on Hodge and boundary line bundles, and instantiate the bounded metric-comparison theorem. The complex points `s_a=±sqrt(a/(a+1))` stay in a compact smooth locus; the p-adic model metrics are bounded on the proper analytic parameter line at finitely many exceptional primes.
6. **Exact parameter height**: prove `h(s_a) = log(a+1)/2` from the primitive irreducible polynomial `(a+1)T²-a` and `|s_a|_infty<1`; or use height functoriality with explicit O(1), keeping one common base field normalization.
7. **Numerical Noether**: connect actual Arakelov `W`, stable Faltings `h_F`, `D_thick`, signed `delta_F` in one convention. Then prove the coefficient `5/13` theorem, with a uniform remainder constant.

## Extra local regression (independent)

For `a=5^(2m)`, at any prime `q>=7` dividing `3a+1`, prove that the stable reduction is the `K4` four-line configuration with six nodes of thickness `k=v_q(3a+1)`. Then the actual local thickness is `6k log q`, and because `v2(3a+1)=2`, `3a+1` is coprime to 3 and 5, deduce

```
D_thick(C_(5^(2m))) >= 6 log((3*5^(2m)+1)/4).
```

This is strictly about thickness, NOT reduced node count. It is an independently valuable fallback if the full `D=26h(s)+O(1)` height adapter is delayed.

## No-go/stop criteria

- An abstract `h_F = 3h(s)+O(1)` premise is not an end-to-end Lean proof. It can be a named standard height-machine input, but label the resulting theorem conditional until its geometric adapter is constructed.
- Do not use plane bicanonical forms as stable Hodge bases at the double conic without the weighted-model comparison.
- Do not replace `D_thick` with a radical/conductor or assume invariance of **reduced** node count under ramified extension.
- Do not introduce more evaluation points: they are unnecessary for this thickness-family theorem.

**Current proof status:** the accompanying five-page mathematical note gives a paper proof using standard moduli height theory and explicit geometric calculations. Its SymPy verification is not a Lean kernel build, and no GitHub commit is made by this handoff.
