# Petri–Plücker: next single acceptance gate

**Objective remains the user's original question:** a bound on the finite hyperelliptic/Petri divisor height by contracted node support, Faltings delta and field discriminant, or an unconditional linear weighted radical bound for the four sequences. The thickness-weighted analogue is *not* accepted as a substitute.

## New proven mathematical input

For `C_a : (a+1)(XZ-Y²)² + a(X⁴+Y⁴+Z⁴)=0` and the already Lean-checked `UnitCentre` quotient packet (`rho²-rho+1=0`, `b=0,1,rho`), the complete geometric **pointwise Fubini–Study** Plücker norms in ranks 3 and 6 converge to positive finite limits as `a→+∞`. The bicanonical lower bound comes from the nonzero six-row determinant

```
rho*(rho-1) * (w0-w1) * product_{i<j}(zi-zj)
```

where the three `zi` are bounded roots of `H_0`, the two `wi` are bounded roots of `H_1`, and the final row is at `b=rho`. Both `H_0` and `H_1` are separable. This is a one-sided complex norm estimate, not yet a bound on the true **stable Hodge** metric or the cover-coordinate disc radii.

## Precise next theorem to construct

Over the fixed arithmetic base `Z[rho,A]` and its specializations `A=5^(2m)`, realize:

1. The already proved finite flat `UnitCentre` *plane* algebra packet as a Cartier divisor and its O(1)/O(2) evaluation morphisms on an actual projective plane family.
2. One comparison of its complete Plücker determinant **as a metrized line** to the intrinsic stable `det f_* omega` and `det f_* omega^2`, including the double-conic Petri index at 5, nodal thickness at other primes, and the codifferent of auxiliary ramified fibres.
3. Use the compact-core minor to control the **complex exterior-quotient norm**, after identifying the actual Arakelov/Hodge metrics with the continuous complex family. Retain `d pi` and the original multipoint Cauchy/Bergman disc-radius loss; do not infer a bound for this from the Fubini–Study bound without a comparison theorem.
4. Compute a fully signed global degree *without assuming* the target inequality in a data structure. The final reduced-node acceptance condition is

```
12 E_global <= D_thick + 3 R_contracted + 4 delta_F + field_cost + constant.
```

**Stop condition:** If there is a leftover positive multiple of `D_thick-R_contracted` or a positive net logarithmic codifferent/metric cost that lacks compensation, record the obstruction. An actual `hGlobal` hypothesis in the final theorem is not accepted as a producer.

## Separate arithmetic milestone

For `L_i(5^N)=(5^N-1,3*5^N+1,2*5^N+1,5^(N+1)+3)` define

```
E_N = sum_i w_i sum_{q>=7} max(v_q(L_i)-1,0) log q
E_S,N = sum_i w_i sum_{p in {2,3,5}} v_p(L_i) log p
R_N = sum_i w_i log L_i - E_N - E_S,N
```

The source table had `E_N=0` for `N=3,6,9,12,15,18,20`. This is sampling, not a universal assertion: at `N=7`, `7² | 5^(N+1)+3`; at `N=14`, `19² | 2*5^N+1`. A proof of a positive linear `R_N` bound needs an independent upper bound on `E_N+E_S,N` below the entire `13 N log 5` budget.

## Existing Lean work to reuse

- `UnitCentre/Content.lean`, `UnitCentre/Universal.lean`: actual split injection and unit maximal minors.
- `Petri_branch/Plucker.lean`, `Envelope`: complete maximal-minor ideals, Cauchy–Binet mass.
- `PetriTraceDuality/IntrinsicTrace.lean`: trace/residue pairing with explicit derivative (do not erase codifferent).
- `ThicknessErratum/Ledger.lean`: correct `D-R` and signed witness criterion.
- `PrymDoubleConic`, `Horikawa`: plane-to-stable Petri transition and index.

**Proof status:** New non-collapse lemma is a traditional complex-analytic/algebraic theorem with exact SymPy certificates; no new Lean kernel audit or repository push performed in this iteration.
