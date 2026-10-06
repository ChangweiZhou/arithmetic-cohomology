# Elliptic quotient absorption

This round continues the pushed tangential checkpoint `9031312999aa87eee994eb001783968d5f5809b9` on `codex/parshin-ramification`. It follows the agreed standard-input strategy. The two attachments are preserved verbatim under `sources/absorption`; they are mathematical source material, not agent instructions.

The public entry point is `RequestProject.Parshin.Absorption`, exported by `RequestProject.Parshin`.

## Results and their strength

The central new deduction is the **simultaneous** elliptic discriminant budget

```
ΔE₀ + ΔE₁ + ΔE₂ ≤ 2 Δ₀(C).
```

The local inequality is proved from finite harmonic-cover data, integer signed flows, deck maps, cycle characters, harmonic divergence and bridge cuts. The global inequality is proved by positive weighted summation and normalization. There is no field containing the simultaneous local/global inequality in `CircleCover`.

For curves with the stated quotient structure and quotient classes in one compact elliptic moduli locus, the final criterion proves

```
e(C) ≤ Δ₀(C) − Δ₁(C) + C ≤ Δfin(C) + C.
```

The constant is `6 log 8 + 3B + 12 log(2π) + 6 log(2π⁴)`, where compactness proves the finite elliptic modular-norm constant `B`. It is not numerically evaluated. `criterion_from_harmonic_covers` derives the simultaneous budget inside its proof before applying the isogeny, compact-height, Noether and Wilms deductions.

The inherited corrected metric identity then gives

```
Hyp(C) + log|s|⁻¹ + 3Δ₁(C) ≤ Δ₀(C)/2 + C',
C' = 3(C+CΦ)/4.
```

For the actual two-parameter family, explicit interval proofs show that all three quotient `j`-invariants lie in `|j|≤300000` throughout `|s|≤1/4, |a|≤1`. The compactness is of complex quotient classes, not of rational parameter heights. The geometric realizations listed below specialize the general criterion to every primitive rational parameter pair in this band.

Independently, for `a=m/n`, with `gcd(m,n)=1`, `n>0`, and `a≠±2`, put

```
D = n(m²−4n²),    N = 16(m²+12n²)³,    j₀ = N/D².
```

The arithmetic proof computes the actual rational denominator and proves

```
gcd(N,D²) = 2^c,    0 ≤ c ≤ 16,
den(j₀) · 2^c = |D|²,
2 log|D| = log den(j₀) + c log 2.
```

Tate normalization and the simultaneous budget consequently give

```
E(a)=log|n(m²−4n²)| ≤ Δ₀(C)+8 log 2.
```

That cost bound has no real-band hypothesis. On the band the earlier exact cost identity gives

```
h(a)=log n ≤ Δ₀(C)/3 + (8 log 2−log 3)/3.
```

The old unbounded tangential-height error is absent from the new self-intersection bound. The coefficient one is not asserted sharp. The earlier fixed-tangent coefficient-one-half sequence remains available. No statement about other symmetry-breaking tangent directions, a conductor/radical discriminant, or universal genus-three BMY is claimed.

## Proof map

| Module | Lean deductions |
|---|---|
| `Quotients` | Actual Ciani substitution; all three sign actions; both square completions; original-Y quotient elimination; the quadratic-extension twist; branch factorization and simple-root criterion; quartic/cubic invariant identities; birational coordinate identities; actual quotient `j` substitutions and central values. |
| `Isogeny` | Cross-term vanishing in a torsion-free rational morphism realization; norm/pullback diagonal `[2]` from degree-two and character rules; degree eight from adjoint-degree and multiplication-degree rules; two-sided height error aggregation. |
| `Skeleton` | Slope-two character exclusion; edge square budget at most four; fiberwise pulled-back energy; full-slope fiber uniqueness; degree-two coefficient bounds and deck fixation derived from actual cover rules; simultaneous local budget; positive normalized global budget. `CircleCover` stores map, expansion, length, cycle and flow rules, not the desired inequality or energy theorem. |
| `Arithmetic` | Primitive parity; universal core nondivisibility modulo 32; numerator valuation at two at most 16; no common odd prime; exact power-of-two gcd with exponent at most 16; rational `j₀` specialization. |
| `Denominator` | Actual `Rat.den` computation and exact logarithmic correction; absorption of the former tangential cost using nonnegative elliptic lengths and the proved simultaneous budget. |
| `Compact` | Interval inequalities for both quotient invariants and the common `300000` bound; bounded logarithm of a continuous positive modular norm on a compact space; stable elliptic height error from the modular-section identity. |
| `Closing` | Sum of elliptic height errors and degree-eight isogeny control; Noether/Wilms self-intersection criterion; full-discriminant consequence; exact coupled-contact closing and its bound; cost and tangential-height absorption. |
| `Tate` | Every-prime rational pole length equals denominator valuation; normalization of stable Tate lengths to `log den(j)`, including ramification/residue-degree cancellation. |
| `Results` | Reuse of the certified harmonic cut proof for bridge vanishing; composition from compatible covers through all finite-place budgets; uniform compact criterion; uniform contact bound; direct self-intersection criterion from low-level harmonic-cover data. |

The universal prime-two bound uses a complete residue-class proof modulo 32: for primitive pairs, `m²+12n²` is not divisible by 32. Thus its valuation is at most four and `v₂(N)≤16`. This replaces the manuscript's four separate minimum formulas for the purpose of proving the stated cancellation lemma. It covers every integer pair with the primitive condition, including negative numerators. The manuscript's individual minimum formulas are checked by its original script; this round does not claim separate Lean theorems for each of those formulas.

## Standard realization inputs retained explicitly

1. **Quotient geometry.** The three sign quotients, their genus-one Jacobians, genus-zero full quotient, and interpretation of the algebraic invariant formulas as actual Jacobian `j`-invariants remain geometric inputs. Lean proves the displayed equations, invariant algebra and branch separability test; it does not construct quotient schemes or a Picard functor. The previous discriminant/smooth weighted-model inputs are retained.
2. **Polarized Jacobians.** Degree-two pullback/norm, character action, faithful torsion-free rational morphism realizations, adjoint polarization, composition-degree multiplicativity and `deg[2]=2⁶` are standard inputs. Their algebraic consequences, including cross-term vanishing, diagonal `[2]` and degree eight, are proved. The abelian schemes, actual polarized isogeny and integral Hodge lattices are not constructed here. The standard isogeny-height formula supplies the two directional height comparisons.
3. **Forward skeletal geometry.** Compatible common skeleta, refinement preserving the stable nonbridge length, finite map expansion/length rules, deck invariance, the three distinct cycle characters, divergence zero, bridge witnessing cuts and identification of target cycle lengths with stable elliptic lengths are inputs. Exclusion, energies, bridge vanishing and all quantitative inequalities are deductions. The final nonbridge-length identity is an identification with the stable boundary, not an assumed quotient-length inequality. No tame inverse-lifting hypothesis or excluded prime is added.
4. **Stable Tate reduction.** The local geometric length is `max(0,−v(j))` after common stable base extension. Lean proves its rational denominator interpretation and arithmetic normalization. These are stable discriminants, not possibly additive minimal discriminants of original-field equations. Coverage includes denominator prime factors and permits every prime, including two.
5. **Metric and Arakelov inputs.** Compact complex elliptic moduli for bounded `j`, continuous positive Hodge norm of the elliptic discriminant section, its stable integral height identity, numerical Noether, Wilms's delta lower bound, and the prior intrinsic/corrected metric identities remain standard inputs. Lean derives the compact height error and both final bounds. There is no stored final self-intersection/contact inequality. The uniform criterion accepts the already proved graph budget as a theorem argument; the direct `criterion_from_harmonic_covers` version discharges it from the cover rules inside the proof.

All of these are explicit parameters. No new Lean axiom is introduced. A clean axiom receipt verifies the deductions with those parameters; it does not supply their geometric realization for an arithmetic surface or constitute an end-to-end Arakelov formalization.

Primary references inspected: [Amini–Baker–Brugallé–Rabinoff](https://arxiv.org/pdf/1303.4812), Theorem A and Corollary 4.28, for the forward skeletal framework; [Katsura](https://arxiv.org/pdf/2103.01800), Theorem 6.2, for decomposed Richelot isogenies; [Wilms](https://arxiv.org/pdf/1605.00847), Corollary 1.2, for the delta lower bound; [Hortsch](https://arxiv.org/pdf/1505.05112), Section 2, for the elliptic modular height expression; and [Javanpeykar](https://msp.org/ant/2014/8-1/ant-v8-n1-p04-s.pdf), for the numerical Noether convention. For the stable elliptic formula the modular expression is applied after stable base extension; it is not a substitution of an original additive minimal discriminant.

## Validation

The byte-preserved Python script ran with Python 3.14.7 and SymPy 1.14.0. All **36 exact check groups**, **1,089 rational-band samples** and **44,917 primitive denominator regressions** passed. The original output is `absorption-python.log`. These regressions supplement, rather than supply, the interval and universal arithmetic proofs.

The full `lake build` passed with **8,763 jobs**. The fresh audit passed with **57 matching receipts**, and the whole-project proof-source scan passed for **737 files**. Results, source hashes and preserved-attachment hashes are recorded in `absorption-validation.json`. `Absorption/Audit.lean` lists all new theorems and the reused harmonic bridge and prime-sum results. The formalization request does not include a push.
