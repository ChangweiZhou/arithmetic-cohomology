# Next gate: from super-logarithmic radical growth to linear-in-N growth

**Pinned context:** `codex/parshin-ramification@28fedc63b3960c`, `main@f1df98525e832a`. No repository mutation claimed.

## Achieved in this round (paper-level)

The original four sequences at x=5^N have pairwise disjoint prime support outside S={2,3,5}. Each gives a coprime triple X+Y=Z with min(P(X),P(Y),P(Z))<=3. Stewart--Yu (2001), Theorem 2, therefore gives

    R_N >> (log N log log N)/(log log log N),

and the repeated moving-prime excess obeys

    E_N <= 13 N log 5 - c (log N log log N)/(log log log N)

for an effectively computable c>0 and sufficiently large N. Along N=2^k, an elementary order-of-5 argument gives R_N >= [k(k+1)-2] log 2. Theorem 1 of Stewart--Yu yields the optional weaker explicit 39log N-117loglog N-O(1).

**Proof provenance:** Theorems 1 and 2 are external published mathematical theorems. The arithmetic specialization and inversion are in PARSHIN_MOVING_PRIME_ITERATION.md. The Python verifier checks only finite exact arithmetic; no Lean build has been run for this round.

## The next one-sided theorem must be substantially stronger

- Prove E_N <= (13 log 5-eta) N for an eta>0, or equivalently R_N >= eta N (apart from a fixed-S O(log N) correction).
- A more modest but meaningful intermediate theorem would be R_N >> N^alpha for some fixed alpha>0, an enormous jump relative to known estimates. Avoid relabeling another algebraic ledger as this bound.
- Analyze known tools with their exact hypotheses (primitive-divisor methods, S-unit subspace theorem, p-adic linear forms, modular methods); do not confuse controlling a fixed prime or the largest prime factor with controlling the total repeated-power mass at moving primes.

## Lean producer priorities

1. Formalize gcd(A_i 5^N,B_i)=1 and the four actual primitive triples; prove their outside-S radical factor matches rad_S(L_i).
2. Formalize the pairwise resultant/gcd certificates and the elementary cyclotomic order ladder for N divisible by 2^k.
3. Represent Stewart--Yu as an explicitly cited imported mathematical hypothesis/theorem interface until a genuine theorem producer is available. Do not declare an axiom merely to brand the final result kernel-certified.
4. Keep Petri/Pluecker and actual stable Hodge lattice as separate geometric tasks. The latest StablePacketBridge focused Lean receipt proves only coordinate matrices and separability certificates, not metrized arithmetic comparisons.

## Failure test

A proof that only bounds valuations at 2,3,5; constructs unit maximal minors; or rewrites the determinant line via the product formula **fails** the original question. Its missing moving-prime, reduced-node or archimedean contribution must be displayed explicitly.
