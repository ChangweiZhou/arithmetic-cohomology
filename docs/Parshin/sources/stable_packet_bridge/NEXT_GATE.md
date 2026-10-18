# Acceptance gate — double-conic stable-packet adapter

Pinned repo: `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification@45a18bb2ccd976`.

**Already established in the new paper iteration (not yet Lean):** over the 5-adic field `Q_5(rho)` and `s in 5 R`, replace `UnitCentre` base fibres `(0,1,rho)` by `(0,1,1-rho)`. Each of the three stable hyperelliptic limit fibres is etale; exact resultants/discriminants have absolute norms `(1,1)`, `(21,819)`, `(21,819)` and are prime to five. For the same fibres the plane-to-stable algebra injection has matrix `J_b`, determinant `s^2/rho^2`, cokernel `(R/s)^2`. Product: determinant `s^6`, cokernel `(R/s)^6`. Thus discriminant ratio `s^12`. The actual quadratic frame adapter has det `s/rho` and the stable bicanonical evaluation has unit full-minor content; plane bicanonical evaluation into the stable target has full-minor content `(s)`.

**Lean gates:**
1. Materialize `R[z,W]/(Q_b-sW, W^2+G_b)` as an actual finite free rank-four algebra over a 5-adic DVR, including the special-fibre etaleness certificate. Do not assume a basis/rank as structure data.
2. Construct the ring injection `A_b -> B_b` from `z -> z`; prove `J_b` is its actual coordinate matrix in power/stable bases, coker `(R/s)^2`, and `disc(A_b)=s^4 disc(B_b)`.
3. Assemble the three-fibre product and prove coker `(R/s)^6`, `disc(A)=s^12 disc(B)`.
4. Construct the relative weighted complete intersection and actual `omega,omega^2` Hodge bases; identify plane-to-stable bicanonical adapter `det=s/rho`. Prove `I_6(E_st)=top`, `I_6(E_plane^B)=(s)` from *the actual evaluations*.
5. Compare the same 12 geometric evaluations at complex embeddings in one positive row metric, show `P_plane=|s|P_st` and a strictly positive stable limit. Then replace coordinate metric by actual Hermitian Hodge/Arakelov metric, retaining the frame transition and codifferent.

**Global research gate:** produce an independent one-sided estimate `H_hyp <= A R + B delta_F + C d(K)+D`, or even a positive linear lower bound for the four specified exponential-sequence radicals. Exact local determinant/codifferent conservation is **not** that bound.
