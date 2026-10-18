# Faltings iteration — original Green O(p) and repeated-point jet

**Date:** 2026-10-12  
**Existing branch:** `codex/faltings-branch`  
**Starting inspected head:** `bb495b36`  
**Verification policy:** no Lean compilation, no Lake, no GitHub Actions run, no new branch.

All ten newly added Lean source files are **UNVERIFIED drafts (U)**. They have been committed for subsequent source review and a separately authorized focused check. Existing checked antecedents retain their own source-bound receipts; importing one does not certify a new consumer. A repository-tree/static source scan confirmed the ten files exist, all their `RequestProject.*` imports resolve in the current branch, and no `sorry`, `admit`, or `axiom` declarations were introduced. That static scan is NOT a Lean compiler result.

## A. Global Green attached to actual original O(p) fibres

- `RequestProject/RelativeCanonical/SectionCartierDualGreenOffPoleNorm.lean`: on a smooth separated complex curve, the **already checked intrinsic off-pole dual comparison** yields a canonical Green Hermitian core on the actual dual sheaf point fibre. Its norm is `|c_intr(s)| G(p,q)`; the genuine global canonical section has intrinsic coordinate 1. The original Cartier local dual coordinate is **derived** to be the original local equation evaluation times `c_intr`, rather than imposed as a norm-descent axiom.
- `RequestProject/Archimedean/ComplexFibreOriginalOffPoleGreenDualMetric.lean`: specializes the above with the **original normalized global multiplicative Green function** and proves an off-pole C-infinity squared weight in its canonical section trivialization.
- `RequestProject/RelativeCanonical/SectionCartierCanonicalDualZeroLocus.lean`: the original canonical dual section vanishes on complex geometric point fibres **exactly at the pole**, using the genuine original scheme point ideal and the already checked off-pole coordinate.
- `RequestProject/Archimedean/ComplexFibreOriginalGreenPoleOffPoleAgreement.lean`: matches the *intrinsic* off-pole norm to the independently constructed *positive smooth regularized Cartier* coefficient on a true punctured pole neighborhood, for **every original O(p) dual-fibre vector**. The local coefficient is proved smooth and positive through the pole by the imported original Green construction. This is stronger than merely comparing canonical-section lengths.
- `RequestProject/RelativeCanonical/CartierGeometricPointDualGreenIsometry.lean`: the original evaluation-preserving ideal/dual fibre pairing is **exactly norm-multiplicative** using the reciprocal original Green weights, also at the divisor zero. Thus the metric on O(p) is genuinely the Hermitian dual of the constructed ideal metric.
- `RequestProject/Archimedean/ComplexFibreOriginalGreenDualPointwiseMetric.lean`: one original pointwise family of Hermitian cores with the regularized pole core at p and intrinsic Green core elsewhere; the actual original global canonical-section norm is asserted to equal G(p,q) for all original complex points q, with the pole value 0.

**Precise remaining smooth-descent gate:** prove the formula of the preceding punctured-pole agreement is transported to **arbitrary affine neighborhoods and holomorphic frames**, including coordinate-change covariance of the pole regular part and the common-refinement continuation at p. A piecewise family of fibre norms plus one positive smooth principal chart does not, in isolation, discharge every geometric atlas/smooth-section compatibility requirement. The canonical genus-normalized area (rather than an arbitrary supplied positive smooth area) also remains a distinct geometric input.

## B. Genuine repeated-point quotient for original determinant insertion

- `RequestProject/Archimedean/ComplexFibreOriginalFirstJetSurjection.lean`: builds the **actual original affine structure-sheaf** first-jet map `J_p(s)=(s(p),d_z s(p))` from original algebra evaluations and the previously checked Kähler derivative. Its surjectivity is proved from the actual Cartier generator t and the geometrically nonzero derivative t'(p); any (a,b) is represented by the original section `a+(b/t'(p))t`.
- `RequestProject/Archimedean/ComplexFibreOriginalFirstJetExactKernel.lean`: uses the original principal point ideal and Leibniz to prove `ker J_p=m_p²`, not just an abstract model's degree-two vanishing.
- `RequestProject/Archimedean/ComplexFibreOriginalFirstJetQuotient.lean`: applies the first isomorphism theorem to yield the **actual doubled-point quotient** `Γ(W,O)/ker J_p ≃ₗ[ℂ] ℂ×ℂ` and dimension 2, with its kernel identified with the original square ideal.
- `RequestProject/Archimedean/ComplexFibreOriginalPointConormalJet.lean`: restricts the original derivative to the actual point ideal `m_p`; from jet surjectivity, proves it is onto and its kernel is precisely `m_p²`. Thus the actual conormal quotient `m_p/m_p²` has a derivative coordinate and dimension 1. The repeated-point graded quotient has true local dimensions 1+1, rather than two unrelated point evaluations.

**Remaining insertion gate:** construct the original sheaf-level exact sequences for `O(D)`, `O(D+p)`, `O(D+q)`, `O(D+p+q)`, identify the coincident `p=q` quotient sheaf with the above length-two jet and conormal filtration, prove two-degree filtration squares in the independently constructed original complex, and apply `DRR.InsertionMaps.FiltrationTwoTerm.canonicalInsertionMap_filtration` including its degree-one signs. Transport that equality to the true arithmetic `DRR.Divisor.arithmeticInsertion` under relevant base change, then calculate the original Green/residue norm of its true quotient determinant. **No adjacent-swap theorem, theta descent, or arithmetic RR endpoint is claimed here.**

## C. The other paper endpoints remain global-geometric, not local consequences

- **Riemann–Roch (Theorem 3):** after the original determinant insertion and theta/Abel–Jacobi descent, still needs vertical-component finite-field RR/adjunction, infinite-place metric scaling with Faltings normalization, full original divisor decomposition and principal-relation invariance. The earlier `NoetherToRRReverse` is a conditional consumer only.
- **Noether (Theorems 6–7):** the local cotangent/node defect and finite determinant arithmetic are separate from the **global** canonical Mumford section, cotangent complex gluing, orders on the original family, integral descent and the exact archimedean delta/eta normalization. Do not equate a local node length or Picard-class identity with global Noether.
- **Divisor Dirichlet series (Theorems 8–9):** the original integral H0 and unit-orbit quotient are already present, but need an actual effective-Cartier-divisor/section correspondence (with exceptional vertical components), original Green/L2 lattice norm, fixed-class unit-quotiented pole and covolume formula, class summation and uniform Hodge/Jensen bounds. The covering theorem also needs geometric pullback/pushforward, bad-image dimensions and projection/Riemann–Hurwitz. Local lattice packing and ideal-class residue do not prove these.

## Acceptance

This iteration changed the **uncompiled proof frontier**, not the kernel-checked completion status of Faltings's major theorems. It did not launch agents or run compilation. A later authorized typecheck should bisect these ten new modules starting with the general original duality/jet primitives, then the global Green specializations, without modifying source proofs solely to silence an import/resource failure.
