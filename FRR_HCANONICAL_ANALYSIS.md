# Is `hcanonical` satisfiable? (source-level analysis, not compiled)

Endpoint: `actualFaltingsRiemannRoch` (rr/FaltingsRRActualFinalAssembly03.lean), hypothesis
`hcanonical : actualRRCanonicalDivisorPresentation …` (rr/FaltingsRRActualCanonicalPresentationGlobal.lean:46–80,
local form in …CanonicalPresentationCore.lean:96–109).

## What it says
For every place w and every refined adjunction chart / point chart, the A-admissible Green metric on
O(omega_rel)|_{X_w} (scaled by exp(−2·omega_rel.2 w)) equals the residue metric of g_A on Ω_{X_w},
transported through `eOmega : O(omega_rel) ≅ omegaAdj`. The Green function g_A is the admissible one for
μ = A/vol (dd^c g = μ − δ, ∫ g dμ = 0); the residue metric is Arakelov's. The formalization is
internally consistent (same chart, same constant R on both sides).

## When it holds
Equivalent (mathematically) to: the residue metric of g_A is admissible for every w, plus existence of a
canonical divisor. By Arakelov's theorem (genus ≥ 1) this forces A = μ_Ar, the canonical (Bergman) measure.
For any other A, `hcanonical` is false for all omega_rel, eOmega, so the endpoint is vacuous for them.
It is NOT vacuous in principle: it applies to A = μ_Ar.

## What is missing to discharge it (rough size estimates)
1. Package the Bergman density as a `ComplexFibreSmoothAreaDensity` (needs strict positivity: base-point
   freeness of ω on X_σ). Existing: RequestProject/Archimedean/ComplexFibreCanonicalBergmanDensity.lean. ~2–5k lines.
2. Existence of a canonical divisor `omega_rel` with `O(omega_rel) ≅ omegaAdj` (Weil = Cartier on the regular
   2-dim scheme, matched to the repo's divisor-line construction). ~3–8k lines.
3. Chart independence (in absolute value) of `actualSectionDifferentialEquiv` across refined charts — the one
   real risk that `hcanonical` fails even for μ_Ar. Settle first. ~1–3k lines.
4. Arakelov's admissibility theorem for μ_Ar (Hodge theory on H¹, joint regularity/symmetry of g(x,y),
   ∂∂̄ on X×X). Dominant cost, ~10–30k lines.
5. `hConnected` from `hGI` (GAGA on H⁰(O) or branched covers). ~2–5k lines. No such lemma exists yet.
6. Genus 0 needs a separate route.

## Recommendation
Keep `hcanonical` as a hypothesis (it is the right object: a chosen canonical Arakelov divisor), but state
clearly that it pins A to the canonical measure, and add (later) a corollary specializing A := μ_Ar that
discharges it from items 1–4. Check item 3 first.
