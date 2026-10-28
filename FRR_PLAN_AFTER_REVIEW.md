# Consolidated plan after the detour reviews (2026-10-28) — APPROVED by the user (with decisions below)

Sources: FRR_DIRECT_ADJUNCTION_DESIGN.md, FRR_REVIEW_HORIZONTAL_INSERTION.md,
FRR_REVIEW_HCANONICAL_ROUTE.md. All sizes are estimates from reading sources.

1. Endpoint in line-bundle form (avoids Arakelov admissibility, 15–40k lines):
   ω enters as `omegaAdj C` with its residue metric; `omega_rel`, `eOmega`,
   `hcanonical` disappear. Statement: χ D = (D·D − κ_ω(D))/2 + χ 0 for every area
   density A (genus 0 included). Faltings' RR for the Arakelov metric is the case
   A = μ_Ar. Needs: chart independence of the complex adjunction map (1–3k, main
   risk, do first), residue norm on ω (0.3–0.6k), rewiring horizontal files
   (1–2k, mostly deletions), vertical/infinite steps (≈0.2k).
2. Horizontal adjunction, direct route: c′ = det Tr(β·ρω); archimedean half reuses
   the residue-pairing matrix (exists). Hard core: finite residue duality
   ρ(H⁰(E, ω(E)|_E)) = trace dual of O_E over O_K (Tate / Scheja–Storch for
   complete intersections), 5–11k lines. Cheaper restricted variant (locally
   monogenic E, Mathlib one-generator case) proves a weaker theorem — needs approval.
3. Horizontal insertion: reroute (~1.4k → ~0.5k lines); drop the unit-χ and paired
   detours; move b_E to a small module so adjunction work is unblocked.
4. hConnected from hGI (1–3k) via insertion sequence + compactness.
5. Continue repairing the remaining non-detour modules.

Detours explicitly avoided: Serre-trace cluster; Arakelov admissibility; fixed-point
definitions of A; canonical Weil divisors / UFD theory; Bergman positivity unless the
μ_Ar instance is wanted; Jorgenson spectral Green function; GAGA surjectivity.

## Decisions (user, 2026-10-28)
- Endpoint: LINE-BUNDLE FORM (ω = omegaAdj with its residue metric, every area
  density A). hcanonical / omega_rel / eOmega and Arakelov admissibility are dropped
  from the critical path; the divisor form may come later as a corollary.
- Finite residue duality: prove ONLY what FRR needs — the case of the horizontal
  primes E occurring in the proof (Cartier divisors on the regular LCI arithmetic
  surface, i.e. finite flat complete intersections over O_K, via the existing LCI
  atlas), and only in the form the product formula consumes (the norm/lattice
  identity span{c′}·DB·DW = 1, or just its norm if that suffices). The general
  duality theory is left to the DRR / Mumford branch.
