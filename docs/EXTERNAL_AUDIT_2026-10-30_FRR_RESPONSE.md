# External audit (2026-10-30, relayed by the Jorgenson session): FRR response

The audit covers three branches: Faltings, DRR–Mumford and Jorgenson. Its Faltings
findings agree with FRR_CRITIC_REVIEW.md, and no finding shows a false theorem.

| Audit item | Our roadmap item | Status |
|---|---|---|
| F1: κ_ω independent of the presentation (omega_rel, eOmega) | M0(b) corollary from RR; M2 (Cartier divisor for ω exists) | M0(b) running |
| F2: divisor-level, not metrized line bundles; descent under principal divisors and isometries | M5(b)(c)(e)(f) | planned; needs M2–M4 |
| F3: A, P, ν0 still free; need canonical μ_Ar, P-independence, determinant normalization | M3, M5(g), M5(d) | planned |
| F4: Codex native construction vs our signed-divisor norm | Codex is out of tokens, so codex/faltings-branch is frozen and this branch is the single Faltings owner. Pieces ported from Codex are already identified with ours by theorem (A3/R3 frame identities). Codex's own unported endpoint is not a consumer. | resolved by ownership; no further obligation unless something imports Codex's endpoint |

Shared interfaces:
- **Dualizing line and pairing metrics.** We produce `ArakelovOmegaMetric` (d2, rr/FaltingsIfaceOmegaMetric.lean, in progress) and `ArakelovPairingSpec` (d1). μ_Ar (M3) is the canonical area density that the Jorgenson bridge consumes.
- **Normalization acceptance test (§5.4).** We join it. Our conventions are pinned in M6 (rr/FaltingsHeight.lean): (i/2) vs 1/2π, deg Ô_K = 0 and the ½ log|d_K| term.
  - Jorgenson's Quillen convention: det′^{−1/2} on det H⁰ ⊗ (det H¹)⁻¹.
