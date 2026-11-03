# Wentworth joined proof development — forward + reverse, one branch

**Canonical write branch:** `codex/wentworth-branch`.
**Historical reverse alias:** `codex/wentworth-reverse-sweep` (fast-forwarded to unified head).
**First real merge:** `0e36a91e3fe9d0d6e2f8c866f8d4cf951b9d7b89`, with **two parents**:
forward `a04abe8c11606c1addb63e36e4e5d345a82b04e9`
and reverse `42013aea6cc5f9b869ef38dd9ff5247751887adb`.

The unified merge preserved **all 25 reverse Lean modules and 6 reverse docs** and the forward branch's existing geometric exterior operator results. There were no overlapping file changes. Subsequent forward/reverse work should be committed to this ONE canonical branch; do not create a fresh divergent branch, run hosted CI, or rewrite its history.

## New proof slices on the merged head

### Forward toward Corollary 3.6

- `WentworthForwardRealGraphCore.lean`: uses the ORIGINAL signed Haar Fourier basis, real projection and jointly summed graph series to prove that projected finite Fourier graph polynomials are dense in the **real maximal |D| graph** (both value and derivative in H×H). This is a true H¹/graph-core statement, not ordinary L² density.
- `WentworthForwardJumpHalf.lean`: derives the numerical `det_zeta(2|V|)/(2π) = 1/2` from the exact zero-mode zeta scaling and classical Riemann zeta special values, *which remain explicit inputs*. Neither the actual trace-class perturbation nor spectral determinant construction is hidden here.

**Next forward obstruction:** the original harmonic exterior domain is known dense in real boundary L² and its minimal closed graph embeds in `|D|+B_real`, with `B_real` the actual bounded self-adjoint geometric defect. This does NOT establish H¹ graph-core density. Prove for each actual real cosine and sine Haar mode a sequence of original exterior-harmonic traces whose value converges to that mode AND whose DtN image converges to `|D|mode + B_real mode`; alternatively construct exact mode lifts. Only then can graph equality/essential selfadjointness follow. Follow with the true nuclear trace-class remainder and the actual jump determinant/length limit of Cor. 3.6.

### Reverse toward Lemma 5.2 / Proposition 5.1

- `WentworthReverseFayBanachDivision.lean`: uses Mathlib's ACTUAL Banach-valued `AnalyticAt.exists_eq_sum_add_pow_mul` at order 1 to construct an analytic quotient from a vanishing Banach-valued Fay family, with one local norm bound. The compact-function-space corollary bounds this quotient at ALL spatial points simultaneously.
- The earlier reverse chain `WentworthReverseFay49` -> `WentworthReverseAnalyticFamily49` -> `WentworthReverseMassFromBounds53` -> `WentworthReverseNormal58` already separates Fay's finite Laurent algebra, moving-domain DCT and normal anomaly.

**Next reverse obstruction:** construct the original A-period-normalized abelian differential plumbing family as an analytic map into a *Banach space of holomorphic functions on a smaller fixed disk*, with normal convergence from Fay's two-variable expansion. Identify the negative-branch zero specialization with the actual differential germ. That discharges the Banach analytic hypothesis, which is NOT a consequence of separate analyticity of each coefficient alone. Then attach the real-volume Jacobian/Arakelov canonical measure to the numerical Hermitian density; finish the other metric anomaly terms (5.4), (5.6), (5.7).

### Common contact: Corollary 3.6 -> Proposition 5.1

- `WentworthForwardReverseJumpBridge.lean` proves that the *multiplicative* forward statement `det' N_t / length(γ_t) -> 1/2` implies the *logarithmic* reverse hypothesis `log(det' N_t / length(γ_t)) -> -log 2`, by continuity of log at a nonzero point. The new `logQ_prop51_from_forward_jump_ratio` composes this with BFK, disk square determinant and anomaly to obtain the exact `-c0/6` degeneration constant conditionally.
- This is a **proof-interface contact**, not the discharge of geometric Corollary 3.6 or Proposition 5.1. Their respective spectral and Arakelov producer gaps remain open.

## Certification and usage

These new Lean modules are **uncompiled source candidates**, not kernel-checked results. They have no custom `axiom` or `sorry` declarations, but that alone does not establish elaboration or a standard-only axiom report. The dedicated `WentworthUnifiedFocusedAudit.lean` imports only the new critical-path producers and requests their recursive `#print axioms` outputs for later focused checks. No GitHub Actions were triggered.

**Primary source:** Richard Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces. I* (2008), §3 Corollary 3.6, §4 Lemma 4.9, §5 Proposition 5.1. https://math.umd.edu/~raw/papers/bose.pdf
