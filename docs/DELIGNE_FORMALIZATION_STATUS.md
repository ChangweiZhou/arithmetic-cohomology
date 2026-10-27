# Deligne, "Le déterminant de la cohomologie": formalization map

Reference: `docs/references/deligne_determinant_cohomology_en.tex`.

Scope:
- The algebraic parts D1–D6 are done on `codex/mumford-branch`.
- The analytic parts (§1.2–1.4, §5, §10, §11) belong to the separate "Jorgenson" agent and are
  not done here.

Status values:
- **general**: proved over a general base `S`;
- **Weierstrass**: proved only on the Weierstrass chart model, as a seed and regression test;
- **open**: not yet done.

| Paper | Target | Lean declarations (seed or general) | Status |
|---|---|---|---|
| §1.1 | `det` of finite projective modules and of two-term complexes; multiplicativity for short exact sequences | `Infrastructure/DetLine.lean` (`DetLine`, `gen`, `gen_change`, `iotaEquiv`); `Infrastructure/DetStep.lean` (`detStepS_gen`, `detStepZ_gen`, `detCongr_gen`); `Infrastructure/CechPointStep.lean` (LES of a point step) | free modules over a general ring; perfect complexes **open** |
| §1.1 | `det Rf_*` from a Čech model, independence of the model, base change | `UniversalWeierstrass/Lambda*.lean`, `BaseChangeIso.lean` (`lambdaBCIso`) | Weierstrass |
| §4 | Picard categories, `V(X)`, `det` on `V(X)` | — | open |
| §6 | `⟨L, M⟩`, norms `N_{D/S}`, symbols, Weil reciprocity, `⟨𝒪(D), M⟩ ≅ N_{D/S}(M)` | `Deligne.lean`, `NormLine.lean`, `NormMap.lean`, `DeligneSymbols.lean`, `WeilReciprocity.lean`, `DivisorNorm.lean` | Weierstrass |
| §7 | VAR2: `det Rf_*L ⊗ det Rf_*𝒪^{-1}` is a square root of `⟨L, L ⊗ ω⁻¹⟩` | `Infrastructure/Var2Step.lean` (`var2Up`, `var2Down`); `Var2Uniform.lean`, `DRRUniform.lean`, `DRRUniformY.lean` | Weierstrass: `𝒪(n·O)` and `𝒪(n·O − Q)` |
| §9 | `I_{X/S}c²`; Mumford `(det Rf_*𝒪)^{12} ≅ ⟨ω, ω⟩`; Theorem 9.9 | `C2.lean` (localized `c₂`), `Lambda.lean`/`Closing.lean` (Mumford, Weierstrass), `DRRIso.lean` … | Weierstrass |
| Problems 2.1–2.2 | additivity, exact sequences, semisimplification | — | open |
| §8 | higher relative dimension | — | optional, open |
