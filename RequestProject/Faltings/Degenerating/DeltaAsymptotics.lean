module

public import RequestProject.Faltings.Degenerating.LocalDiscriminants
public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Lemma1
public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Lemma2

/-!
# Local discriminants + Theorem 7 — assembly (thin)

`LocalDiscriminants`: the local discriminant `|t_e|`, `s_e = -log|t_e|`,
  `|t_e| = e^{-s_e}`, the discriminant divisor `∏_e |t_e|`.
`DeltaAsymptotics_Lemma1`: Theorem 7 in local-discriminant coordinates —
  transport of the sibling's `s`-coordinate `Theorem7Data` (proved).
`DeltaAsymptotics_Lemma2`: the paper's p. 82 → p. 83 derivation — the
  midpoint expression equals `thm7RHS` (proved, modulo the named Lemma-3
  repackaging).

Complements the sibling's `DeltaAsymptotics_Defs/Sharp/Printed`,
`Examples_*`, and `MetricDefectBridge_*` (which work in `s`-coordinates).
-/
