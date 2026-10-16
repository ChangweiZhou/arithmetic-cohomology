module

public import RequestProject.Faltings.Degenerating.Setup
public import RequestProject.Faltings.Degenerating.GraphGreen
public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Defs
public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Sharp
public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Printed
public import RequestProject.Faltings.Degenerating.Examples_Graph
public import RequestProject.Faltings.Degenerating.Examples_Asymptotics
public import RequestProject.Faltings.Degenerating.DefectBridge

/-!
# Degenerating curves assembly (Faltings 2021)

Thin assembly re-exporting the formalization of Faltings' "Arakelov
geometry on degenerating curves" (J. reine angew. Math. 771 (2021), 65–84):

* `Setup`: dual graph, `s_e = −log|t_e|`, edge weights, vertex measure,
  graph canonical divisor;
* `GraphGreen`: graph Green's function (named), `c(Γ) ≥ 0` (proved),
  homogeneity (proved), Lemma 6 (named, Zhang);
* `DeltaAsymptotics_Defs` / `_Sharp` / `_Printed`: Theorem 7 (named),
  sharp + printed lower bounds (proved), "δ bounded below" (proved);
* `Examples_Graph` / `Examples_Asymptotics`: the two §6 examples —
  graph identities verified, asymptotics deduced (matching the paper);
* `DefectBridge`: homogeneity of the non-loglog part (proved), fiberwise
  bridge to `MetricRelations.delta` (named, but REDUCED to the checkable
  `rel_F` hypothesis via `fiberDeltaBridge_of_relF`), loglog-defect
  identification (proved via `loglog_identified_in_defect` and
  `loglog_dominated_by_linear`), and the honest open-items ledger
  (`faltingsDefectOpenItems`, `defectObligations_status`).
-/
