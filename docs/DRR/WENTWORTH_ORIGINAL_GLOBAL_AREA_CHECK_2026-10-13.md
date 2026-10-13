# Original global area measure check — 2026-10-13

The unchanged `ComplexFibreLineMetricLocalBounds`, `ComplexFibrePartitionChartSupport`, and `ComplexFibreGlobalAreaMeasure` producers now pass, together with a seven-endpoint ordinary recursive audit. All reports use only `propext`, `Classical.choice`, and `Quot.sound`.

On the actual complex fibre of a projective flat relative curve with smooth one-dimensional generic fibre, the results provide weighted local graph bounds and compact-patch Rellich, genuine compact smooth coordinate cutoffs from the existing finite frame partition, and the original finite Borel area measure. This measure is the finite sum of pushforwards of the partition-weighted restricted plane measures through the actual inverse charts. The audit checks its finiteness, nonnegative-integral formula, and total-mass formula.

The measure retains the explicit genuine partition and positive smooth area-density data. No partition independence, Faltings probability-measure identification, or Arakelov/Quillen normalization is inferred.

The three producers took 5.599, 4.129, and 4.900 seconds; the ordinary audit took 35.551 seconds, within unchanged 180-second/6500-MiB limits. All 123 retained prerequisite families were recursively qualified; no prerequisite compiler invocation ran. The complete project closure has 127 modules including the audit. The original producer bytes already match Wentworth `950b82e7e3c0b09978c85790e485623282b47a07`.

Subsequent global chart integration/positivity, real exterior trace-density/range, and original geometric continuation attachment remain separate source-validation gates. This does not prove an H1 graph-core theorem or determinant gluing. Earlier broad compatibility facades remain uncompiled, and no full-branch build is claimed.
