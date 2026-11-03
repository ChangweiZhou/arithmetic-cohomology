# Import compatibility of the checked harmonicity and multiplier producers

The first consumer combining exterior regularity with the individually checked canonical-unit harmonicity source exposed an automatically generated local topology-instance name collision. The two files had different dependency paths and generated the same internal declaration name.

This exact repair gives the local topology, measurability and Borel instances in the harmonicity and scalar L2 multiplier files unique explicit names. A byte comparison after removing only those names confirms that the mathematical statements and proof bodies are unchanged. Both audit files now explicitly co-import the actual exterior regularity source, so the combined environments are checked rather than only the separate producers.

Four successful focused checks and nine standard-only axiom reports verify the two repaired producer/audit pairs. The exact source union has 244 files: four replaced sources and 240 unchanged dependencies already on the Wentworth branch. The receipt records both replaced-source hashes and newly checked hashes, plus source-matched logs. The prior checkpoint remains preserved in commit history.

The proof scope is the [published local regularity, harmonicity bridge and L2 multiplication](WENTWORTH_LOCAL_REGULARITY_HARMONIC_MULTIPLIER_2026-10-11.md). Harmonic-germ attachment, multiplier coordinate covariance, exterior realization and real trace density remain separate consumers. The same one-thread, 6500 MB, 180-second-per-source and default-heartbeat limits were used; no hosted CI was requested.
