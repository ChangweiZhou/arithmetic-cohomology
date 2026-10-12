# Checked narrow ancestor imports

Four independent source checks passed with the official Lean 4.28 runtime,
6500 MiB virtual-memory cap and 180-second per-source bound. The genuine Lake
setup and exact source/configuration hashes are bound in the adjacent receipts.

The only source changes replace each umbrella Mathlib import with the explicit
imports needed by its existing mathematical body. The body after removal of
import lines is byte-identical to commit 75619a573c7f8494b2861f87d2785b04ceb84e9c.
The H0 source also explicitly imports Adjunction.Whiskering, which its first
narrow check identified as necessary.

- H0Sections: 8.505 seconds; peak virtual memory 4,256,552 KiB.
- MayerVietorisBridge: 2.726 seconds; peak 4,199,424 KiB.
- P1Laurent: 2.147 seconds; peak 3,915,468 KiB.
- P1Scheme: 18.457 seconds; peak 4,425,756 KiB.

All four sources import only official Mathlib inputs. No project descendants
were rebuilt or accepted by this checkpoint. The unchanged mathematical bodies
remain intact. This infrastructure repair makes smaller recursive-audit import
closures possible; it does not itself close Wentworth's domain-regularity,
trace-density, determinant-gluing, or bosonization gaps.
