# Actual integral row determinant map (2026-10-13)

The exact original row determinant declarations are isolated in
ExactRowDeterminantCore, importing the checked integral split and determinant
algebra directly. Original declarations and proofs are unchanged.

The producer and its ordinary audit passed in two source checks. Seven reports
use only propext, Classical.choice and Quot.sound. The checked endpoints include
the actual lattice-image equation and equality of rowDeterminantMap for any two
integral sections. These are equalities of the original integral linear maps.
All seven mathematical prerequisites were reused; none was rebuilt. The shared
180-second/6500-MiB limits were unchanged.

ExactRow retains every original import as a compatibility facade and imports the
new core in place of the moved declarations. That broad facade remains uncompiled,
as do the original geometric S6 applications and two-order graded comparison.
Detailed source bindings, recursive transfer evidence and receipts remain local.
