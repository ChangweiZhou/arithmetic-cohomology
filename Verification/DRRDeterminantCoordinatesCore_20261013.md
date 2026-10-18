# Ordered finite determinant coordinates (2026-10-13)

IntegralDeterminantCoordinatesCore contains the exact original finite-frame
product, composition, reassociation and permutation declarations extracted from
IntegralDeterminantComposition. Statements, block orders and proof bodies are
unchanged. In particular the original Fin-indexed block exchange is proved to
have sign (-1)^(m*n), with all casts retained.

The producer and its ordinary audit passed in two source checks. All eight
reports use only propext, Classical.choice and Quot.sound. The five mathematical
prerequisites were reused without rebuilding; the shared 180-second/6500-MiB
limits were unchanged.

The original cone-composition module retains all imports and remaining bodies,
importing the extracted core atomically. This broad facade and the geometric
two-order determinant attachments remain uncompiled. The checked generic sign
formula alone does not identify any original geometric quotient permutation.
Detailed source bindings and terminal receipts remain local.
