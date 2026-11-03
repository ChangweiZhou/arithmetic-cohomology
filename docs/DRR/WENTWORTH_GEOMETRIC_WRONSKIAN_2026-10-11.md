# Wentworth §3 — actual geometric Wronskian

Uses the ORIGINAL periodic and round-annulus bilinear Green
identities. For two smooth harmonic fields the skew flux
 W_t(u,v) = ∫₀²π (u ∂ₜv - v ∂ₜu) dθ
is constant through a harmonic collar. The Haar-L² producer
retains e^t and the exact 2π normalization. This applies to
TWO actual real smooth harmonic exteriors of the original
compact complex fibre via the earlier geometric collar
harmonicity theorem.

NEXT: Construct real decaying harmonic annular Fourier modes
exp(-|n|(t-b)) e^{inθ} and derive the per-mode transport
q_n(b)=exp(-|n|(c-b))q_n(c) for
q_n(t)=coeff_n(-∂ₜu-|D|u). Then establish the outer
normal estimate; the Wronskian by itself does not make
Q_geom a bounded operator on boundary L².

ALSO: Previous WentworthRoundDiskSobolevTrace duplicated
roundDiskTrace_mem_absDDomain and innerNormalTrace_mem_absDDomain
already in WentworthSmoothDiskDtN and
WentworthCollarSmoothDomain. Their canonical theorems are
reused; only the new disk-normal orientation bridge remains.

SOURCE ONLY. No Lean/lake locally, no CI or axiom receipts.
Do not treat these new theorem bodies as kernel certified.
