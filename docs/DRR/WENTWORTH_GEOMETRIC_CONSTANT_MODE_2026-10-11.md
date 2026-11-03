# Wentworth 2008 §3 — genuine constant-mode boundary kernel (2026-10-11)

Branch `codex/wentworth-branch`. This iteration reuses the geometric DtN
relation, Stokes/Green conservation, mixed symmetry, and dense real Haar boundary
domain. It does not overwrite the independently developed Fourier model.

## New proof architecture

1. Prove the original globally smooth constant scalar is harmonic for the
original positive scalar Laplacian by its chart Hessian formula, without
assuming an abstract boundary action.
2. Identify its original real Haar-`L²` trace with the genuine Fourier
zero mode through the existing compact-chart disk-field circle restriction,
trace-value congruence, and literal constant-one round disk trace.
3. This produces an ACTUAL original exterior DtN graph pair `(e₀,n)`.
Zero-normal-mean conservation gives `⟨e₀,Tw⟩=0` on the original dense
real domain. Original mixed Green symmetry yields `⟨Te₀,w⟩=0`; density
forces `Te₀=0`. Thus the original geometric graph contains `(e₀,0)`.
4. The canonical minimal graph closure still contains `(e₀,0)`. Testing the
genuine weak Robin defect condition against this pair proves
`⟨y,e₀⟩=0`.

The last identity is real mean-zero, not an unproved assertion about
all complex Fourier coefficients or about operator self-adjointness.

## Remaining critical obstruction

The `(-1)` adjoint deficiency of the real geometric DtN has now been
reduced to the real mean-zero sector. It is still necessary to prove
that a weak Robin defect belongs to the minimal closed graph
(`T.adjoint y = -y → y ∈ T.closure.domain`), using geometric
elliptic trace/normal regularity. The older boundary-value density theorem
does not supply normal trace convergence in the graph norm.
After this step, the closed-shift-range theorem gives full Robin
surjectivity. Fourier/DtN comparison and BFK/Quillen determinants remain
later, separate gates.

## Certification

This is source-level Lean proof construction with an explicit recursive
axiom audit consumer. There is no local Lean toolchain, and no pinned Lean
build or audit ran in this runtime. Do not mark any of these new
declarations kernel-checked. No Actions minutes consumed.
