# Compile probes for the Dedekind-lattice determinant route

Standalone Lean files (not part of the `RequestProject` library; they are not built by `lake build`).
They test the questions of `docs/DRR_DETERMINANT_API_AUDIT.md`, section 5. Run one with
`lake env lean Probes/P3.lean` from the repository root (Lean 4.28.0, pinned Mathlib built from source).

| Probe | Question | Result (compiled) |
|---|---|---|
| P1 / P1b | f.g. torsion module over `𝓞 K` has finite length | **Step 1 compiles** (`exists_nonzero_smul_eq_zero`: a nonzero element kills a f.g. torsion module over a domain). Step 2 (finiteness via `𝓞 K ⧸ (a)` finite) needs `Mathlib.LinearAlgebra.FreeModule.IdealQuotient`, not yet built; step 3 is `Module.length_ne_top` given `Finite M` |
| P2 | `length (R ⧸ p^e) = e` | statement elaborates (needs `p ≠ ⊥`); **proof not attempted**: estimated 80–150 lines (simple composition factors `p^e/p^(e+1)`, or `coheight` of `p^e` in the ideal lattice) |
| P3a | `Module.Invertible R I` for `I : (Submodule R K)ˣ` | **compiles** (`inferInstance`) |
| P3b / P4 | nonzero fractional ideal is a unit of `Submodule R K`; nonzero f.g. `R`-submodule of `K` is invertible (Dedekind `R`) | **compile** (`isUnit_coe_of_ne_zero`, `invertible_of_fg_ne_bot`) |
| P3c | same for a lattice in an *abstract* `K`-line, given `K ≃ₗ[K] V` | **compiles** (`invertible_of_equiv`) |
| P5 | `finrank K (⋀[K]^(finrank K V) V) = 1` | **compiles** |
| P6 | wedge `⋀^a ⊗ ⋀^b → ⋀^(a+b)` as a bilinear map | **compiles** (`wedge`, `wedge_mem`) |
| P7 | `exteriorPower.map` of an equivalence is an equivalence | **compiles** |
| P8 | finite projective modules over `𝓞 K` have constant `rankAtStalk` | **compiles** |
| P9 | `p1OKModel` benchmark | not run: needs the full Mathlib + S4 build |
