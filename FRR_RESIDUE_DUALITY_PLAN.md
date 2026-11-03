# Finite residue duality for FRR — plan, minimal statement, status (2026-10-28)

Scope (per FRR_PLAN_AFTER_REVIEW decisions): prove only what the horizontal adjunction
product formula needs, for the horizontal primes E of the proof. General Grothendieck/Tate
duality is left to the DRR/Mumford branch.

## 1. What the consumer needs

The consumer is `actualRRHorizontalConstant_canonical_restriction`
(`rr/FaltingsRRHorizontalAdjunctionProductFormula.lean`). It uses the scalar `c` only through
three facts:

1. `c ≠ 0`;
2. `hfinite`: `log N(DB) + log N(DW) = −Σ_w mult_w · log‖σ_w c‖`
   (this is `originalAdjunctionCanonicalScalar_logNormProduct`);
3. `hmetric`: `‖σ_w c‖ · V_w⁻² = QW_w · QB_w` (this is the open `sorry`).

**Minimal statement.** For c′ := det(Tr_{L/K}(β_i · ρ ω_k)) the consumer needs only the
norm/log form of (2), i.e. |N_{K/ℚ}(c′)| · N(DB) · N(DW) = 1. It follows from
span{c′}·DB·DW = 1 by copying `FaltingsRRHorizontalAdjunctionFiniteLog.lean:89–150`
(about 60 lines).

The norm form is not cheaper to prove. Given the easy inclusion Bᵛ ⊆ ρ(W), the norm identity is
equivalent to the lattice equality ρ(W) = Bᵛ: the index of Bᵛ in ρ(W) is 1. So the duality input
is exactly the following.

> **(N1)** ρ(H⁰(E, ω(E)|_E)) = Bᵛ := traceDual_{O_K}(B) inside L, where B = Γ(E, O_E) and
> L = K ⊗ B (a number field, because E is integral).

The equality can be checked after localizing at each prime 𝔭 of O_K, with A = O_{K,𝔭} a DVR.

**Simplification found.** Design note 2 said "only c′/c ∈ O_K". The two inclusions of (N1) are
proved separately, so the global Serre scalar c is not needed at all:
- the easy half Bᵛ ⊆ J⁻¹B is built;
- the hard half is reduced to the Artinian socle lemma (built) plus plumbing (§3).

## 2. Mathematical route (all elementary; no Koszul complexes, Ext, or CM theory)

Setting: A is a DVR with uniformizer π, K = Frac A, and L/K is finite separable. B ⊂ L is an
A-order that is free over A. It has a **global** complete-intersection presentation
B = A[X_σ]/(f_ι), with ι ≃ σ, and J = det(∂f_i/∂X_j) ≠ 0.

1. **Easy half:** J·Bᵛ ⊆ B (`mul_jacobian_mem_span`).
   It uses the diagonal element δ = det Δ ∈ B ⊗_A B, which is killed by the diagonal ideal and
   has μ(δ) = J, together with `traceContract_eq`.
2. **Generic fibre:** in L ⊗_K L, δ = (J ⊗ 1)·e, where e = Σ d∨_k ⊗ d_k (`eq_mul_diagIdem`).
3. **Noether bound:** if y·Bᵛ ⊆ B, then J⁻¹y ∈ B.
   - Z := Σ (y d∨_k) ⊗ d_k lies in B ⊗_A B, and its image in L ⊗ L is (y ⊗ 1)·e.
   - Take m minimal with b := π^m J⁻¹y ∈ B. If m ≥ 1, then b·δ = π^m Z in B ⊗_A B, using that
     B ⊗_A B → L ⊗_K L is injective (B is free).
   - Reducing mod π gives b̄·δ̄ = 0 in B̄ ⊗_A B, where B̄ = B/πB.
   - Step 4 then gives b̄ = 0, which contradicts minimality.
4. **Fibre injectivity:** on the Artinian ring C = B̄ ⊗_A B = B̄[X]/(f̄), the map λ ↦ λ·δ̄ is
   injective (`eq_zero_of_smul_psi_det`). The proof:
   - Nakayama gives u with u(x) = 1 and u·(X − x)^{N+1} ∈ (f).
   - Koszul exactness of X − x holds over any ring (`koszulExact_X_sub_C`).
   - Cramer's rule shows that det of the transition matrix is independent mod (g)
     (`det_sub_det_mem`).
   - The monomial socle Π X^N ∉ (X^{N+1}) gives λ = 0 (`eq_zero_of_smul_det_mem`).
5. **Lattice step:** (1) and (3) together give Bᵛ = J⁻¹B (`mem_traceDual_one_iff`). The proof
   shows that I = J·Bᵛ satisfies I ⊆ I², by reflexivity of lattices, and then applies Nakayama.

**Global presentation (L3b).** The design assumed localized chart presentations. A *global* one
over A = O_{K,𝔭} exists, so the algebra needs no localization:
- Choose an affine open U of X_𝔭 containing the finitely many closed points of E over 𝔭.
  Since X is projective, U can be chosen inside a standard open of an LCI chart.
- Choose generators of the chart ideal that generate it at those points (the conormal module is
  free over the semilocal ring).
- Shrink U to D(s) and add Z with sZ = 1.
- Then U ∩ E = E_𝔭, and B_𝔭 = A[X, Z]/(g, h, sZ − 1). The Jacobian changes only by the unit s.

## 3. Lean modules

| module | content | status |
|---|---|---|
| `FaltingsRRResidueDualityDelta` (≈380 lines) | traceContract_eq, exists_diffMatrix, diagonalElement_*, mul_jacobian_mem_span (easy half), commutes_of_adjoin_eq_top | **built** (fixed 9 errors) |
| `FaltingsRRResidueDualitySocle` (≈300) | koszulSubmodule, det_updateRow_mem_of_mem_koszul (Cramer), det_sub_det_mem, coeff_eq_zero_of_mem_span_X_pow, **eq_zero_of_smul_det_mem** (socle / Wiebe lemma) | **built** |
| `FaltingsRRResidueDualityKoszul` (≈250) | KoszulExact, of_equiv, option step, **koszulExact_X**, translateEquiv, **koszulExact_X_sub_C**, constantCoeff_translate_symm | **built** |
| `FaltingsRRResidueDualityFibre` (≈130) | exists_sub_one_mem_mul_pow_eq_zero (Artinian Nakayama), **eq_zero_of_smul_psi_det** (step 4) | **built** |
| `FaltingsRRResidueDualityLattice` (≈200) | exists_basis_of_isLattice, traceDual_traceDual_of_isLattice, **mem_traceDual_one_iff** (step 5) | **built** |
| `FaltingsRRResidueDualityIdempotent` (≈110) | diagIdem, traceContract_mul_diagIdem, eq_of_traceContract_eq, **eq_mul_diagIdem** (step 2) | **built** |
| `FaltingsRRResidueDualityTate` (todo, 500–800) | DVR theorem (statement below) assembling 1–5 | **todo** |
| `FaltingsRRResidueDualityDet` (todo, 200–400) | ρW = Bᵛ ⇒ span{c′}·DB·DW = 1 via `detIdeal_dual_mul`, then the log-norm form | todo |

### Tate module: remaining pieces and sizes

Target theorem:

```
theorem traceDual_eq_jacobian_inv [IsDiscreteValuationRing A] (B : Subalgebra A L)
  [Module.Finite A B] (hspan : span K B = ⊤)
  (φ : MvPolynomial σ A →ₐ[A] B) (hφ : Surjective φ) (e : ι ≃ σ) (f : ι → MvPolynomial σ A)
  (hker : RingHom.ker φ = Ideal.span (range f)) (hJ : (φ (jacobianMatrix f e).det : L) ≠ 0) :
  ∀ c, c ∈ traceDual A K (1 : Submodule B L) ↔ (J : L) * c ∈ 1
```

Remaining pieces:
- **(a) Easy half on B, ~120 lines.**
  - Write δ as a finite sum Σ a_k ⊗ d_k.
  - Commuting in L ⊗ L: `diagonalElement_commutes` plus surjectivity of φ, then
    `commutes_of_adjoin_eq_top`.
  - Apply `mul_jacobian_mem_span` with s = 1.
- **(b) 1 ∈ Bᵛ, ~30 lines.** B is integral over A and A is integrally closed, so Tr(B) ⊆ A.
- **(c) Lattice and basis, ~80 lines.**
  - `IsLattice K (1 : Submodule B L)` from Module.Finite and span.
  - A free A-basis d of B and its K-basis extension.
  - Injectivity of B ⊗_A B → L ⊗_K L via `Basis.tensorProduct`.
- **(d) Fibre plumbing, ~250 lines.**
  - Λ := B ⧸ 𝔪B and C := Λ ⊗_A B. C is Artinian: it is finite over the field A/𝔪.
  - μ := multiplication, and ψ : Λ[X] → C, X ↦ 1 ⊗ x.
  - ker ψ ⊆ (f̄) via `MvPolynomial.algebraTensorAlgEquiv` and `Algebra.TensorProduct` lTensor
    kernel (right exactness).
  - T := Δ.map θ, with θ : P ⊗ P → Λ[X], p ⊗ q ↦ C(φ̄p)·map q. Check ψ(det T) = image of δ and
    f̄ = T(X − x̄).
- **(e) Noether bound (step 3) and assembly, ~150 lines.**

Then:
- **L4/L5:** `FaltingsRRResidueDualityDet`, as in the table above.
- **Geometry:** L2, L3b and L3c (design doc §3) are independent of this algebra; estimates
  unchanged (L2 0.8–1.5k, L3b 1–2k, L3c 0.5–1.5k). L3b is simplified by the global
  presentation above.

**Revised estimate for the hard core L3a:** about 1.4k lines built plus about 0.7–1.0k to go.
The design doc estimated 2.5–5k.
