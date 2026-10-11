# Sixth scan (11 Oct 2026): mechanisms, Deligne-pairing forms, extension to M₃

**Scan points.**

| Branch | Commit |
|---|---|
| `codex/parshin-branch` | `11216b4a` |
| `codex/parshin-ramification` | `4ca6432e` |
| `main` | `db0e1ab0` |
| `codex/faltings-branch` | `e28876b0` |
| `codex/drr-branch` | unchanged, `e921b52c` |
| `codex/wentworth-branch` | unchanged, `7630d571` |
| `codex/mumford-branch` | unchanged, `19840b75` |

**What changed since the last push.** The Parshin branches have no new commits since `MECHANISM_STATUS_2026-10-11.md`. Main has five new commits (`eabdefc5` … `db0e1ab0`).

**Scope.** This record does the three-step exercise for everything since the fifth record (N21–N25) that has not had it yet, with labels N26–N38.

**Method.** No Lean was compiled. Tags: [repo] stated in the repo; [checked] recomputed here; [derived] derived here.

---

## Step 1: mechanisms

**N26. Petri support obstruction** (`4babe40d`, `19a13530`; our `PETRI_SUPPORT_CERTIFICATE`) [repo]
- On the parameter ring, the ideals (a) and (1 − 4a⁴) are jointly the unit ideal, and b^n ∉ (a) for every n.
- The homogeneous identity v⁴ = 4u³·u − (4u⁴ − v⁴) holds.
- The three stable-source witnesses stay conditional on the stable-lattice identification.

**N27. Ciani quotient switching and the full-parameter budget** (`653eecc3`, `f9c5ccc0`) [repo]

`selected_full_parameter_thickness` (CianiFullThickness/Consumer.lean:31) concludes 12h < 3D₀ + 94 and W + D₁ < 2D₀ + 192, from these hypotheses:

| Hypothesis | Statement |
|---|---|
| `hiso` | h ≤ Σᵢ heᵢ + ½ log 8 |
| `hheight` | 12heᵢ = log den jᵢ + Aᵢ |
| `hmod` | Aᵢ ≤ log(1 + \|jᵢ\|) + 14 |
| `hfinite` | Σ log den jᵢ ≤ 2D₀ |
| Noether | 12h = W + D₀ + D₁ + δ − 12 log 2π |
| δ lower bound | δ ≥ L3 |

Two caveats:
- The switched group {1, τ, alt, τ·alt} also needs `hfinite`; this is unstated.
- The description in `26af41d6` claims more than the theorem: it is conditional on the inputs above.

**N28. Néron / Klein-four integral sandwich** (`4a04f034`, `2f06bfac`) [repo]
- From the norm identities, which enter as structure fields: 2·L ⊆ (image of the three elliptic Hodge lattices) ⊆ L.
- So the quotient is killed by 2, and its length is at most length(L/2L).
- The κ₂ step in `517c29dc` omits a −v₂(v) term.

**N29. Double-conic compensation** (`764dd5b8`, `1db60712`) [repo, checked]
- Exact ledger: H_odd(a) = D0_odd/8 − ½ log 2 − ¼ log(1 − 1/4a⁴) − v₂(a) log 2.
- Rational version: Λ/4 − J + B₂ = H_odd − D_odd/8, with B₂ ≤ −½ log 2.
- Pell points show the constant 1/4 cannot be improved.

**N30. Yuan–DGH** (`c3fbbaf1`, `76ff1679`, `e7ae2d03`) [repo]
- Zero-sum pairing: Φ_n*Θ = Σ nᵢ² pᵢ*ω_a − 2Σ_{i<j} nᵢnⱼ Δᵢⱼ.
- Translation identities: κ*Θ = 24ω_a − π*N and q₁*⟨L,L⟩ = 128Θ + 384π*N; the fibre degree is 96.
- Big-diagonal degeneration: λ_min = O(t²).
- Complete-curve obstruction: deg_B(Δ₀ + Δ₁ − 3λ) = −3λ·B.
- Cubic-unit test: f_n = t³ − nt² + (n−1)t + 1 gives zero denominator budgets and unbounded height.

**N31. Arakelov versus admissible metric** (`8106df99`) [repo, checked]
- ⟨ω_Ar,ω_Ar⟩ = ⟨ω_a,ω_a⟩ + Σ ε(Γ_v) log Nv.
- For a genus-1 / genus-2 bridge of length ℓ: g_μ(v₁,v₁) = 4ℓ/9, g_μ(v₂,v₂) = ℓ/9, K = v₁ + 3v₂, so ε = 5ℓ/3.

**N32. Tangent separation** (`8bd2e007`) [repo]
- The average Abel–Jacobi projector is I/3.
- Good region: a set of point pairs of probability at least 1/3 has squared singular value at least (3 − √5)/2.
- At a smooth hyperelliptic central curve, the transverse weighted deformation has stationary periods and endpoint determinant −(q − p)²/(8u(P)u(Q)).

**N33. Corrected Arakelov ledger** (`5e54f8b5`) [repo]
- W = (4/7)(G + Φ_∞) + B_fin, with B = ε + (4/7)φ = 12λ − δ.
- Graph bound: 0 ≤ B ≤ (13/14)δ₀ + (17/7)δ₁.
- Exact B values: loop 2ℓ/7, bridge 17ℓ/7, two parallel edges 2L/7 + 12r/7.

**N34. Endpoint jets and plumbing** (`e4ee9358`) [repo]
- Second-order jet: J₂ = Wr. Boundary identity: (det ν/s²)|_{D₁} = ε·J.
- Third-order jet: Wr′(P) ≠ 0 at a Weierstrass point.
- 5-adic family: v₅(J₂) = m and v₅(J₃) = 0, so a unit third jet does not bound contact.
- Plumbing: uv = s with u ↦ −u, v ↦ −v gives the quotient UV = s², and h = w·(unit) in that frame.

**N35. 2-torsion incidence** (`4ca6432e`, on `parshin-ramification` only) [repo]
- Criterion: C is hyperelliptic ⇔ some [P − Q] ∈ J[2] with P ≠ Q.
- First-order obstruction: ρ_ij = (aᵢ − aⱼ)dx/((x − aᵢ)(x − aⱼ)), with div ρ_ij = Σ_{k≠i,j}W_k − Wᵢ − Wⱼ. [checked]
- The incidence function satisfies H_ij = unit·h. Channels split as 28 = 10 + 15 + 3, and only the 10 M–M channels have been computed.

**N36. Prym mixed triple plus pair** (`c66f6b6f`, on `parshin-ramification` only) [repo]
- Universal minor −(a₁−a₆)(a₁−a₇)(a₁−a₈)(a₂−a₃)(a₂−a₆).
- It is a unit with no separation hypothesis on the exterior roots.

**N37. DRR: metrized determinant line on the actual fibre** (main, `ac571bfb` … `db0e1ab0`) [repo]
- Actual H⁰ and H¹ metrics, the latter via harmonic representatives.
- DetH = det H⁰ ⊗ (det H¹)^∨, with the L² norm and the spectral factor exp(−ζ₁′(0)/2).
- Twelfth-power defect (`complexFibreIntegratedDeterminantMetrized`…`Line12_defect_eq_deriv`): m5NormDefect(spectral, L²) = 6·Re ζ₁′(0), independent of the generator.
- Area scaling c: the defects are −6h⁰ log c (L²) and −6·constantTerm·log c (spectral). M2 is essentially closed.
- Constant line-metric scaling d: the pairings scale by d, the unitaries act by (√d)⁻¹, and the closed graph of ∂̄ is transported.
- Harmonic conjugate H·conj(a) is locally analytic; this is a step toward the H¹ Serre/GAGA comparison.

**N38. Faltings Green convention** (`e28876b0`) [repo]
- Fixed: the code now sets G_F = exp(−green), and the measure and metric are declared as supplied.
- Not fixed: `green` is still not tied to the Laplacian equation.

**Status change, Picard gate B** [repo]: `PicardNodeWeierstrass/Normality.lean:41 completed_node_integrallyClosed` is on parshin-branch. Its hypotheses are s ≠ 0, s ∈ 𝔪, 2 a unit, and R a complete local PID. Its proof was repaired during consolidation (`4d0087d4`). Status documents still list it as open.

---

## Step 2: Deligne-pairing forms

Notation:
- λ = det f_*ω and K = ⟨ω,ω⟩.
- P = λ₂ ⊗ λ⁻⁴ carries j_ν, with div = H̄ + 2D₁.
- Ξ = j_ν ⊗ 1_Δ ∈ λ⁹, with div Ξ = H̄ + D₀ + 3D₁.
- On H̄: Kausz's Λ ∈ λ²⁸, with div Λ = 3ξ₀ + 8ξ₁ + 8δ₁.

**2.1 N27, N28 (Ciani).** For each elliptic quotient Eᵢ, the elliptic Mumford isomorphism λ_{Eᵢ}^{12} ≅ O(Δ_{Eᵢ}) gives `hheight`: 12heᵢ = log den jᵢ + Aᵢ, where Aᵢ = −log‖Δ(τᵢ)‖ + const.
- The isogeny J → ∏Eᵢ compares λ_C with ⊗λ_{Eᵢ}. N28 bounds the integral index: the quotient is killed by 2, giving `hiso` with ½ log 8.
- So on the Ciani locus, λ_C^{12} has, up to the isogeny correction, a section ⊗Δ_{Eᵢ} whose zeros lie only in the boundary. [derived]
- This is how the Ciani route avoids the no-go: on M̄₃, λ is not in the span of the boundary classes. On the smooth Ciani locus the isogeny is étale in characteristic 0, so 12λ ≡ Σ Δ_{Eᵢ} rationally, and each Δ_{Eᵢ} lies in ∂M̄₃. That locus therefore contains no complete curve [derived].

**2.2 N29 (double conic).** Ξ|_B = c·a·(4a⁴ − 1)²·(X∧Y∧Z)^{⊗9} on the line B. As divisors on B, 8H|_B ~ Δ₀|_B, and the product formula gives the exact ledger.

**2.3 N30, N31, N33 (admissible pairings).** Every statement is an identity of adelic Deligne pairings on the universal curve:
- ⟨Δ_GS, Δ_GS⟩ = (7/4)⟨ω_a,ω_a⟩ − Σφ (Zhang, g = 3);
- ⟨ω_Ar,ω_Ar⟩ = ⟨ω_a,ω_a⟩ + Σε;
- W = (4/7)(G + Φ_∞) + B_fin;
- Yuan's pullbacks κ*Θ, q₁*⟨L,L⟩ and Φ_n*Θ, all in terms of ω_a and N = π_*⟨ω_a,ω_a⟩.

**2.4 Kausz form of N33** [derived, checked].
- **On H̄.** G = 0, since the Gross–Schoen cycle is torsion for a Weierstrass base point [lit]. Then identity (I) reads W = (2/7)ξ₀ + (10/7)ξ₁ + (17/7)δ₁ − (3/7)Σlog‖Λ‖ − δ + c. The coefficients equal the exact B values of N33.
- **Off H̄.** G = (7/3)H + (7/4)(D₀/3 + 3D₁ − B_fin) + (archimedean terms).
- **GIT class.** With G′ := 28λ − 3δ₀ − 8δ₁:
  - Kausz gives G′|_{H̄} = O(2ξ₁);
  - 28H̄ + δ₀ + 12δ₁ = 9G′;
  - (T) ⇔ G′ ≤ (19/3)δ₀ + (4/3)δ₁.
- **Normal bundle of H̄.** On curves in H̄: N_{H̄} = −(1/28)ξ₀ + (4/7)ξ₁ − (3/7)δ₁.

**2.5 N32 (tangent separation).** The endpoint mixed determinant is a local expression, along H̄, of the normal direction N_{H̄} = O(H̄)|_{H̄}. Near H̄: log‖Ξ‖ = log|a| + (9/28)log‖Λ‖ + (boundary terms). The metric normalization is open.

**2.6 N34 (endpoint jets).** Wr ∈ (P*ω)^{⊗3} ⊗ (det f_*ω)⁻¹, of class 3ψ − λ on M_{2,1}. The repo's `separating_boundary_restriction` gives (9λ − δ₀ − 3δ₁)|_{Δ₁} = 3ψ_P − λ_M − δ₁|_M. So J₂ is the restriction of H̄ to Δ₁.

**2.7 N35 as a theta-null product** [derived; the counts are checked by brute force].
- On a hyperelliptic curve with vanishing even characteristic η₀, the 28 classes satisfy t_ij = [Wᵢ − Wⱼ] = η_ij − η₀, where η_ij = Wᵢ + Wⱼ is odd.
- Equivalently, t ∈ {Wᵢ − Wⱼ} ⇔ q_{η₀}(t) = 1, because Arf(q + e(t,·)) = Arf(q) + q(t).
- The counts: an even q has exactly 28 nonzero x with q(x) = 1. For fixed t ≠ 0, exactly 16 of the 36 even η₀ have q_{η₀}(t) = 1.
- So on the level-2 cover M̄₃[2] the incidence divisor of a fixed t is H_t = Σ_{η₀ even, q_{η₀}(t)=1} H̄_{η₀}, with 16 components.
- Each θ[η₀] vanishes to order 2 on H̄_{η₀} on the Torelli image, and only one even theta-null vanishes at a general hyperelliptic point [lit]. Hence ∏_{16} θ[η₀] is a weight-8 form with divisor 2H_t + (boundary), and H_t has class (16/36)·H̄ = 4λ − (boundary).
- The repo's local result H_ij = unit·h is the statement that, near the separating boundary, H_t and H̄ share a component.

**2.8 N37 (left side of DRR).** For L on a smooth complex fibre:
- ‖·‖_Q^{12} = ‖·‖_{L²}^{12}·exp(−6 Re ζ₁′(0)), so m5NormDefect = 6 Re ζ₁′(0);
- under area scaling c, the Quillen generator changes by c^{constantTerm/2}.

This is the λ_π(L) side of λ_π(L)^{12} ≅ O(Δ) ⊗ ⟨ω,ω⟩ ⊗ ⟨L, L⊗ω⁻¹⟩⁶. The right-hand side (Deligne metrics, the Arakelov Green function), GAGA, integrality and the Mumford isomorphism are not supplied (M4–M8).

---

## Step 3: extension to all of M₃

| Mechanism | Holds on | All of M₃? |
|---|---|---|
| N26 parameter obstruction | the double-conic parameter ring | no; the stable-source version is conditional |
| N27 Ciani budget | the Ciani locus (Klein-four automorphisms), all rational parameters | no; needs the isogeny to ∏Eᵢ |
| N28 Néron sandwich | Klein-four quotients | no |
| N29 compensation | the double-conic line | no |
| N30 Yuan–DGH identities | universal curve over M₃ | yes, as identities; they give lower bounds only |
| N31 ε comparison | all stable curves | yes |
| N32 tangent separation | every smooth curve (averages); the endpoint determinant at hyperelliptic centres | yes for the averages; the transverse statement is local along H̄ |
| N33 ledger (I) and the B bound | all of M̄₃ | yes; the bound on G + Φ_∞ is open |
| 2.4 class identities (G′, N_{H̄}) | Pic(M̄₃) ⊗ Q, given Cornalba–Harris | yes, at class level |
| N34 jets | Δ₁ (separating Weierstrass attachments) | no; restriction to Δ₁ |
| N35 2-torsion incidence | M̄₃[2], 16 theta-null components per t | yes as divisors; it detects H̄, with no new direction |
| N36 Prym minor | hyperelliptic curves with a mixed cluster | no |
| N37 metrized determinant line | every smooth complex fibre | yes, fibrewise; integral and global parts open |
| N38 Green convention | complex fibres | yes; the PDE link is open |

**Outcome.** The mechanisms that hold on all of M₃ (N30, N31, N33, N35, the 2.4 identities) are identities or lower bounds. The mechanisms that give upper bounds (N27, N29, Picard) need family structure: an isogeny to elliptic curves, or a fixed parameter line.

The one open inequality is unchanged:

| Form | Inequality |
|---|---|
| h-form | 3h ≤ D + δ + C |
| Gross–Schoen form (sufficient) | G + Φ_∞ ≤ (29/8)D₀ + D₁ + C |
| GIT form | h_{G′} ≤ (19/3)D₀ + (4/3)D₁ + (archimedean terms) + C |

---

## Concrete next items

1. **E–E and M–E torsion channels (N35).** Compute them using the theta-null description (2.7): which of the 16 even η₀ with q_{η₀}(t) = 1 degenerate to the separating boundary, and with what multiplicity.
2. **Kausz's theorem.** Check whether it gives −(3/7)Σlog‖Λ‖ ≤ 4δ + C on H̄₃.
3. **Lean.**
   - Class identities 2.4, from Cornalba–Harris.
   - The count lemmas in 2.7, which are finite F₂-linear algebra.
   - Assembling Ω ≃ A for the double conic from `tangentDerivation`.
4. **Status documents.** Update for Picard gate B (`completed_node_integrallyClosed`) and quadratic normality.
5. **Branches.** Merge `codex/parshin-ramification` (`c66f6b6f`, `4ca6432e`) into `codex/parshin-branch`, or retire it.
