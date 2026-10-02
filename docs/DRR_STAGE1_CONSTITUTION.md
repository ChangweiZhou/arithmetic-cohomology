# DRR Stage-1 constitution

Frozen after the project owner's review of commit `4a73e6b` (the four audit documents). **Where this file
differs from `DRR_NORMALIZATION_AUDIT.md`, `DRR_MUMFORD_ROUTE_AUDIT.md`, `docs/DRR_DETERMINANT_API_AUDIT.md`
or `docs/DRR_PROOF_ARCHITECTURE.md`, this file governs.** The audits are kept as the evidence base. They are
hand-derived and source-read; nothing in them is machine checked.

## 1. Frozen target

For a regular projective flat arithmetic surface `π : X → S = Spec 𝓞_K` (relative dimension one) and an
invertible sheaf `L` on `X`:

> **`λ_π(L)^{12} ≃ 𝒪(Δ_π) ⊗ ⟨ω_π, ω_π⟩ ⊗ ⟨L, L⊗ω_π^{-1}⟩^{6}`** (DRR)

with `λ_π(L) = det Rπ_*L` (cohomological indexing, `λ(P•) = det P⁰ ⊗ (det P¹)^∨`), the Deligne pairing in
the norm convention (`⟨𝒪(D), M⟩ = N_{D/S}(M|_D)`), `ω_π = det T_π^∨`, and `𝒪(Δ_π) := ⟨c₂(T_π)⟩`. For smooth
`π`, `Δ_π = 0`, recovering the smooth formula. The exponent `+6` is settled (three independent derivations in
`DRR_NORMALIZATION_AUDIT.md`, section 2); it is not a research question.

## 2. Wording freeze

* **Frozen statement:** *for the general arithmetic-surface setting, the formula without `Δ_π` is not the
  correct theorem.*
* **Withdrawn:** "the uncorrected Mumford formula is false whenever a fibre is singular."
* Case by case: smooth `π` gives `Δ_π = 0`; regular semistable singular fibres give an explicitly nonzero
  correction node by node (`[T] F.03`, `D.20`); for arbitrary lci singular fibres the identification of the
  correction with the localised `c₂(T_π)`, its multiplicities (`-Art_p`) and its positivity are **proved or
  imported explicitly**, never bundled into a definition.
* `c₂(L) = 0` for a line bundle does not remove the correction: it belongs to the virtual tangent/cotangent
  complex, not to `L`.

## 3. Structure of the problem

```
 determinant calculus + CUBE + Grothendieck duality   ⟹   all L-dependence of DRR
                                                           (VAR1: 2q(L) = b(L,L) - b(ω,L);
                                                            VAR2: λ(L)^12 ≃ λ(𝒪)^12 ⊗ ⟨L,Lω^{-1}⟩^6)
 (MUM)   λ(𝒪)^{12} ≃ ⟨ω,ω⟩ ⊗ 𝒪(Δ_π)                      ⟹   the remaining global normalisation theorem
```

The constant `12` (the Todd coefficient `1/12`) cannot be produced by additivity, duality or the cube
structure: for any difference-type relation the replacement `λ(L) ↦ λ(L)⊗c` is invisible, but it multiplies
(MUM) by `c^{12}` (`DRR_MUMFORD_ROUTE_AUDIT.md`, section 5, route B). Stage 1 recovers DRR only when (MUM)
is proved in general.

## 4. Decisions (owner, with qualifications)

1. **Dedekind-lattice determinant route: provisionally approved.** A project-local characteristic ideal of a
   finite torsion `𝓞_K`-module is defined first (local lengths over `HeightOneSpectrum`), identified with
   `Fitt₀` later. The pinned Mathlib has no Fitting-ideal API (`docs/DRR_DETERMINANT_API_AUDIT.md`, rows and
   section 4.1). **A focused compile probe (audit section 5) precedes any claim that the route is cheap.**
2. **Corrected Mumford statement: approved. `MumfordIso` is an interface, not the final solution.** If Stage 1
   ends with "assuming `MumfordIso`" it has not recovered DRR. `ℙ¹`, plane cubics and hyperelliptic curves are
   regressions and case studies, not a replacement for the general theorem.
3. **`LCIArithmeticSurface`: approved as a temporary formal refinement.** It carries the explicit local
   complete-intersection data needed for `ω_π` and the cotangent defect, never duality, and does not change
   the mathematical object (a regular projective flat arithmetic surface). Eventually prove that such
   surfaces produce it, or package the missing Mathlib bridge explicitly.
4. **Canonical-sublattice convention: partially approved.** Representing a line as an `𝓞_K`-lattice in a
   canonical one-dimensional `K`-space makes equality rigid in the determinant layer. Equality of classes in
   `Pic(𝓞_K)` is necessary but **not sufficient** for the final endpoint, which needs an actual canonical
   identification (or equality after a genuinely canonical identification of the ambient `K`-lines). The
   device does not construct the generic-fibre identification; that is part of `MUM-glob`.

## 5. Division of labor

| Round | Content | Not in scope |
|---|---|---|
| **Sparkie** (algebraic) | `charIdeal` → `Det` → COHFORM → model independence → exact-sequence multiplicativity → `VAR1`/`VAR2` conditional on `CUBE`, `SERRE` | `MUM`, `ω_π`, trace |
| **Aristotle** (geometric) | `LCIArithmeticSurface` → `ω_π` → trace → Grothendieck duality (GD1/GD2) → local discriminant / node calculation (`MUM-loc`) | `MUM-glob` |
| **MUM-global** (separate research round) | `MUM-glob` only | Lean engineering of the other layers |

## 6. The MUM-global round

**Single question:** *how do we prove (MUM) for a general regular arithmetic surface with the least new
infrastructure?*

The earlier prohibition on the Eriksson–Freixas i Montplet machinery is **reopened for this round only**. Compare
narrowly:

* (i) a relative-dimension-one specialisation of Eriksson–Freixas i Montplet;
* (ii) a specialised Deligne/Mumford construction;
* (iii) a new local–global determinant proof.

Do not automatically formalise the arbitrary-dimensional line-distribution theory; do not forbid the one piece
of machinery that may prove the theorem. Criteria for comparison: new infrastructure required; dependence on
moduli or rigidity; whether `g = 0, 1` are covered; treatment of singular fibres and `Δ_π`; torsion in `H¹`;
integral versus rational statements; whether the canonical generic-fibre identification (decision 4) is
produced.

## 7. Non-negotiables

* No `sorry`, `admit`, user `axiom`, `unsafe`, `implemented_by`.
* No statement of the formula without `Δ_π` as the general theorem.
* Duality is never a structure field and never a `Prop` named after the theorem; it enters as an explicit
  equivalence object.
* `MumfordIso` is never presented as completion of Stage 1.
* "Canonical" requires a commutative diagram or a uniqueness theorem; signs follow the Koszul rule or are
  stated up to an explicit sign.
* Every `[M]`-tagged fact in the audits (Saito, Bloch, Ogg, class numbers, Matsumura 14.2, Moret-Bailly) is
  re-checked against its source before anything depends on it.

## 8. Document map

| File | Role |
|---|---|
| `DRR_NORMALIZATION_AUDIT.md` | conventions, derivation of `+6`, graded/ungraded determinants, duality shift, `ℙ¹` regressions |
| `DRR_MUMFORD_ROUTE_AUDIT.md` | scope of (MUM), correction `Δ_π`, route comparison, the missing sublemma (its thread is closed here) |
| `docs/DRR_DETERMINANT_API_AUDIT.md` | pinned Mathlib and S4 API, gaps G1–G12, characteristic ideal, compile probes |
| `docs/DRR_PROOF_ARCHITECTURE.md` | layers A–F, lattice calculus, COHFORM, effort order |
