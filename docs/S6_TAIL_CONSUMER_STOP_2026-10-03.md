Historical audit recorded at 18:21 UTC. The later two-term-only restart is described in S6_TWO_TERM_TRACE_STOP_2026-10-03.md; TAIL integration remains open.

# Read-only TAIL consumer stop audit — 2026-10-03

Status: STOP at the actual producer/consumer mismatch. This is a source audit,
not a new proof, conditional interface, compiler check, or TAIL completion.
No Lean source was changed and no compiler was run for this audit.

AMP1 and strict AMP2 are checked and published at
[5b18fec5afcf704370977cf3e25c2f902fce1af4](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/5b18fec5afcf704370977cf3e25c2f902fce1af4).
That commit retains Claude c4ab1b8, including its conditional duality interface.
The canonical truncation inclusion is checked; the S4-directed Formality leg
is an actual but noncanonical quasi-isomorphism. No canonical determinant-line
Serre comparison follows from that existential leg alone.

The inspected TAIL sources below are unchanged between the checked f5e1 proof
base and the published commit. This audit itself is a local post-publication
handoff document, outside the published 26-file AMP2 delta.

## 1. Actual S3B producer, including every terminal object

Namespace: `ArithCoh.TwistGeneration`.
Ambient parameters (FiniteTwistResolution.lean:23,32):

```lean
variable (R : Type) [CommRing R] (N : ℕ)
variable [IsNoetherianRing R] (F : (space R N).Modules) [F.IsFinitePresentation]
```

Actual terminal type and recursion (lines61–64):

```lean
def resolutionKernel : ℕ → (space R N).Modules
  | 0 => F
  | j + 1 => (finiteTwistResolution R N F j).left
```

Thus `resolutionKernel R N F c : (space R N).Modules` is a module SHEAF on
projective space. It is not a coefficient module over R. K(0)=F, and the
next kernel is exactly the categorical kernel of the constructed presentation:

```lean
theorem resolutionKernel_succ (j : ℕ) :
    resolutionKernel R N F (j + 1) = kernel (resolutionπ R N F j) := by
  cases j <;> rfl
```

The actual row and its established identities (lines179–195) are:

```lean
def resolutionShortExactRow (j : ℕ) : ShortComplex (space R N).Modules :=
  ShortComplex.kernelSequence (resolutionπ R N F j)

/-- Each constructed row is genuinely short exact. -/
theorem resolutionShortExactRow_shortExact (j : ℕ) :
    (resolutionShortExactRow R N F j).ShortExact := kernelSequence_shortExact _

@[simp] theorem resolutionShortExactRow_kernel (j : ℕ) :
    (resolutionShortExactRow R N F j).X₁ = resolutionKernel R N F (j + 1) :=
  (resolutionKernel_succ R N F j).symm

@[simp] theorem resolutionShortExactRow_term (j : ℕ) :
    (resolutionShortExactRow R N F j).X₂ = resolutionTerm R N F j := rfl

@[simp] theorem resolutionShortExactRow_target (j : ℕ) :
    (resolutionShortExactRow R N F j).X₃ = resolutionKernel R N F j := rfl
```

The row is K(j+1) → E(j) → K(j), with E(j) the actual finite sum of negative
twists (`resolutionTerm`, lines76–79). `finiteTwistResolution R N F d`
(lines53–55) has type `ComposableArrows (space R N).Modules (d + 3)` and
contains K(d+1) → E(d) → ... → E(0) → F → 0. To retain K(c) as terminal
requires c rows; when c=0 the terminal is F itself. The actual terminal is
not proved zero and may be nonzero. Projectivity does not permit deleting it.
Finite presentation of every K(j) is already an instance (lines66–69).

## 2. What local projectivity is actually proved

The checked auxiliary theorem is generic, in any abelian category. Its full
source signature is (FiniteSyzygyProjectivity.lean:20–30):

```lean
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]
theorem finiteSyzygy_projective (c : ℕ) (K : ℕ → C) (S : ℕ → ShortComplex C)
    (hleft : ∀ j, (S j).X₁ = K (j+1))
    (hright : ∀ j, (S j).X₃ = K j)
    (hexact : ∀ j, j < c → (S j).ShortExact)
    (hprojective : ∀ j, j < c → Projective (S j).X₂)
    (hbase : HasProjectiveDimensionLE (K 0) c) : Projective (K c)
```

This theorem assumes ALL of: the identifications of row endpoints, short
exactness of the first c rows, projectivity of the actual middle objects, and
the projective-dimension bound on K(0). It does not construct the affine
restriction of S3B or establish its geometric hypotheses. It returns categorical
`Projective (K c)`, not finite projectivity as an independent conclusion and
not vanishing. No specialization proving local projectivity of the actual
`resolutionKernel R N F c` was found in this audit.

There are checked ingredients, with their own explicit inputs:

- `ArithCoh.SerreLambda.projective_sections_of_lineBundleAtlas`
  (AffineLineProjective.lean:62–64) takes an actual line-bundle atlas A on
  L over Spec R, with R Noetherian, and proves projectivity of its actual
  sections. Finiteness/finite presentation is supplied by the separately
  existing `finitePresentation_sections_of_lineBundleAtlas A` used in the
  proof. This concerns L on its affine scheme, not the terminal ambient K(c).
  The full input/output context is:

```lean
universe u
variable {R : CommRingCat.{u}} {L : (Spec R).Modules}
  {𝔘 : FiniteAffineCover (Spec R)}
theorem projective_sections_of_lineBundleAtlas [IsNoetherianRing R]
    (A : LineBundleAtlas L 𝔘) :
    Module.Projective R ((moduleSpecΓFunctor (R := R)).obj L)
```

- `ArithCoh.SerreLambda.weaklyRegular_coefficient_hasProjectiveDimensionLE`
  (RegularSequenceProjectiveCoefficients.lean:87–93) has this signature:

```lean
theorem weaklyRegular_coefficient_hasProjectiveDimensionLE (rs : List B)
    (h : RingTheory.Sequence.IsWeaklyRegular B rs)
    (M : Type u) [AddCommGroup M] [Module (B ⧸ Ideal.ofList rs) M]
    [Module B M] [IsScalarTower B (B ⧸ Ideal.ofList rs) M]
    [Module.Finite (B ⧸ Ideal.ofList rs) M]
    [Module.Projective (B ⧸ Ideal.ofList rs) M] :
    HasProjectiveDimensionLE (ModuleCat.of B M) rs.length
```

Its ambient variables are `{B : Type u} [CommRing B]`. Applying it to geometry
still needs the actual chosen-embedding affine ring, quotient identification,
weakly regular equations, and actual line-bundle coefficient module. Applying
`finiteSyzygy_projective` then needs the affine-section versions of the S3B
rows and their projective middle terms, with the right module-category and
scalar identifications. These integrations remain open. Saying that the actual
terminal is already locally projective would overstate the checked result.

## 3. Exact accepted S5A consumer

Namespace: `ArithCoh.PNSerre`. The full parameter context and signature are
(AllDegreeCoefficients.lean:11–19):

```lean
variable (R : Type) [CommRing R]
variable (P : Type) [AddCommGroup P] [Module R P]
  [Module.Finite R P] [Module.Projective R P]
/-- The coefficient comparison on actual cohomology, in the honest natural degree range.
Its actual trace/evaluation characterization and naturality are separate theorems. -/
def serreCoefficientComparison (N q : ℕ) (hq : q ≤ N) (n : ℤ) :
    HR (pnBase R N)
      (PNTwistProjectiveCoefficient R N (Module.Dual R P) (-n-N-1)) (N-q) ≃ₗ[R]
      Module.Dual R (HR (pnBase R N) (PNTwistProjectiveCoefficient R N P n) q)
```

Its sheaf constructor has this exact meaning
(TwistGeneration/ProjectiveCoefficients.lean:22–27):

```lean
variable (R : Type) [CommRing R] (N : ℕ)
  (P : Type) [AddCommGroup P] [Module R P]

/-- The actual `𝒪_{Pᴺ_R}`-module sheaf `P ⊗_R O(n)`. -/
abbrev PNTwistProjectiveCoefficient (n : ℤ) : (space R N).Modules :=
  projectiveCoefficient (baseHom (structureMap R N)) (PNTwist R N n) P
```

It consumes the special GLOBAL coefficient-twist sheaf P ⊗_R O(n), with P
finite projective over the BASE ring R. Its naturality theorem only varies P
by R-linear maps between such finite-projective coefficient modules.

Even after the remaining affine integration proves local finite projectivity
of K(c), sections over an affine open U are modules over the AMBIENT chart
ring Γ(U,O), not a supplied finite-projective base-ring coefficient P. There
is no provided global isomorphism
`resolutionKernel R N F c ≅ PNTwistProjectiveCoefficient R N P n`.
Local projectivity alone does not imply such an isomorphism. Passing K(c) as
P is a type mismatch (a sheaf object instead of the required module type);
passing local sections does not fix the base ring or global sheaf shape.
The finite-projective coefficient determinant consumer inherits this same
restriction. No accepted general vector-bundle or perfect-complex consumer
was found in the S5A API inspected here.

## 4. Smallest substantive missing consumer and stop boundary

The next necessary consumer must apply to the ACTUAL retained terminal
`resolutionKernel R N F c` (with its local finite-projectivity hypotheses
proved from the actual geometry), or to the actual finite locally free/perfect
complex retaining that terminal and its dual. It must construct the
trace/evaluation comparison on actual derived global sections and prove it
is a quasi-isomorphism, with compatibility with the S3B row maps and existing
S5A coefficient-twist comparisons. A precise mathematical target for the
terminal locally free sheaf K(c) is the trace-induced equivalence

RΓ(K(c)^∨ ⊗ O(-N-1))[N] ≃ RHom_R(RΓ(K(c)), R).

This is a REQUIRED UNPROVED target, not a declaration or newly checked result.
A general termwise cohomology-to-ordinary-dual equivalence is not substituted
for this derived statement over R. The existing API has no elaborated Lean
consumer with this input type; introducing a wrapper that assumes the desired
comparison would not close the gap. Alternatively, using the present
`serreCoefficientComparison` would require a genuinely proved global
coefficient-twist identification of the actual terminal, which local
projectivity does not supply.

No further TAIL, local Ext, or duality infrastructure is started. Both K(c)
and its dual contribution must remain. Parent direction is required before
resuming arithmetic proof work beyond this handoff.

## Source integrity

Recorded at 2026-10-03T18:21:20.090082+00:00.
SHA256 of the read-only inspected source files:

- `RequestProject/TwistGeneration/FiniteTwistResolution.lean`: `7cb8552046de71ae7ffe220e470c7b8b678e186467d4b7a10a8c196558cbf437`
- `RequestProject/SerreLambda/FiniteSyzygyProjectivity.lean`: `31dff77cba30a6c056742d4061ee780173e86d04c9fe09fb17cb0dc7703f1127`
- `RequestProject/SerreLambda/AffineLineProjective.lean`: `bb7c80f4755918a68287e66708acd4a254eab64f5093020fc37a88cbea60583b`
- `RequestProject/SerreLambda/RegularSequenceProjectiveCoefficients.lean`: `9dc2119c304ad200a7f89115df3b8329ce0abad268b36e3d5f9d4101b6c1b659`
- `RequestProject/TwistGeneration/ProjectiveCoefficients.lean`: `13ae1f128d7c64ab9fd69daa2deac33475b8e5667fe7b192d9efe1360e7b371d`
- `RequestProject/PNSerreDuality/AllDegreeCoefficients.lean`: `b8744f15972d12589409c89033cd928fdf0e5b1d9a7408c79103e6aad3e00e6a`
