# Jorgenson — Live Remaining-Gap Ledger

**Repository:** `ChangweiZhou/arithmetic-cohomology`  
**Only work branch:** `jorgenson/branch`  
**Updated:** 2026-10-12  
**Latest audited source-edit head:** `31ee43983ec582f6cfc0103236edb73f58328d72`

This is the canonical **cumulative gap log** for subsequent Jorgenson
iterations. Update it at every iteration. Preserve the history; do not
erase a mathematical cut because a conditional theorem, a comment,
or an uncompiled Lean source happens to state its desired conclusion.

## Reading the statuses

- **Historical checked:** an earlier ordinary Lean audit/receipt exists
  for specified source hashes. The receipt does not automatically
  certify subsequently edited imports or modules.
- **Source candidate:** an explicit mathematical proof is committed as
  Lean text but has NOT been elaborated or kernel checked in this
  iteration. It may still require repairs.
- **Open mathematical producer:** the original geometric/spectral
  object or mathematical comparison is not yet constructed as an
  unconditional theorem from genuine inputs.
- **Conditional consumer:** downstream algebra follows only after
  precisely named premises; the premises are not proved by the
  consumer.

**User constraint:** NO Lean compilation, Lake build, tests, CI or
GitHub Actions. This means all newly written producers are SOURCE
CANDIDATES; this ledger records mathematical progress, not successful
proof certification. No new branch is allowed.

## Current reverse-bisection status

| ID | Dependency cut / exact required producer | Current status | Concrete evidence and next action |
| --- | --- | --- | --- |
| J01 | Original complex flat-torus closed scalar Laplacian, Fourier eigenbasis, unique zero mode, heat/Mellin positive spectrum | Historical checks for subclosures, additional source candidates | Existing `ForwardFlatTorus*`, `ForwardEllipticAreaOneTheta*`, `ForwardSpinElliptic*`. Keep distinct accepted SHA receipts from later sources |
| J02 | All-`tau` eta Lambert factor with genuine nonreal `q=exp(2 pi i tau)` and correct `1/m` coefficient | **Source candidate constructed** | `ForwardEllipticComplexLambert`, `ForwardEllipticComplexLambertEta`; genuine `ModularForm.eta_q` product, absolute Fubini |
| J03 | Actual m-th Fourier row with horizontal shift `-m*a`, evaluated at `s=1` and summed to eta | **Source candidate constructed** | `ForwardEllipticOriginalRowEta` and `ForwardEllipticOriginalRowEtaLimit`; both complex cotangent and independently original real `Z` row |
| J04 | Shift-uniform row error and `s->1` Tannery for arbitrary `a in R`, `b>0` | **Source candidate constructed** (2026-10-12 iteration 2) | `ForwardEllipticAllScaleRows`, `ForwardEllipticAllModuliRowTannery`, `ForwardEllipticOriginalRowEtaLimit`; correct two-exponent dominating function for `r<1`, uniform `C_b m^(-3/2)`; removes old `b>=1` restriction |
| J05 | Genuine b-scaled Gamma-zeta pole and finite constant, keeping `pi/b` and `-log b` | **Source candidate constructed** (iteration 2) | `ForwardEllipticScaledGammaPole`; derives scaling derivative from actual real power and previous `ForwardKroneckerZetaPoleGamma` |
| J06 | First Laurent constant of fully constructed **row expression**, including `2*zeta(2)` and eta cancellation | **Source candidate constructed** (iteration 2) | `ForwardEllipticGeneralRowFinitePart`; exact target `(2pi/b)*(gamma-log 2-log b-2log|eta(tau)|)` |
| **J07** | ORIGINAL arbitrary-τ Epstein Z² nonzero Dirichlet series equals independently constructed J06 row expression for real s>1, and first Kronecker Laurent constant | **SOURCE CANDIDATE CONSTRUCTED; NOT COMPILED** | `ForwardEllipticOriginalEpsteinSplit.lean` establishes correct simultaneous parity; `ForwardEllipticOriginalEpsteinSummable.lean` proves original absolute Z² Fubini from shifted rows and Gamma p-series; `ForwardEllipticOriginalEpsteinFirstLimit.lean` attaches genuine zero-row/continuum zeta identities and derives the first Kronecker limit. Next leading analytic gap J08 |
| **J08** | Original arbitrary-τ scalar operator positive spectrum ↔ independent complex Epstein series and area-one theta Mellin, then zeta derivative at zero and `b²*|eta(tau)|^4` RAW scalar determinant | **SOURCE CANDIDATE CONSTRUCTED (iteration 3); NOT COMPILED** | Eight new `ForwardElliptic*` sources culminating in `ForwardEllipticRawScalarDeterminantEta.lean` and `ForwardEllipticOriginalComplexEpstein.lean` derive real/complex Epstein, entire finite part, area zeta, pole-cleared raw/area analytic uniqueness, true original raw spectral determinant; see `ITERATION_3_J08_SCALAR_DETERMINANT_20261012.md` |
| **J09** | Evaluate all three twisted spin determinants via actual x/y/diagonal index-two cover scalar determinants, then identify original closed Dolbeault/Dirac spin graph and zero-mode/Quillen normalization | **LEADING REMAINING ELLIPTIC MATHEMATICAL CUT; PARTIAL SOURCE CANDIDATE** | `ForwardSpinCoverDeterminantRatio`, `ForwardSpinCoverOriginalDirichlet` give original heat/Fourier ratio. J08 scalar eta value is now SOURCE-level available. Missing each cover's correct primitive periods/scaling and canonical closed twisted spin operator/Quillen frame |
| **J10** | Construct actual elliptic `a(1)=0` anchor in the precise Jorgenson/Faltings/Quillen convention | **OPEN mathematical producer** | Requires J08–J09 plus canonical determinant/Serre frame and factors `2*pi`; scalar eta alone is insufficient |
| **J11** | Proper compact nonseparating genus-two analytic family from explicit hyperelliptic affine/infinity charts | **OPEN mathematical producer** | `ForwardHyperellipticAffineJacobian`, `InfinityChart`, `ChartOverlapEquiv` are local source candidates; prove atlas gluing, properness, smoothness, genus |
| **J12** | Transport an **integral symplectic** A/B homology marking, true A/B cycle integrals, A-normalized differentials and exact Fay plumbing shift | **OPEN mathematical producer** | Existing local A-period/Fay/collar sources only partially address this; normalized q can differ from naive t by a constant |
| **J13** | Transport actual even spin characteristic through J11/J12 and identify its theta data with the existing arbitrary-genus one-node theta theorem | **OPEN original-geometry comparison** | Finite-lattice one-node analytic producer has focused historical checks; geometric comparison and nonvanishing remain |
| **J14** | Actual compact plumbed scalar AND spin closed operators; uniform heat trace, collar model, low modes and matched zeta derivative asymptotics | **OPEN mathematical producer** | The flat elliptic spin/cover heat formulas do not imply compact nonseparating spectral degeneration |
| **J15** | Canonical determinant-of-cohomology/theta-line and genuine Quillen curvature comparison to Faltings' Green/residue/Serre metric in a COMMON frame | **OPEN mathematical producer** | Existing curvature/Gaussian sources and conditional `DeligneConstant` consumers cannot establish the global metric isometry |
| **J16** | Original genus-zero scalar/spin spectrum with correct spherical multiplicities, zeta derivatives and normalization | **OPEN mathematical producer** | Local spectrum candidate exists; free zeta-derivative constants are not acceptable producers |
| **J17** | Genuine one-node genus recurrence, genus-zero/one anchors, Theorems 1.2/3.13/7.4/9.2 and DRR/Deligne–Mumford–Quillen endpoint | **OPEN downstream assembly** | Only after J10–J16 original-object inputs, not by promoting conditional records |

### Mathematical order after iteration 2 (historical)

The leading remaining **elliptic** cut is now **J08: complex-s Mellin/Epstein continuation and genuine spectral determinant at zero**, not a generic
uniform-shift lemma. This is a strict reverse-bisection result:

```
Original raw geometric scalar determinant (J08)
  <- original general-period Mellin / Epstein match (J08)
     <- genuine Z² Epstein == independently built row expression (J07 SOURCE)
        <- original uniform real Z-row / eta limit (J02–J04 SOURCE)
        <- b-scaled Gamma/zeta Laurent finite part (J05 SOURCE)
        <- zero-row zeta(2) / assembled finite-part (J06 SOURCE)
```

The **global paper-level** path remains simultaneously blocked by
J11–J16. The J07–J10 elliptic program cannot alone finish the
universal Jorgenson theorem.

### Active mathematical path after iteration 3

The J07 original Kronecker source and J08 original RAW scalar determinant
source now form a complete SOURCE-LEVEL candidate chain, but none of its
new Lean proofs has been compiled or kernel-certified. The new leading
elliptic mathematical cut is **J09**: original index-two cover period
bases/scales, all three twisted determinant eta values, and identification
with the genuine closed Dolbeault/Dirac spin graph and Quillen zero-mode
convention.

```
J09 actual twisted operator / index-two covering determinant constants
   <- J08 original arbitrary-tau RAW scalar determinant [source candidate]
      <- original scalar spectral index + complex Epstein / area theta
      <- true normalized Mellin finite part, analytic pole clearance
      <- J07 first Kronecker limit [source candidate]
   <- J09 genuine cover primitive period coordinates and index parity
   <- J09 actual equivariant L2/spin closed-operator comparison
```

J10 (elliptic a(1)=0 canonical norm) and J11–J17 (compact family,
plumbing, curvature, genus zero and global recurrence) remain open.
A scalar determinant is NOT a global Quillen/Faltings isometry.

## Iteration history — append-only

### Iteration 1 — 2026-10-12, completed in previous exchange

- Original starting head `b833756746db887501c3abc86813d1434f78a0cc`
  after first iteration's source and report commits.
- New source candidates: `ForwardEllipticComplexLambert`,
  `ForwardEllipticComplexLambertEta`,
  `ForwardEllipticOriginalRowEta`,
  `ForwardEllipticFractionalShiftBound`,
  `ForwardEllipticFractionalShiftContinuity`,
  `ForwardEllipticOriginalIntegerShift`.
- Created `BISECTION_COMPLEX_ETA_SHIFTED_ROWS_20261012.md`.
- Established source candidate range was **b>=1** for outer-row Tannery;
  **b>0 remained the first local analytic cut**. No new compiler receipt.

### Iteration 2 — 2026-10-12, this exchange

- Start branch head: `b833756746db887501c3abc86813d1434f78a0cc`.
- **J04 improved:** `ForwardEllipticAllScaleRows.lean` proves actual
  integrability/summability at every real r>0, two-exponent
  `3/4,5/4` dominated convergence and the original shifted
  `Z`-row uniform estimate; `ForwardEllipticAllModuliRowTannery.lean`
  derives the explicit period-dependent bound
  `2*(1+(1/b²)^(5/4))*m^(-3/2)` on
  `3/4<=s<=5/4`, hence all-b actual integer-row Tannery.
- **J03/J04 connected:** `ForwardEllipticOriginalRowEtaLimit.lean`
  proves the genuine real original `Z` row at `s=1`
  matches the complex shifted-cotangent row, with the
  independently computed full real integral `pi/(m*b)`. It derives
  the all-b **actual integer series limit**
  `-4*pi/b*log|eta(tau)|-pi²/3`.
- **J05 added:** `ForwardEllipticScaledGammaPole.lean` treats
  `b^(1-2s)*G(s)*zeta(2s-1)`, subtracts the genuine
  `pi/b/(s-1)`, and derives the `-log b` contribution.
- **J06 added:** `ForwardEllipticGeneralRowFinitePart.lean`
  assembles the genuine **row expression's** first Laurent constant,
  using real zeta at 2, scaled pole and the source-level original
  eta row limit. The zero row and eta prefactor cancel exactly.
- **J07 begun:** `ForwardEllipticOriginalEpsteinSplit.lean` builds
  the independent original arbitrary-τ Z² kernel and proves the
  simultaneous-parity / conditional-Fubini split, without the false
  claim of separate m/n parity for a nonrectangular torus.
- **J07 source-level completion:** `ForwardEllipticAllScaleContinuumGamma.lean`
  proves true full/half-line Gamma identity at every transverse r>0.
  `ForwardEllipticOriginalEpsteinSummable.lean` derives UNCONDITIONAL
  absolute summability of the independently defined general-τ original
  Z² kernel for real s>1, from shifted integer-row corrections,
  actual continuum row p-series and simultaneous m/n parity.
  `ForwardEllipticOriginalEpsteinFirstLimit.lean` attaches genuine
  Riemann-zeta zero/continuum terms and proves equality of the
  independently original Epstein Dirichlet with the constructed row
  expression on real s>1, then derives the exact general first
  Kronecker finite part. All are uncompiled candidates.
- **First remaining analytic gap after this iteration: J08**,
  the COMPLEX-s original Epstein/Mellin identification on Re(s)>1,
  derivative at s=0, eta scalar determinant and global elliptic
  Quillen-frame normalization. J09–J17 remain.
- **No compilation / kernel audit / Actions / new branch.**
  All nine newly authored Lean files are **source candidates**.
  A read-only static scan of these nine committed modules found
  no Lean `sorry`, `admit`, or new axiom declaration; this is
  NOT a compiler check or proof certification.
  A stray `change ... at *` tactic in the new all-modulus
  residual producer was removed by source-only inspection.

### Iteration 3 — 2026-10-12, current

- Start branch head: `659aa0622144e1e287281779f66235540e8fdaad`.
- **J08 spectral index / Dirichlet:** 
  `ForwardEllipticOriginalEpsteinSpectralIndex.lean` proves original
  untwisted scalar positive-index equivalence with punctured Z²,
  retaining the exact `(4*pi²/b²)^(-s)` raw eigenvalue scaling.
  `ForwardEllipticOriginalComplexEpstein.lean` adds the actual
  complex-s independent Epstein series, absolute convergence and
  original scalar/area-one Mellin agreement on `Re(s)>1`.
- **J08 actual normalized theta Mellin:**
  `ForwardEllipticAreaOneMellinEpstein.lean` transports the RAW
  positive scalar heat to the independently constructed area-one
  theta via `u=(4*pi/b)*t` and identifies the actual Mellin scale
  `(pi/b)^(-s)*Gamma(s)`.
- **J08 finite part and derivative:**
  `ForwardEllipticAreaOneMellinFinitePart.lean` and
  `ForwardEllipticAreaOneMellinFinitePartEta.lean` use the genuine
  original J07 first Kronecker constant and the Gamma derivative
  to calculate `F_b(1)-1=gamma-log(4*pi)-log b-4log|eta(tau)|`.
  `ForwardEllipticAreaOneZetaDerivative.lean` constructs the true
  entire-Mellin area-one zeta, yielding
  `Z_area(0)=-1` and `Z_area'(0)=-log b-4log|eta|`.
- **J08 RAW-original analytic uniqueness:**
  `ForwardEllipticPoleClearedContinuation.lean` constructs the
  two independently holomorphic pole-cleared raw/area continuations,
  proves equality from their original Fourier spectra on `Re(s)>1`
  by the analytic identity theorem on connected `Re(s)>-1`,
  and identifies the zetas near zero. No prescription of their
  derivatives at zero is made.
- **J08 raw endpoint:**
  `ForwardEllipticRawScalarDeterminantEta.lean` uses this equality,
  actual zero modes, and genuine Dedekind eta q-product positivity
  to derive `Z_raw'(0)=-2log b-4log|eta|` and
  `det' Delta_raw=b²*|eta(tau)|⁴`.
- Created detailed audit:
  `ITERATION_3_J08_SCALAR_DETERMINANT_20261012.md`.
- **Source-only status:** Eight new original-object Lean modules are
  committed, without `sorry`, `admit`, newly declared axioms, or
  duplicate declaration names within this set on a read-only static
  inspection. Import paths spot-checked against pinned Mathlib exist.
  NONE has a new Lean kernel/axiom-audit receipt; actual elaboration
  could expose source repairs.
- **Leading remaining mathematical frontier: J09**, original cover
  primitive periods/scale, twisted scalar/spin determinant and
  closed Dolbeault/Dirac + Quillen normalization. J10–J17 remain open.
- **No Lean/Lake compilation, tests, GitHub Actions or new branch.**

## Next-iteration protocol

1. Fetch current head and THIS ledger first; examine concurrent
   changes before writing. Work ONLY on `jorgenson/branch`.
2. Begin at J09 by examining `ForwardSpinCoverParityIndex`,
   `ForwardSpinCoverSpectralControl`,
   `ForwardSpinCoverOriginalDirichlet`,
   `ForwardSpinCoverDeterminantRatio`, and the J08 original RAW
   scalar determinant source. Attach the actual x/y/diagonal
   double-cover primitive lattice periods and spectral rescaling
   to the independent scalar zetas, then derive the three genuine
   spin eta determinant values, with correct scalar/spin zero modes.
3. The original CLOSED twisted Dolbeault/Dirac graph and canonical
   Quillen/Serre determinant frame are independent follow-on J09/J10
   producers. Do not call an eta-valued Fourier ratio a canonical
   Quillen isometry.
4. Append iteration evidence and update status rows every round;
   retain prior entries unchanged. Keep SOURCE vs historical
   certified distinctions explicit. No Lean/Lake/CI/Actions.
