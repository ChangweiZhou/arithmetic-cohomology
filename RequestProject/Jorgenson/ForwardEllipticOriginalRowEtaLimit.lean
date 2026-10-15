module

public import RequestProject.Jorgenson.ForwardOriginalEllipticRemainderEtaCore
public import RequestProject.Jorgenson.ForwardOriginalEllipticResidualLambertCore

/- Compatibility facade: this entire module is explicitly uncompiled.
The moved declarations are checked in the imported source-bound cores.
Every original import and unmoved byte is retained; any remaining original declaration keeps its prior unvalidated status. -/

public import RequestProject.Jorgenson.ForwardOriginalIntegerRowAtOneCore

/- Compatibility facade: this entire module is explicitly uncompiled.
Only the moved declarations are checked in the imported Core; remaining original eta declarations and broad imports retain their prior unvalidated status. -/

public import RequestProject.Jorgenson.ForwardOriginalIntegerShiftRowSummabilityCore

public import RequestProject.Jorgenson.ForwardEllipticAllModuliRowTannery
public import RequestProject.Jorgenson.ForwardEllipticOriginalRowEta
public import RequestProject.Jorgenson.ForwardKroneckerActualRowAtOne
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Actual integer Epstein row at s=1: original cotangent and eta attachment

The all-modulus Tannery theorem concerns the REAL original frequency
sum indexed by Z. The previous nonreal eta producer concerns the
COMPLEX cotangent row paired as n=0 plus ±(n+1). These are independent
definitions. This module identifies them term-by-term at exponent 1,
and derives the exact eta value of the already constructed all-modulus
integer Epstein remainder. No eta value is assumed by a record.

Actual mathematical dependencies:
* positive-scale real kernel summability, including r<1,
* genuine floor/fract translation and positive/negative Z pairing,
* Complex.ofReal_tsum for the true real kernel at exponent 1,
* actual Gaussian/Gamma integral pi/r for any positive r,
* pre-existing shifted cotangent-nome evaluation and new complex
  Lambert/eta product identity.

The full Epstein zeta Laurent finite part and the matched global
Quillen/degeneration theorem remain separate frontiers.

Uncompiled proof candidate only. No Lean/Lake/CI.
-/

@[expose] public noncomputable section

open Set Filter MeasureTheory Complex
open scoped Topology BigOperators

namespace ArithCoh.Jorgenson.ForwardElliptic
open ArithCoh.Jorgenson.ForwardKronecker


end ArithCoh.Jorgenson.ForwardElliptic
