import RequestProject.Faltings.Calculus.ArakelovFractionalLineDegree
import RequestProject.Faltings.Calculus.DivisorZetaCoverPushforward
import RequestProject.Deligne.FRR.FractionalLinePullback

/-! UNCOMPILED consumer adapter (FRR branch `claude/gifted-allen-66nogn`), rows Z17 / A05 / X03.
Producer: `codex/mumford-branch`, RequestProject/Deligne/FRR/FractionalLinePullback.lean (receipt
verification/universal_weierstrass/RECEIPT_2026-10-31_FRR3B_lengths_lines.txt). The two declarations
below were checked verbatim on a mock with the same body as `MetrizedFractionalLine` and its
`arakelovDegree`.

FRR's FC files are `module` files, but the producer files are not. Place this adapter in a non-module
file (for example under rr/), or add `module` headers on the producer side first.

Z17 `hProjection` (in `theorem9b_fixedResidueDegree_of_divisor_lifts`) closes by
  `ArithCoh.Deligne.FRR.cover_hProjection_fractional exceptional baseHeight coverHeight lift μ kE kE'
     (fun E => (restr E).lattice) (fun E => (restr E).lattice_ne_zero) (fun E => (restr E).logScale)
     (fun E' => (restr' E').lattice) (fun E' => (restr' E').logScale)
     (fun E => hbase E) (fun E' => hcover E') hpullL hpullS hμ`
where `hbase E : baseHeight E = (restr E).arakelovDegree` (so `rfl` after unfolding `arakelovDegree`).
If `restr' (lift E) = (restr E).pullback`, then `hpullL` and `hpullS` are `rfl` after rewriting.
OPEN on FRR's side: producing `restr`/`restr'` from the surface (L|_E as a
`MetrizedFractionalLine`), and the compatibility `restr' (lift E) = (restr E).pullback` for a
covering φ.
-/

open scoped nonZeroDivisors
open NumberField

namespace ArithCoh.Faltings.Calculus

variable {K K' : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
/-- Pullback of a metrized fractional line along `O_K → O_{K'}`. -/
noncomputable def MetrizedFractionalLine.pullback (I : MetrizedFractionalLine K) :
    MetrizedFractionalLine K' where
  lattice := FractionalIdeal.extendedHomₐ K' (𝓞 K') I.lattice
  lattice_ne_zero := (FractionalIdeal.extendedHomₐ_eq_zero_iff K' (𝓞 K')).not.mpr I.lattice_ne_zero
  logScale w := I.logScale (w.comap (algebraMap K K'))
theorem MetrizedFractionalLine.pullback_arakelovDegree (I : MetrizedFractionalLine K) :
    (I.pullback (K' := K')).arakelovDegree = (Module.finrank K K' : ℝ) * I.arakelovDegree :=
  ArithCoh.Deligne.FRR.fractionalLine_pullback_degree I.lattice I.lattice_ne_zero I.logScale

end ArithCoh.Faltings.Calculus
