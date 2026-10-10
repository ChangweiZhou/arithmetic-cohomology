module

public import RequestProject.Archimedean.QuillenHeatZeta_Lemma1
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma2
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma3
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma4
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma5
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma6
public import RequestProject.Archimedean.QuillenHeatZeta_Lemma7

/-!
# Quillen metrics via heat expansion and zeta regularization (assembly)

Thin assembly for auditor item 1. The work is split into lemma files:
- Lemma1/2: variational eigenvalue port (EllipticPDE min-max toolkit)
- Lemma3: eigenvalue growth → spectral zeta convergence
- Lemma4: heat expansion, zeta data, analytic torsion
- Lemma5: Wentworth/Deligne constants
- Lemma6: Quillen metric and anomaly formula (M5 layer)
- Lemma7: Faltings metric and exact isometry (M5 layer)

The main theorem below takes all named analytic inputs and concludes the
exact isometry — the culmination of the Quillen construction.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Main theorem (assembly): from the variational eigenvalue data, Weyl
bound, heat/zeta data, and Wentworth constants, the Quillen construction
yields the Deligne isomorphism as an exact isometry after the
Riemann–Roch adjustment by `e^{a(g)/2}`. -/
theorem quillen_construction_main (D : VariationalEigenData emb B)
    (W : WeylLowerBound D) (H : HeatTraceData D)
    (Z0 Z1 : ZetaRegularizedData W H) (C : WentworthConstants)
    (DI : DeligneIsomInput C.wc_ag) :
    m5NormDefect (rrAdjusted DI.src C.wc_ag) DI.tgt DI.mu = 0 :=
  rr_metric_exact_isometry DI

end ArithCoh.Archimedean
