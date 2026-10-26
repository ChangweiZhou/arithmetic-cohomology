import FaltingsRRActualFreeDualIndex
import FaltingsRRVerticalNativeCanonicalTraceHomotopy

/- The existing trace homotopy, not chosen
cohomology isomorphisms, identifies the two actual image-index cokernels.
The only finite-index step is the proved ordinary O_K-dual boundary theorem. -/
noncomputable section
set_option autoImplicit false
open NumberField ArithCoh ArithCoh.SerreLambda ArithCoh.Faltings.ActualRR
namespace ArithCoh.Faltings.RiemannRochConstruction

section ExactTraceSquare
variable {K P0 P1 Q0 Q1 U0 U1 V0 V1 : Type} [Field K] [NumberField K]
  [AddCommGroup P0] [Module (𝓞 K) P0] [AddCommGroup P1] [Module (𝓞 K) P1]
  [AddCommGroup Q0] [Module (𝓞 K) Q0] [AddCommGroup Q1] [Module (𝓞 K) Q1]
  [AddCommGroup U0] [Module (𝓞 K) U0] [AddCommGroup U1] [Module (𝓞 K) U1]
  [AddCommGroup V0] [Module (𝓞 K) V0] [AddCommGroup V1] [Module (𝓞 K) V1]
  [Module.Finite (𝓞 K) P1] [Module.Projective (𝓞 K) P1]
  [Module.Finite (𝓞 K) Q1] [Module.Projective (𝓞 K) Q1]
  {dP : P0 →ₗ[𝓞 K] P1} {dQ : Q0 →ₗ[𝓞 K] Q1}
  {dU : U0 →ₗ[𝓞 K] U1} {dV : V0 →ₗ[𝓞 K] V1}
  (f : TwoTermHom dP dQ) (g : TwoTermHom dU dV)
  (a : TwoTermHom dV (DRR.dualD dP)) (b : TwoTermHom dU (DRR.dualD dQ))
  (ha : IsQuasiIso a) (hb : IsQuasiIso b)
  (H : TwoTermHomotopy (a.comp g) ((dualHom f).comp b))

/-- H0 index of the ACTUAL target arrow equals the cokernel of the dual of
free H1 of the ACTUAL source arrow. The square is the supplied chain homotopy,
used below only with the accepted geometric naturality homotopy. -/
def actualTraceH0CokernelEquiv :
    (TwoTermH0 dV ⧸ LinearMap.range g.H0map) ≃ₗ[𝓞 K]
      Module.Dual (𝓞 K) (integralH1Free dP) ⧸
        LinearMap.range (actualTorsionFreeMap f.H1map).dualMap := by
  let e1 := actualCokernelEquivOfSquare
    (R := 𝓞 K) (M := TwoTermH0 dU) (N := TwoTermH0 dV)
    (P := TwoTermH0 (DRR.dualD dQ)) (Q := TwoTermH0 (DRR.dualD dP))
    g.H0map (dualHom f).H0map
    (LinearEquiv.ofBijective b.H0map hb.1)
    (LinearEquiv.ofBijective a.H0map ha.1) (by
      intro x
      have h := H0map_eq_of_homotopy H
      simpa only [TwoTermHom.H0map_comp, LinearMap.comp_apply] using
        LinearMap.congr_fun h x)
  let e2 := actualCokernelEquivOfSquare
    (R := 𝓞 K) (M := TwoTermH0 (DRR.dualD dQ)) (N := TwoTermH0 (DRR.dualD dP))
    (P := Module.Dual (𝓞 K) (integralH1Free dQ))
    (Q := Module.Dual (𝓞 K) (integralH1Free dP))
    (dualHom f).H0map
    (actualTorsionFreeMap f.H1map).dualMap
    (actualAmbientDualH0FreeEquiv dQ) (actualAmbientDualH0FreeEquiv dP)
    (fun x => LinearMap.congr_fun (actualAmbientDualH0Free_naturality f) x)
  exact e1.trans e2

/-- Free H1 index of the ACTUAL target arrow equals the cokernel of dual H0
of the ACTUAL source arrow, with its original negative-transpose sign. -/
def actualTraceH1FreeCokernelEquiv :
    (integralH1Free dV ⧸ LinearMap.range (actualTorsionFreeMap g.H1map)) ≃ₗ[𝓞 K]
      Module.Dual (𝓞 K) (TwoTermH0 dP) ⧸ LinearMap.range f.H0map.dualMap := by
  let e1 := actualCokernelEquivOfSquare (actualTorsionFreeMap g.H1map)
    (actualTorsionFreeMap (dualHom f).H1map)
    (actualTorsionFreeEquiv (LinearEquiv.ofBijective b.H1map hb.2))
    (actualTorsionFreeEquiv (LinearEquiv.ofBijective a.H1map ha.2)) (by
      intro x
      have h := H1map_eq_of_homotopy H
      simp only [TwoTermHom.H1map_comp] at h
      have hh := congrArg actualTorsionFreeMap h
      simpa only [actualTorsionFreeMap_comp, LinearMap.comp_apply] using
        LinearMap.congr_fun hh x)
  let e2 := actualCokernelEquivOfSquare (actualTorsionFreeMap (dualHom f).H1map)
    f.H0map.dualMap (actualAmbientDualH1FreeEquiv dQ)
    (actualAmbientDualH1FreeEquiv dP)
    (fun x => LinearMap.congr_fun (actualAmbientDualH1Free_naturality f) x)
  exact e1.trans e2

include ha hb H in
/-- The two finite free-cohomology indices really swap under the geometric
trace square. No norm/index identity is a hypothesis. -/
theorem actualTraceH0_index_eq_H1Free
    (hf : Function.Injective (actualTorsionFreeMap f.H1map))
    [Finite (integralH1Free dQ ⧸ LinearMap.range (actualTorsionFreeMap f.H1map))] :
    Nat.card (TwoTermH0 dV ⧸ LinearMap.range g.H0map) =
      Nat.card (integralH1Free dQ ⧸ LinearMap.range (actualTorsionFreeMap f.H1map)) := by
  letI : Module.FinitePresentation (𝓞 K) (integralH1Free dQ) :=
    Module.finitePresentation_of_finite (𝓞 K) _
  letI : Module.Projective (𝓞 K) (integralH1Free dQ) :=
    Module.Flat.projective_of_finitePresentation
  exact (Nat.card_congr (actualTraceH0CokernelEquiv f g a b ha hb H).toEquiv).trans
    (actualInjectiveFiniteCokernel_dual_card (actualTorsionFreeMap f.H1map) hf)

variable [Module.Finite (𝓞 K) Q0] [Module.Projective (𝓞 K) Q0]

include ha hb H in
theorem actualTraceH1Free_index_eq_H0 (hf : Function.Injective f.H0map)
    [Finite (TwoTermH0 dQ ⧸ LinearMap.range f.H0map)] :
    Nat.card (integralH1Free dV ⧸ LinearMap.range (actualTorsionFreeMap g.H1map)) =
      Nat.card (TwoTermH0 dQ ⧸ LinearMap.range f.H0map) := by
  letI : Module.IsTorsionFree (𝓞 K) Q0 :=
    (Submodule.isTorsionFree_iff_torsion_eq_bot).mpr Module.Flat.torsion_eq_bot
  letI : Module.FinitePresentation (𝓞 K) (TwoTermH0 dQ) :=
    Module.finitePresentation_of_finite (𝓞 K) _
  letI : Module.Projective (𝓞 K) (TwoTermH0 dQ) :=
    Module.Flat.projective_of_finitePresentation
  exact (Nat.card_congr (actualTraceH1FreeCokernelEquiv f g a b ha hb H).toEquiv).trans
    (actualInjectiveFiniteCokernel_dual_card f.H0map hf)

end ExactTraceSquare
end ArithCoh.Faltings.RiemannRochConstruction

/- Named full-type and transitive axiom audits on the original native index path. -/
#check @ArithCoh.Faltings.RiemannRochConstruction.actualTraceH0_index_eq_H1Free
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualTraceH0_index_eq_H1Free
#check @ArithCoh.Faltings.RiemannRochConstruction.actualTraceH1Free_index_eq_H0
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualTraceH1Free_index_eq_H0
