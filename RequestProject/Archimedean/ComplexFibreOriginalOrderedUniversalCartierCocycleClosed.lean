import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalTensorSheafDescent
import RequestProject.RelativeCanonical.GeneratingCartierTransition

/-!
# CLOSE the actual ORIGINAL double Cartier cocycle overlap equation

The preceding iteration reduced genuine universal double
flatness to the categorical identity
    g_ID(p,q) = g_I1(p,q) * g_I2(p,q)
of ACTUAL ideal MODULE SHEAF transition sections.

The previous proof was conditional because coordinates were
obtained from a long free-sheaf equivalence whose connection
to the literal regular Cartier generator remained unproved.

We repair that by selecting the canonical alternate
trivialization produced directly by the ACTUAL generating
Cartier section. The new GenericGeneratingCartierTransition
lemma proves that on EVERY open W⊆U_p∩U_q, without
assuming W affine,
    g_I(p,q) * restriction(t_p) = restriction(t_q).
This follows from the original ideal-sheaf module inclusion
and the exact generating-section normalization.

Apply the lemma to the three ACTUAL original ideals,
using equations t1, t2 and t1*t2. Multiplying the first
two equations gives
    (g_I1*g_I2)*restriction(t1*t2)
         = restriction(t1'*t2'),
which equals the product-ideal transition equation.
Cancellation by restriction(t1*t2) is justified on the
nonaffine overlap by the proved actual IsFrameOn and
the monic inclusion of the TRUE double ideal module in
O_T, NOT by an unsupported assumption of flatness of
restriction on arbitrary opens.

This produces the previously MISSING unconditional
OriginalUniversalCartierCocycleProductCondition for the
original universal double divisor D=V(I1I2), including
the nonreduced collision diagonal.

The actual global sheaf tensor iso is then obtained by
applying the existing chartTensorIso to THIS constructed
overlap proof; no cocycle equality hypothesis is supplied
by the caller.

The separate MAP-INCLUSION coherence needed to equate
the supported incidence ideal quotient with the second
section's restricted first ideal is still open.

Source-only, no Lean/Lake/CI or new branch. U status.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual three Cartier ideal-line cocycles on the
TRUE common original geometric atlas obey the PRODUCT
overlap equation, including collision. No chosen unit
or abstract free-line cocycle appears as a hypothesis. -/
theorem originalUniversalCartierCocycleProduct_proved :
    OriginalUniversalCartierCocycleProductCondition C σ := by
  intro p q
  let X := complexFibreOriginalOrderedDoubleTotal C σ
  let W : X.Opens := p.U.1 ⊓ q.U.1
  let hp : W ≤ p.U.1 := inf_le_left
  let hq : W ≤ q.U.1 := inf_le_right
  let ρp : Γ(X,p.U.1) →+* Γ(X,W) :=
    (X.presheaf.map (homOfLE hp).op).hom
  let ρq : Γ(X,q.U.1) →+* Γ(X,W) :=
    (X.presheaf.map (homOfLE hq).op).hom
  let g1 : Γ(X,W) := (originalUniversalCartierFirstCocycle C σ).transition p q
  let g2 : Γ(X,W) := (originalUniversalCartierSecondCocycle C σ).transition p q
  let gd : Γ(X,W) := (originalUniversalCartierDoubleCocycle C σ).transition p q
  have h1 :
      g1 * ρp p.t1 = ρq q.t1 := by
    have h := regularEquationGeneratingTransition_mul
      (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker
      p.U q.U p.t1 q.t1
      p.regular1 q.regular1 p.firstEq q.firstEq W hp hq
    change g1 * ρp p.t1 = ρq q.t1 at h
    exact h
  have h2 :
      g2 * ρp p.t2 = ρq q.t2 := by
    have h := regularEquationGeneratingTransition_mul
      (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker
      p.U q.U p.t2 q.t2
      p.regular2 q.regular2 p.secondEq q.secondEq W hp hq
    change g2 * ρp p.t2 = ρq q.t2 at h
    exact h
  have hd :
      gd * ρp (p.t1*p.t2) = ρq (q.t1*q.t2) := by
    have h := regularEquationGeneratingTransition_mul
      (complexFibreOriginalOrderedDoubleIdeal C σ)
      p.U q.U (p.t1*p.t2) (q.t1*q.t2)
      (OriginalUniversalCartierPairChart.regularDouble C σ p)
      (OriginalUniversalCartierPairChart.regularDouble C σ q)
      (OriginalUniversalCartierPairChart.doubleEq C σ p)
      (OriginalUniversalCartierPairChart.doubleEq C σ q)
      W hp hq
    change gd * ρp (p.t1*p.t2) = ρq (q.t1*q.t2) at h
    exact h
  have hprod :
      gd * ρp (p.t1*p.t2) = (g1*g2) * ρp (p.t1*p.t2) := by
    calc
      gd * ρp (p.t1*p.t2) = ρq (q.t1*q.t2) := hd
      _ = (ρq q.t1)*(ρq q.t2) := map_mul _ _ _
      _ = (g1 * ρp p.t1)*(g2 * ρp p.t2) := by rw [h1,h2]
      _ = (g1*g2)*ρp (p.t1*p.t2) := by rw [map_mul]; ring
  have hc := regularEquation_cancel_on_open
    (complexFibreOriginalOrderedDoubleIdeal C σ)
    p.U (p.t1*p.t2)
    (OriginalUniversalCartierPairChart.regularDouble C σ p)
    (OriginalUniversalCartierPairChart.doubleEq C σ p)
    W hp gd (g1*g2) hprod
  change gd = g1*g2 at hc
  exact hc

/-- UNCONDITIONAL source-level global isomorphism of the
tensor sheaf of the two TRUE original section ideals
and the actual PRODUCT double-divisor ideal sheaf.
Its overlap hypothesis is proved above, not assumed. -/
noncomputable def originalUniversalCartierTensorSheafIso_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    sheafTensor
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules)
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules) ≅
      (complexFibreOriginalOrderedDoubleIdeal C σ).toModules :=
  originalUniversalCartierTensorSheafIso C σ hSmooth
    (originalUniversalCartierCocycleProduct_proved C σ)

/-- The true original universal reverse-order tensor
sheaf isomorphism is also unconditional at source level,
with no artificial sign or point-distinctness premise. -/
noncomputable def originalUniversalCartierTensorSheafIso_reverse_proved
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    sheafTensor
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules)
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules) ≅
      (complexFibreOriginalOrderedDoubleIdeal C σ).toModules :=
  originalUniversalCartierTensorSheafIso_reverse C σ hSmooth
    (originalUniversalCartierCocycleProduct_proved C σ)

end ArithCoh.Archimedean
