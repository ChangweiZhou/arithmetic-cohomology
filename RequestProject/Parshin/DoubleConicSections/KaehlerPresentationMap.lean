import RequestProject.Parshin.DoubleConicSections.JacobianPresentation
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Tactic

/-!
# Genuine map from the Jacobian quotient to the actual Kähler module

No chart smoothness or freeness is assumed. The *actual universal
derivation* kills the Jacobian relation, by differentiating the actual
AdjoinRoot defining equations. This yields a canonical A-linear map
from the explicitly calculated rank-one presentation to
KaehlerDifferential R (Chart R a).

Injectivity and surjectivity of this map, and the global
dualizing-sheaf identification, are explicitly NOT asserted here.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections

variable {R : Type*} [CommRing R]

/-- The actual universal differentials of the two algebra generators. -/
def chartUniversalPairMap (a : R) :
    (Chart R a × Chart R a) →ₗ[Chart R a]
      KaehlerDifferential R (Chart R a) where
  toFun v :=
    v.1 • KaehlerDifferential.D R (Chart R a) (chartY a) +
      v.2 • KaehlerDifferential.D R (Chart R a) (chartU a)
  map_add' v w := by
    change (v.1+w.1) • KaehlerDifferential.D R (Chart R a) (chartY a) +
      (v.2+w.2) • KaehlerDifferential.D R (Chart R a) (chartU a) =
      (v.1 • KaehlerDifferential.D R (Chart R a) (chartY a) +
      v.2 • KaehlerDifferential.D R (Chart R a) (chartU a)) +
      (w.1 • KaehlerDifferential.D R (Chart R a) (chartY a) +
      w.2 • KaehlerDifferential.D R (Chart R a) (chartU a))
    module
  map_smul' c v := by
    change (c*v.1) • KaehlerDifferential.D R (Chart R a) (chartY a) +
      (c*v.2) • KaehlerDifferential.D R (Chart R a) (chartU a) =
      c • (v.1 • KaehlerDifferential.D R (Chart R a) (chartY a) +
           v.2 • KaehlerDifferential.D R (Chart R a) (chartU a))
    module

/-- Real differentiation, not a symbolic relation, kills (J,-T). -/
theorem chartUniversalPairMap_relation (a : R) :
    chartUniversalPairMap a
      (8*chartY a*chartZ a^3,
       -(2*chartU a - 4*algebraMap R (Chart R a) a*chartZ a^3)) = 0 := by
  have h := derivation_eliminated_relation a
    (KaehlerDifferential.D R (Chart R a))
  change (2*chartU a - 4*algebraMap R (Chart R a) a*chartZ a^3) •
      KaehlerDifferential.D R (Chart R a) (chartU a) =
    (8*chartY a*chartZ a^3) •
      KaehlerDifferential.D R (Chart R a) (chartY a) at h
  change (8*chartY a*chartZ a^3) •
      KaehlerDifferential.D R (Chart R a) (chartY a) +
      (-(2*chartU a - 4*algebraMap R (Chart R a) a*chartZ a^3)) •
      KaehlerDifferential.D R (Chart R a) (chartU a) = 0
  rw [neg_smul]
  exact sub_eq_zero.mpr h.symm

theorem chartUniversalPairMap_relation_span_le_kernel (a : R) :
    Submodule.span (Chart R a)
      {((8*chartY a*chartZ a^3,
          -(2*chartU a -
            4*algebraMap R (Chart R a) a*chartZ a^3)) :
          Chart R a × Chart R a)} ≤
        LinearMap.ker (chartUniversalPairMap a) := by
  rw [Submodule.span_le]
  intro v hv
  have he : v =
      ((8*chartY a*chartZ a^3,
          -(2*chartU a -
            4*algebraMap R (Chart R a) a*chartZ a^3)) :
          Chart R a × Chart R a) := Set.mem_singleton_iff.mp hv
  subst v
  exact LinearMap.mem_ker.mpr (chartUniversalPairMap_relation a)

/-- Canonical map to the ACTUAL Kähler module, constructed from the real
differentiation and the proved killed relation. No equivalence is assumed. -/
def chartPresentedToKaehlerCanonical (a : R) :
    jacobianPresentedModule
      (2*chartU a - 4*algebraMap R (Chart R a) a*chartZ a^3)
      (8*chartY a*chartZ a^3) →ₗ[Chart R a]
        KaehlerDifferential R (Chart R a) :=
  (Submodule.span (Chart R a)
    {((8*chartY a*chartZ a^3,
        -(2*chartU a -
          4*algebraMap R (Chart R a) a*chartZ a^3)) :
        Chart R a × Chart R a)}).liftQ
      (chartUniversalPairMap a)
      (chartUniversalPairMap_relation_span_le_kernel a)

end ArithCoh.Parshin.DoubleConicSections
