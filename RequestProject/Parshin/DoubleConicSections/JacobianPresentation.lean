import RequestProject.Parshin.DoubleConicSections.JacobianFiveAdic
import Mathlib.Tactic

/-!
# Exact Jacobian presentation associated to the actual double-conic chart

This is a proof about an explicit quotient A-module, NOT an assertion that
the quotient is already the actual module of Kähler differentials.
The remaining conormal/universal-derivation comparison is a separate task.

The relation generator (J,-T) encodes T du = J dy.  The map
  (r,s) |-> T*r + J*s
has this relation as its *entire* kernel, whenever explicit P,Q satisfy
  P*T + Q*J = 1.
All statements quantify over any commutative base ring; the actual Chart
and Z_5 specialisations instantiate the proven preceding certificates.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.DoubleConicSections

open ArithCoh.Parshin.ArithmeticWeierstrassContact

variable {A : Type*} [CommRing A]

/-- The Jacobian pair map in the order (dy,du). -/
def jacobianPairMap (T J : A) : (A × A) →ₗ[A] A where
  toFun v := T * v.1 + J * v.2
  map_add' v w := by
    change T * (v.1 + w.1) + J * (v.2 + w.2) =
      (T * v.1 + J * v.2) + (T * w.1 + J * w.2)
    ring
  map_smul' c v := by
    change T * (c * v.1) + J * (c * v.2) =
      c * (T * v.1 + J * v.2)
    ring

/-- The Jacobian relation is exactly the full kernel of the explicit map.
Neither regularity nor reducedness nor a domain hypothesis is needed. -/
theorem jacobianPairMap_kernel (T J P Q : A) (h : P*T+Q*J=1) :
    LinearMap.ker (jacobianPairMap T J) =
      Submodule.span A {((J,-T) : A × A)} := by
  ext v
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv' : T*v.1+J*v.2=0 := hv
    refine ⟨Q*v.1-P*v.2, ?_⟩
    apply Prod.ext
    · simp only [Prod.smul_fst, smul_eq_mul]
      change (Q*v.1-P*v.2)*J=v.1
      rw [mul_comm (Q*v.1-P*v.2) J]
      calc
        J*(Q*v.1-P*v.2) =
            (P*T+Q*J)*v.1-P*(T*v.1+J*v.2) := by ring
        _ = v.1 := by rw [h,hv']; ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      change (Q*v.1-P*v.2)*(-T)=v.2
      rw [mul_comm (Q*v.1-P*v.2) (-T)]
      calc
        (-T)*(Q*v.1-P*v.2) =
            (P*T+Q*J)*v.2-Q*(T*v.1+J*v.2) := by ring
        _ = v.2 := by rw [h,hv']; ring
  · rintro ⟨c,hc⟩
    rw [← hc]
    change T*(c*J)+J*(c*(-T))=0
    ring

/-- A split right inverse, whose coefficients are constructed rather than
chosen as an implicit module-projectivity hypothesis. -/
theorem jacobianPairMap_surjective (T J P Q : A) (h : P*T+Q*J=1) :
    Function.Surjective (jacobianPairMap T J) := by
  intro b
  refine ⟨(P*b,Q*b), ?_⟩
  change T*(P*b)+J*(Q*b)=b
  calc
    T*(P*b)+J*(Q*b)=(P*T+Q*J)*b := by ring
    _=b := by rw [h]; ring

/-- The genuine quotient by the Jacobian relation, still distinguished
from the actual Kähler module until the conormal map is constructed. -/
abbrev jacobianPresentedModule (T J : A) :=
  (A × A) ⧸ Submodule.span A {((J,-T) : A × A)}

/-- A constructive equivalence, from an explicit kernel and explicit
surjectivity: A² / A(J,-T) is a free rank-one A-module. -/
def jacobianPresentedEquiv (T J P Q : A) (h : P*T+Q*J=1) :
    jacobianPresentedModule T J ≃ₗ[A] A :=
  (Submodule.quotEquivOfEq _ _ (jacobianPairMap_kernel T J P Q h).symm).trans
    ((jacobianPairMap T J).quotKerEquivOfSurjective
      (jacobianPairMap_surjective T J P Q h))

variable {R : Type*} [CommRing R]

/-- This theorem uses the actual previously constructed AdjoinRoot chart
and its actual Jacobian Bezout coefficients. -/
theorem chart_jacobian_presented_free (a invTwo invDisc : R)
    (hTwo : invTwo*2=1) (hDisc : invDisc*(1-4*a^4)=1) :
    Nonempty
      (jacobianPresentedModule
        (2*chartU a -
          4*algebraMap R (Chart R a) a*chartZ a^3)
        (8*chartY a*chartZ a^3)
      ≃ₗ[Chart R a] Chart R a) := by
  obtain ⟨P,Q,hPQ⟩ :=
    chart_jacobian_unit_of_scalar_inverses a invTwo invDisc hTwo hDisc
  exact ⟨jacobianPresentedEquiv _ _ P Q hPQ⟩

/-- The complete algebraic presentation theorem for the actual 5-adic
test family: all unit conditions are discharged by proved facts over Z_5. -/
theorem z5_jacobian_presented_free (m : ℕ) (hm : 0<m) :
    Nonempty
      (jacobianPresentedModule
        (2*chartU ((5:Z5)^m) -
          4*algebraMap Z5 (Chart Z5 ((5:Z5)^m)) ((5:Z5)^m) *
            chartZ ((5:Z5)^m)^3)
        (8*chartY ((5:Z5)^m)*chartZ ((5:Z5)^m)^3)
      ≃ₗ[Chart Z5 ((5:Z5)^m)] Chart Z5 ((5:Z5)^m)) := by
  obtain ⟨P,Q,hPQ⟩ := z5_chart_jacobian_bezout m hm
  exact ⟨jacobianPresentedEquiv _ _ P Q hPQ⟩

end ArithCoh.Parshin.DoubleConicSections
