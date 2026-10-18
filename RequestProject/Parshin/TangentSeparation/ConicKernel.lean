module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.TangentSeparation

/-- Restriction of six quadratic coefficients to [1:x:x²], collecting powers
1,x,x²,x³,x⁴. This is the actual polynomial substitution, not a sheaf map. -/
def conicRestriction {K : Type*} [CommRing K] (q : Fin 6 → K) : Fin 5 → K :=
  ![q 0, q 1, q 2+q 3, q 4, q 5]

theorem conic_substitution {K : Type*} [CommRing K] (q : Fin 6 → K) (x : K) :
    q 0 + q 1*x + q 2*x^2 + q 3*x^2 + q 4*x^3 + q 5*x^4 =
    conicRestriction q 0 + conicRestriction q 1*x +
      conicRestriction q 2*x^2 + conicRestriction q 3*x^3 +
      conicRestriction q 4*x^4 := by simp [conicRestriction]; ring

theorem conic_kernel {K : Type*} [CommRing K] (q : Fin 6 → K) :
    conicRestriction q = 0 ↔ ∃ c : K, q = ![0,0,c,-c,0,0] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    simp [conicRestriction] at h0 h1 h2 h3 h4
    refine ⟨q 2, ?_⟩
    funext i
    fin_cases i <;> simp_all
    linear_combination h2
  · rintro ⟨c, rfl⟩
    funext i
    fin_cases i <;> simp [conicRestriction]

end ArithCoh.Parshin.TangentSeparation
