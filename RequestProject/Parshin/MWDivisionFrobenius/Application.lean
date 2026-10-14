import RequestProject.Parshin.MWDivisionFrobenius.Amplification
import RequestProject.Parshin.MWDivisionFrobenius.ParameterArithmetic
import RequestProject.Parshin.MWDivisionFrobenius.StreamLoss
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.MWDivisionFrobenius.Application
open Error

theorem proximity_from_division {G : Type*} [AddCommGroup G] [AddGroup.FG G]
    (canonical parameter proximity : G → ℝ) (admissible : G → Prop)
    (A b C0 : ℝ) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hParameter : ∀ P, 0 ≤ parameter P) (hCanonical : ∀ P, 0 ≤ canonical P)
    (hQuadratic : ∀ m : ℕ, ∀ Q, canonical (m • Q)=(m:ℝ)^2*canonical Q)
    (hParallelogram : ∀ P R, canonical (P+R)+canonical (P-R)=2*canonical P+2*canonical R)
    (hComparison : ∀ P, canonical P ≤ b*parameter P+C0)
    (hWeak : ∀ m : ℕ, 2 ≤ m → ∀ R : G, ∃ c : ℝ,
      ∀ Q, admissible (m • Q+R) → proximity (m • Q+R) ≤ A*canonical Q+c) :
    UpperSmall (fun P : {P // admissible P} => parameter P.val)
      (fun P => proximity P.val) := by
  intro ε hε
  obtain ⟨C,hC⟩ := Approximation.division_amplified_approximation canonical parameter proximity admissible
    A b C0 hA hb hParameter hCanonical hQuadratic hParallelogram hComparison hWeak ε hε
  exact ⟨C,fun P => hC P.val P.property⟩

/-- Full chain from fixed-place proximity control to strict ordinary loss.
Logarithmic stable-family and analytic growth are separate inputs. None of
the sublinear cost conclusions is inserted as a renamed hypothesis. -/
theorem fixed_place_control_implies_loss {X : Type*}
    (u v proximity exceptionV exceptionDelta Ws Wt hs ht Ds Dt Delta V DsS δs δt ds dt : X → ℝ)
    (hu : ∀ x, 0<u x) (hv : ∀ x, v x ≠ 0) (hDeltaNe : ∀ x, v x^4-432*u x^4 ≠ 0)
    (hHeight : ∀ x, 0 ≤ Parameter.H (u x) (v x))
    (hprox : UpperSmall (fun x => Parameter.H (u x) (v x)) proximity)
    (AR AC AV AD AS AT CR CC CV CD CS CT c targetLower : ℝ)
    (hAR : 0 ≤ AR) (hAC : 0 ≤ AC) (hAV : 0 ≤ AV) (hAD : 0 ≤ AD) (hAS : 0 ≤ AS) (hAT : 0 ≤ AT)
    (hRatio : ∀ x, |Real.log (|v x/u x|)| ≤ AR*proximity x+CR)
    (hCusp : ∀ x, |Real.log (|(v x/u x)^4-432|)| ≤ AC*proximity x+CC)
    (hEV : ∀ x, |exceptionV x| ≤ AV*proximity x+CV)
    (hED : ∀ x, |exceptionDelta x| ≤ AD*proximity x+CD)
    (hDsNonneg : ∀ x, 0 ≤ DsS x)
    (hSourceD : ∀ x, DsS x ≤ AS*proximity x+CS)
    (hSourceDelta : ∀ x, δs x ≤ AT*proximity x+CT)
    (hVpartition : ∀ x, V x=Real.log |v x|-exceptionV x)
    (hDpartition : ∀ x, Delta x=Real.log |v x^4-432*u x^4|-exceptionDelta x)
    (hledger : ∀ x, 4*(Ds x-Dt x) ≤ Delta x/2-(7/3)*V x+4*DsS x)
    (hNs : ∀ x, 12*hs x=Ws x+Ds x+δs x-c) (hNt : ∀ x, 12*ht x=Wt x+Dt x+δt x-c)
    (hIsogeny : ∀ x, ht x-hs x ≤ Real.log 64/2)
    (hTarget : ∀ x, targetLower ≤ δt x) (hField : ∀ x, ds x ≤ dt x) :
    ∀ ε : ℝ, 0<ε → ∃ C : ℝ, ∀ x,
      PolarizationSwitch.ordinaryScore (Wt x) (Dt x) (δt x) (dt x)-
        PolarizationSwitch.ordinaryScore (Ws x) (Ds x) (δs x) (ds x) ≤
      (-1/3+ε)*Parameter.H (u x) (v x)+C := by
  have hR := small_of_domination hHeight hprox AR CR hAR hRatio
  have hC := small_of_domination hHeight hprox AC CC hAC hCusp
  obtain ⟨hU,hV,hD⟩ := Parameter.parameter_leading_forms u v hu hv hDeltaNe hHeight hR hC
  have hEV' := small_of_domination hHeight hprox AV CV hAV hEV
  have hED' := small_of_domination hHeight hprox AD CD hAD hED
  obtain ⟨hVS,hDS⟩ := Parameter.outside_S_leading_forms
    (fun x => Parameter.H (u x) (v x)) (fun x => Real.log |v x|)
    (fun x => Real.log |v x^4-432*u x^4|) exceptionV exceptionDelta V Delta
    hHeight hV hD hEV' hED' hVpartition hDpartition
  obtain ⟨hSourceNodes,hSourceAnalytic⟩ := Stream.fixed_family_errors
    (fun x => Parameter.H (u x) (v x)) proximity DsS δs hHeight hprox
    AS AT CS CT hAS hAT hDsNonneg hSourceD hSourceDelta
  exact Stream.strict_stream_loss (fun x => Parameter.H (u x) (v x)) Ws Wt hs ht Ds Dt
    Delta V DsS δs δt ds dt c targetLower hHeight hDS hVS hSourceNodes hSourceAnalytic
    hledger hNs hNt hIsogeny hTarget hField
end ArithCoh.Parshin.MWDivisionFrobenius.Application
