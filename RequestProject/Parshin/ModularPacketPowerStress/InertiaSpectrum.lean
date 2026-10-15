import RequestProject.Parshin.IntrinsicDescent.InertiaObstruction
import Mathlib.LinearAlgebra.Matrix.Trace
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.ModularPacketPowerStress.Spectrum

/-- Trace is invariant under conjugation. The geometric input below says
which traces involutions of the actual smooth plane quartic can have. -/
theorem trace_excludes_inverse {G A : Type*} [Group G] [Group A]
    (rho : A →* G) (tr : G → ℤ) (tau : G)
    (hcurve : ∀ a, rho a*rho a=1 → tr (rho a) = 6 ∨ tr (rho a) = -2)
    (hinv : tau*tau=1) (htrace : tr tau = 2 ∨ tr tau = -6) :
    ∀ a, rho a ≠ tau := by
  intro a ha
  have hc := hcurve a (by simpa [ha] using hinv)
  rw [ha] at hc
  omega

/-- A form cannot cancel either forbidden involution. This is a cocycle
statement; cohomological realization and finite unipotent inertia are inputs. -/
theorem stable_form_even {G A : Type*} [Group G] [Group A]
    (rho : A →* G) (tr : G → ℤ) (tau : G)
    (htau : tau*tau=1)
    (hcurve : ∀ a, rho a*rho a=1 → tr (rho a)=6 ∨ tr (rho a)= -2)
    (htrace : tr tau=2 ∨ tr tau= -6)
    (a : A) (e : ℕ) (hstable : rho a*tau^e=1) : Even e := by
  have hf : ∀ a, rho a ≠ tau := by
    intro a ha
    have hc := hcurve a (by simpa [ha] using htau)
    rw [ha] at hc
    omega
  exact ArithCoh.Parshin.IntrinsicDescent.Inertia.stable_form_requires_even
    rho tau htau hf a _ e rfl hstable

theorem quotient_genus_one (g : ℤ) (hRH : 4=2*(2*g-2)+4) : g=1 := by omega
theorem allowed_dimensions (plus minus : ℤ) (hsum : plus+minus=6)
    (hinvariants : plus=2) : minus=4 ∧ plus-minus= -2 := by omega
theorem forbidden_dimensions : (4:ℤ)-2=2 ∧ (0:ℤ)-6= -6 := by norm_num

/-- The determinant misses the two nontrivial characters in this packet. -/
def packetSigns : Fin 12 → ℚ := ![-1,-1,1,1,1,1,1,1,1,1,1,1]
theorem packet_determinant : (∏ j : Fin 12, packetSigns j)=1 := by decide +kernel
theorem packet_nontrivial_rank :
    ((List.finRange 12).filter (fun j => packetSigns j ≠ 1)).length=2 := by decide +kernel
theorem packet_fixed_dimension :
    ((List.finRange 12).filter (fun j => packetSigns j=1)).length=10 := by decide +kernel
theorem packet_involution : ∀ j, packetSigns j*packetSigns j=1 := by decide +kernel
end ArithCoh.Parshin.ModularPacketPowerStress.Spectrum
