import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriContactNormalForm
variable {k : Type*} [Field k]

def arcVariables (n m : ℕ) (a : k) : Fin 6 → PowerSeries k :=
  fun i => if i=0 then PowerSeries.X^n else
    if i=1 then PowerSeries.C a*PowerSeries.X^m else 0

lemma arc_hasSubst (n m : ℕ) (a : k) (hn : 0<n) (hm : 0<m) :
    MvPowerSeries.HasSubst (arcVariables n m a) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (by
    intro i
    change PowerSeries.constantCoeff (arcVariables n m a i)=0
    simp only [arcVariables]
    split_ifs <;> simp [ne_of_gt hn, ne_of_gt hm])

/-- An actual all-series homomorphism from the six-parameter formal ring.
No geometric deformation family is assumed or constructed by this map. -/
def contactArc (n m : ℕ) (a : k) (hn : 0<n) (hm : 0<m) :
    MvPowerSeries (Fin 6) k →ₐ[k] PowerSeries k :=
  MvPowerSeries.substAlgHom (arc_hasSubst n m a hn hm)

@[simp] theorem contactArc_X (n m : ℕ) (a : k) (hn : 0<n) (hm : 0<m) (i : Fin 6) :
    contactArc n m a hn hm (MvPowerSeries.X i) = arcVariables n m a i :=
  MvPowerSeries.substAlgHom_X _ _

def formalPetriEquation : MvPowerSeries (Fin 6) k :=
  MvPowerSeries.X 0 ^2 * MvPowerSeries.X 1

theorem arc_equation (n m : ℕ) (a : k) (hn : 0<n) (hm : 0<m) :
    contactArc n m a hn hm formalPetriEquation =
      PowerSeries.C a * PowerSeries.X^(2*n+m) := by
  simp only [formalPetriEquation, map_mul, map_pow, contactArc_X]
  simp only [arcVariables, if_neg (by decide : (1:Fin 6) ≠ 0), ite_true]
  rw [← pow_mul, pow_add, Nat.mul_comm n 2]
  ring

lemma unit_series_order (u : (PowerSeries k)ˣ) : (u:PowerSeries k).order=0 := by
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · simpa using (u.isUnit.map (PowerSeries.constantCoeff)).ne_zero
  · intro i hi
    omega

/-- Exact contact order of the pulled-back actual formal normal-form section,
including every unit frame factor. -/
theorem contact_order (n m : ℕ) (a : k) (ha : a≠0)
    (hn : 0<n) (hm : 0<m) (u : (MvPowerSeries (Fin 6) k)ˣ) :
    (contactArc n m a hn hm ((u:MvPowerSeries (Fin 6) k)*formalPetriEquation)).order =
      (2*n+m:ℕ) := by
  rw [map_mul, arc_equation, PowerSeries.order_mul]
  have hu := (u.isUnit.map (contactArc n m a hn hm).toRingHom)
  obtain ⟨v,hv⟩ := hu
  change (v:PowerSeries k) = contactArc n m a hn hm (u:MvPowerSeries (Fin 6) k) at hv
  rw [←hv,unit_series_order,zero_add,PowerSeries.order_mul,PowerSeries.order_X_pow]
  have hc : (PowerSeries.C a).order=0 := by
    apply PowerSeries.order_eq_nat.mpr
    exact ⟨by simpa using ha,by intro i hi; omega⟩
  rw [hc,zero_add]

/-- Fixed smoothing thickness one admits unbounded contact order in the
actual formal ring. This is not a family-algebraization theorem. -/
theorem unbounded_fixed_thickness (B : ℕ) :
    ∃ m : ℕ, 0<m ∧ B < 2*1+m := by
  exact ⟨B+1,by omega,by omega⟩

/-- No real linear-in-thickness bound can hold for all these formal orders. -/
theorem no_uniform_linear_bound (c C : ℝ) :
    ∃ m : ℕ, 0<m ∧ c*1+C < 2*1+(m:ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (c+C)
  refine ⟨m+1,by omega,?_⟩
  push_cast
  linarith
/-- The obstruction is expressed in the orders of the actual substitution
maps, not only as an inequality between abstract integers. -/
theorem no_uniform_arc_order_bound (c C : ℝ) :
    ∃ m : ℕ, ∃ hm : 0<m,
      c+C < ((contactArc 1 m (1:k) (by decide) hm
        formalPetriEquation).order.toNat : ℝ) := by
  obtain ⟨m,hm,hbound⟩ := no_uniform_linear_bound c C
  refine ⟨m,hm,?_⟩
  have ho := contact_order 1 m (1:k) one_ne_zero (by decide) hm
    (1:(MvPowerSeries (Fin 6) k)ˣ)
  simp only [Units.val_one,one_mul] at ho
  rw [ho]
  simpa [ENat.toNat_add] using hbound
end ArithCoh.Parshin.PetriContactNormalForm
