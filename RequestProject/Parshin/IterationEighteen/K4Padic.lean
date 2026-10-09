import RequestProject.Parshin.IterationEighteen.K4Local
import RequestProject.Parshin.IterationSixteen.PadicLifts

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationEighteen
variable {R : Type*} [CommRing R]
def k4ValueUnit : Fin 6 → ℕ := ![1,1,1,2,2,2]
def k4LiftRemainder (i : Fin 6) (u v : R) : R := ![
(343)*u^4+(7)*u^2*v^1+(7)*u^1*v^2+(1)*u^1*v^1+(343)*v^4,
(343)*u^4+(7)*u^2*v^1+(7)*u^1*v^2+(1)*u^1*v^1+(343)*v^4,
(343)*u^4+(7)*u^2*v^1+(7)*u^1*v^2+(1)*u^1*v^1+(343)*v^4,
(343)*u^4+(7)*u^2*v^1+(-1)*u^2+(7)*u^1*v^2+(-1)*u^1*v^1+(343)*v^4+(-196)*v^3+(42)*v^2+(-4)*v^1,
(343)*u^4+(7)*u^2*v^1+(-1)*u^2+(7)*u^1*v^2+(-1)*u^1*v^1+(343)*v^4+(-196)*v^3+(42)*v^2+(-4)*v^1,
(343)*u^4+(-196)*u^3+(7)*u^2*v^1+(42)*u^2+(7)*u^1*v^2+(-1)*u^1*v^1+(-4)*u^1+(343)*v^4+(-1)*v^2] i

theorem k4_all_lift_identity (i : Fin 6) (u v : R) :
    k4Chart i ((k4NodeFirst i:R)+7*u) ((k4NodeSecond i:R)+7*v)=
      7*((k4ValueUnit i:R)+7*k4LiftRemainder i u v) := by
  rw [(k4_chart_uniform i _ _).1]
  fin_cases i <;> norm_num [k4NodeFirst,k4NodeSecond,k4ValueUnit,k4LiftRemainder] <;> ring

theorem k4_unit_coprime (i : Fin 6) : (k4ValueUnit i).Coprime 7 := by
  fin_cases i <;> decide

/-- Every actual 7-adic lift of all six residual points has equation
valuation one. This does not claim completed scheme node coordinates. -/
theorem k4_all_padic_lift_orders (i : Fin 6) (u v : ℤ_[7]) :
    IsDiscreteValuationRing.addVal ℤ_[7]
      (k4Chart i ((k4NodeFirst i:ℤ_[7])+7*u) ((k4NodeSecond i:ℤ_[7])+7*v))=1 := by
  rw [k4_all_lift_identity]
  exact IterationSixteen.padic_first_order _ (k4_unit_coprime i) _

end ArithCoh.Parshin.IterationEighteen
