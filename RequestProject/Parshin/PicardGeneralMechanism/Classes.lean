import RequestProject.Parshin.IterationForty.IntegralDiscriminant
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardGeneralMechanism

/-- Rational class computation in any rational Chow/Picard module.
The geometric GRR identities are explicit inputs; no integral section is built. -/
theorem grr_class_relation {A : Type*} [AddCommGroup A] [Module ℚ A]
    (lambda lambda₂ kappa boundary petri : A)
    (h₁ : (12:ℚ) • lambda=kappa+boundary)
    (h₂ : (12:ℚ) • lambda₂=(13:ℚ) • kappa+boundary)
    (hI : petri=lambda₂-(4:ℚ) • lambda) :
    (9:ℚ) • lambda=petri+boundary := by
  have hz : (12:ℚ) • (lambda₂-(13:ℚ) • lambda+boundary)=0 := by
    calc
      _ = (12:ℚ) • lambda₂-(13:ℚ) • ((12:ℚ) • lambda)+(12:ℚ) • boundary := by module
      _ = 0 := by rw [h₁,h₂]; module
  have hh : lambda₂-(13:ℚ) • lambda+boundary=0 :=
    (smul_eq_zero.mp hz).resolve_left (by norm_num)
  rw [hI]
  calc
    _ = (lambda₂-(4:ℚ) • lambda+boundary)-(lambda₂-(13:ℚ) • lambda+boundary) := by module
    _ = _ := by rw [hh,sub_zero]

/-- The square Petri rank is specific to genus three (and genus two). -/
theorem petri_rank_gap (g : ℤ) :
    g*(g+1)-2*(3*g-3)=(g-2)*(g-3) := by ring

theorem higher_genus_rank_gap (g : ℤ) (hg : 4 ≤ g) :
    3*g-3<g*(g+1)/2 := by
  have hp : 0<(g-2)*(g-3) := mul_pos (by omega) (by omega)
  have hp2 : 2≤(g-2)*(g-3) := by
    nlinarith [mul_nonneg (by omega : 0≤g-4) (by omega : 0≤g-3)]
  have he := petri_rank_gap g
  have hgap : 2*(3*g-3)+2≤g*(g+1) := by nlinarith
  omega
end ArithCoh.Parshin.PicardGeneralMechanism
