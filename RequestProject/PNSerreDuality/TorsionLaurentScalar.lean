module

public import RequestProject.PNSerreDuality.TorsionCokernelRegression
public import RequestProject.PNSerreDuality.TwoTermCechComparison

/-! The genuine multiplication-by-two map has exactly the constant Laurent matrix. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

theorem p1TwoTwistMap_sigma :
    chartSigma p1TwoTwistMap 0 = Finsupp.single (0 : Fin 2 → ℤ) (2 : ℤ) := by
  have hI : ({0} : Finset (Fin 2)).Nonempty := singleton_nonempty _
  have hadm : Adm (0 : ℤ) {0} (Finsupp.single (0 : Fin 2 → ℤ) (1 : ℤ)) := by
    intro α hα
    have ha : α = 0 := mem_singleton.1 (Finsupp.support_single_subset hα)
    subst α
    constructor
    · simp
    · intro i hi
      have := mem_neg.1 hi
      simp at this
  obtain ⟨s, hs⟩ := (mem_range_Λ_iff (R := ℤ) (N := 1) 0 hI _).2 hadm
  have h := Λ_twistHom p1TwoTwistMap hI s 0
  rw [p1TwoTwistMap_app, map_add, hs] at h
  change Finsupp.single (0 : Fin 2 → ℤ) (1 : ℤ) + Finsupp.single 0 1 =
    toLaurentAlg (chartSigma p1TwoTwistMap 0) * 1 at h
  rw [mul_one] at h
  simpa only [← Finsupp.single_add] using h.symm

theorem p1TwoTwistMap_mulCochain (x : (constSys (Fin 2) ℤ).Cochain) :
    mulCochain (chartSigma p1TwoTwistMap 0) x = (2 : ℤ) • x := by
  rw [p1TwoTwistMap_sigma]
  funext I
  change toLaurentAlg (Finsupp.single (0 : Fin 2 → ℤ) (2 : ℤ)) * toLaurentAlg (x I) =
    (2 : ℤ) • x I
  have htwo : toLaurentAlg (Finsupp.single (0 : Fin 2 → ℤ) (2 : ℤ)) = 1 + 1 := by
    change AddMonoidAlgebra.single (0 : Fin 2 → ℤ) (1 + 1 : ℤ) = 1 + 1
    rw [AddMonoidAlgebra.single_add]
    rfl
  rw [htwo, add_mul, one_mul, two_smul]
  rfl

end ArithCoh.PNSerre
