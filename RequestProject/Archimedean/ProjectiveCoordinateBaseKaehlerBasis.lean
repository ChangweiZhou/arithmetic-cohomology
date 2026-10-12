import RequestProject.Archimedean.ProjectiveCoordinateKaehlerBasis
import RequestProject.Vasiu.KaehlerCoefficientChange

/-! Restore the original coefficient ring in the actual standard-chart
Kähler basis. The intermediate degree-zero ring is proved isomorphic to R
by its literal constant-polynomial map. -/

noncomputable section

open MvPolynomial HomogeneousLocalization

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

 def projectiveChartScalarMap (i : Fin (N + 1)) :
    R →+* Away (grading R N) (X i) :=
  (algebraMap (grading R N 0) (Away (grading R N) (X i))).comp (constants R N)

 def projectiveChartScalarAlgebra (i : Fin (N + 1)) :
    Algebra R (Away (grading R N) (X i)) :=
  (projectiveChartScalarMap R N i).toAlgebra

/-- The actual universal differentials of the N affine coordinates form
an R-relative basis, using the actual constant-polynomial scalar map. -/
 theorem projectiveCoordinateFraction_exists_baseKaehlerBasis (i : Fin (N + 1)) :
    letI := projectiveChartScalarAlgebra R N i
    ∃ b : Module.Basis {j : Fin (N + 1) // j ≠ i} (Away (grading R N) (X i))
        (KaehlerDifferential R (Away (grading R N) (X i))),
      ∀ j, b j = KaehlerDifferential.D R (Away (grading R N) (X i))
        (coordinateFraction R N i j.val) := by
  let A := Away (grading R N) (X i)
  let B := grading R N 0
  letI algRB : Algebra R B := (constants R N).toAlgebra
  letI : SMul R B := algRB.toSMul
  letI algRA : Algebra R A := projectiveChartScalarAlgebra R N i
  letI : SMul R A := algRA.toSMul
  letI algBA : Algebra B A := inferInstance
  letI : SMul B A := algBA.toSMul
  letI : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq' rfl
  let e : R ≃ₐ[R] B :=
    { __ := RingEquiv.ofBijective (constants R N) (constants_bijective R N)
      commutes' := fun _ => rfl }
  letI : Algebra.FormallyUnramified R B := Algebra.FormallyUnramified.of_equiv e
  obtain ⟨b, hb⟩ := projectiveCoordinateFraction_exists_kaehlerBasis R N i
  let τ : KaehlerDifferential R A ≃ₗ[A] KaehlerDifferential B A :=
    VasiuICM.kaehlerCoefficientChangeEquiv R B A
  refine ⟨b.map τ.symm, ?_⟩
  intro j
  rw [Module.Basis.map_apply, hb]
  exact VasiuICM.kaehlerCoefficientChangeEquiv_symm_D R B A _

end ArithCoh.Projective
