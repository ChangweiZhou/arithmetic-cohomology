import RequestProject.Parshin.PetriWronskianBoundary.PrincipalParts
import RequestProject.Parshin.PicardToricIntegration.CompletedChart
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PetriWronskianBoundary
open PicardToricIntegration
variable {R : Type*} [CommRing R]

/-- Actual opposite-branch product in the completed node. This constructs
the divided local product, without asserting global sheaf extension. -/
theorem node_mixed_product (s : R) (a b : SeriesNode s) :
    (seriesV s*a)*(seriesU s*b) =
      algebraMap R (SeriesNode s) s * (a*b) := by
  calc
    _ = (seriesU s*seriesV s)*(a*b) := by ring
    _ = _ := by rw [series_node_relation]

/-- Four ordinary directions plus two mixed principal-part directions.
Top corrections are arbitrary and have no effect on the determinant. -/
def boundaryPacket (s : R) (O : Matrix (Fin 4) (Fin 4) R)
    (B : Matrix (Fin 4) (Fin 2) R) (a b c : PowerSeries R) :
    Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) R :=
  Matrix.fromBlocks O (s • B) 0 (s • principalPartMatrix (a*b) (a*c))

theorem boundaryPacket_det (s : R) (O : Matrix (Fin 4) (Fin 4) R)
    (B : Matrix (Fin 4) (Fin 2) R) (a b c : PowerSeries R) :
    (boundaryPacket s O B a b c).det =
      s^2 * (O.det * (PowerSeries.coeff 0 a)^2 * wronskian b c) := by
  rw [boundaryPacket, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    principalPartMatrix_det, wronskian_common_factor]
  simp only [Fintype.card_fin]
  ring

theorem boundaryPacket_smoothing_square_dvd (s : R)
    (O : Matrix (Fin 4) (Fin 4) R) (B : Matrix (Fin 4) (Fin 2) R)
    (a b c : PowerSeries R) : s^2 ∣ (boundaryPacket s O B a b c).det := by
  rw [boundaryPacket_det]
  exact dvd_mul_right _ _

theorem residual_unit_iff (O : Matrix (Fin 4) (Fin 4) R)
    (a b c : PowerSeries R) (hO : IsUnit O.det)
    (ha : IsUnit (PowerSeries.coeff 0 a)) :
    IsUnit (O.det * (PowerSeries.coeff 0 a)^2 * wronskian b c) ↔
      IsUnit (wronskian b c) :=
  by simp only [IsUnit.mul_iff, hO, ha.pow 2, true_and]

/-- The reduced packet, over an actual residue field, has full rank exactly
when the pointed Wronskian is nonzero. -/
theorem residue_principal_parts_surjective_iff {k : Type*} [Field k]
    (a b c : PowerSeries k) (ha : PowerSeries.coeff 0 a ≠ 0) :
    Function.Surjective (principalPartMatrix (a*b) (a*c)).mulVec ↔
      wronskian b c ≠ 0 := by
  rw [principal_parts_span_iff a b c (isUnit_iff_ne_zero.mpr ha), isUnit_iff_ne_zero]
/-- Actual scalar reduction of the residual determinant vanishes exactly
with the Wronskian when the ordinary and elliptic factors are units. -/
theorem residual_reduction_zero_iff {k : Type*} [Field k] (φ : R →+* k)
    (O : Matrix (Fin 4) (Fin 4) R) (a b c : PowerSeries R)
    (hO : IsUnit O.det) (ha : IsUnit (PowerSeries.coeff 0 a)) :
    φ (O.det * (PowerSeries.coeff 0 a)^2 * wronskian b c)=0 ↔
      φ (wronskian b c)=0 := by
  have hunit := (hO.mul (ha.pow 2)).map φ
  have hn : φ (O.det * (PowerSeries.coeff 0 a)^2) ≠ 0 :=
    isUnit_iff_ne_zero.mp hunit
  rw [map_mul]
  exact mul_eq_zero_iff_left hn

/-- Formal local packets with zero special-fibre Wronskian can have
residual factor exactly p regardless of the chosen smoothing s.
This is not an existence theorem for a global geometric family. -/
theorem independent_residual_parameter (s p : R) :
    (boundaryPacket s (1 : Matrix (Fin 4) (Fin 4) R) 0
      1 1 (PowerSeries.C p*PowerSeries.X)).det = s^2*p := by
  rw [boundaryPacket_det]
  simp [wronskian, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]

end ArithCoh.Parshin.PetriWronskianBoundary
