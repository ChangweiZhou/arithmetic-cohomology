module

public import RequestProject.Parshin.FermatTameNormalization.Trace
public import RequestProject.Parshin.FermatTameNormalization.Normalization

/-! The intrinsic trace of the proved integral closure is computed by comparing
its actual basis with the actual full Kummer fibre basis. The comparison is
proved from multiplication matrices; no trace or discriminant identification
is an input. The fibre algebra may be reducible or split. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace ArithCoh.Parshin.FermatTameNormalization

variable {R F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field F] [Algebra R F] [IsFractionRing R F]

/-- The normalized basis of the actual full fraction-field Kummer algebra. -/
def tameFractionBasis (n m : ℕ) (hn : 0 < n) (a pi : R) (hpi : Irreducible pi) :
    Module.Basis (Fin n) F (TameKummerAlgebra (F := F) n m a pi) :=
  normalizingBasis (kummerBasis F n (algebraMap R F (a * pi ^ m)) hn)
    (algebraMap R F pi) (uniformizer_image_ne_zero (F := F) pi hpi)
    (fun i : Fin n => floorWeight n m i.val)

section IntrinsicTrace

variable (n m : ℕ) (hn : 0 < n) (a pi : R) (ha : IsUnit a) (hpi : Irreducible pi)
  (ζ invn : R) (hζ : IsPrimitiveRoot ζ n) (hinv : invn * (n : R) = 1)

/-- The inclusion of the proved integral closure carries its actual R-basis
to the normalized basis of the full fraction-field algebra. -/
theorem tameNormalizationBasis_compatible (i : Fin n) :
    (integralClosure R (TameKummerAlgebra (F := F) n m a pi)).val
      (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv i) =
        tameFractionBasis (F := F) n m hn a pi hpi i := by
  simp only [Subalgebra.val_apply, tameNormalizationBasis_apply, tameFractionBasis,
    normalizingBasis_apply, kummerBasis_apply, floorWeight]

include hn ha hpi ζ invn hζ hinv in
/-- The intrinsic integral trace is identified with the actual fraction-field
trace by the compatible bases, rather than by a comparison hypothesis. -/
theorem tameNormalization_trace_map
    (x : integralClosure R (TameKummerAlgebra (F := F) n m a pi)) :
    Algebra.trace F (TameKummerAlgebra (F := F) n m a pi) x =
      algebraMap R F (Algebra.trace R
        (integralClosure R (TameKummerAlgebra (F := F) n m a pi)) x) := by
  exact trace_map_of_compatible_bases
    (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv)
    (tameFractionBasis (F := F) n m hn a pi hpi)
    (integralClosure R (TameKummerAlgebra (F := F) n m a pi)).val
    (tameNormalizationBasis_compatible n m hn a pi ha hpi ζ invn hζ hinv) x

/-- The intrinsic integral trace matrix has the computed Kummer partner
entries. Its identification follows from actual multiplication and inclusion. -/
theorem tameNormalization_traceMatrix :
    Algebra.traceMatrix R
      (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv) =
        integralKummerTraceMatrix hn m a pi := by
  have hcompat := traceMatrix_map_of_compatible_bases
    (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv)
    (tameFractionBasis (F := F) n m hn a pi hpi)
    (integralClosure R (TameKummerAlgebra (F := F) n m a pi)).val
    (tameNormalizationBasis_compatible n m hn a pi ha hpi ζ invn hζ hinv)
  have hb : (tameFractionBasis (F := F) n m hn a pi hpi :
      Fin n → TameKummerAlgebra (F := F) n m a pi) =
        normalizedPowerFamily (n := n)
          (kummerRoot F n (algebraMap R F (a * pi ^ m))) (algebraMap R F pi) m := by
    funext i
    simp only [tameFractionBasis, normalizingBasis_apply, kummerBasis_apply,
      normalizedPowerFamily]
  rw [hb] at hcompat
  have hmap := map_integralKummerTraceMatrix hn m a pi (algebraMap R F ζ)
    (IsFractionRing.injective R F) hpi.ne_zero
    (hζ.map_of_injective (IsFractionRing.injective R F))
  ext i j
  apply IsFractionRing.injective R F
  exact congrFun (congrFun (hcompat.trans hmap.symm) i) j

/-- The same partner permutation diagonalizes the intrinsic integral trace. -/
theorem tameNormalization_traceMatrix_permute :
    (Algebra.traceMatrix R
      (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv)).submatrix
        id (tracePartnerEquiv hn) = Matrix.diagonal (normalizedTraceDiagonal n m a pi) := by
  rw [tameNormalization_traceMatrix n m hn a pi ha hpi ζ invn hζ hinv,
    integralKummerTraceMatrix_permute]

/-- The actual intrinsic discriminant equals the determinant of the computed
trace matrix. This is not an assumed discriminant exponent. -/
theorem tameNormalization_discr_eq_det :
    Algebra.discr R
      (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv) =
        (integralKummerTraceMatrix hn m a pi).det := by
  rw [Algebra.discr_def, tameNormalization_traceMatrix n m hn a pi ha hpi ζ invn hζ hinv]

/-- The intrinsic normalization discriminant, with the exact exponent derived
from the Kummer relation, actual trace, and floor/gcd identities. -/
theorem tameNormalization_discr :
    Algebra.discr R
      (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv) =
        ((Equiv.Perm.sign (tracePartnerEquiv hn) : ℤ) : R) *
          (n : R) ^ n * a ^ (n - 1) * pi ^ (n - Nat.gcd n m) := by
  rw [tameNormalization_discr_eq_det n m hn a pi ha hpi ζ invn hζ hinv]
  exact det_integralKummerTraceMatrix hn m a pi (algebraMap R F ζ)
    (IsFractionRing.injective R F) hpi.ne_zero
    (hζ.map_of_injective (IsFractionRing.injective R F))

/-- Tameness makes the computed coefficient a unit, so the actual intrinsic
discriminant has DVR valuation `n-gcd(n,m)`, including split full fibres. -/
theorem tameNormalization_discr_addVal :
    IsDiscreteValuationRing.addVal R (Algebra.discr R
      (tameNormalizationBasis (F := F) n m hn a pi ha hpi ζ invn hζ hinv)) =
        ((n - Nat.gcd n m : ℕ) : ℕ∞) := by
  have hnunit : IsUnit (n : R) :=
    ⟨⟨(n : R), invn, by simpa only [mul_comm] using hinv, hinv⟩, rfl⟩
  rw [tameNormalization_discr_eq_det n m hn a pi ha hpi ζ invn hζ hinv]
  exact addVal_integralKummerTraceMatrix hn m a pi (algebraMap R F ζ)
    (IsFractionRing.injective R F) hpi
    (hζ.map_of_injective (IsFractionRing.injective R F)) hnunit ha

end IntrinsicTrace

end ArithCoh.Parshin.FermatTameNormalization
