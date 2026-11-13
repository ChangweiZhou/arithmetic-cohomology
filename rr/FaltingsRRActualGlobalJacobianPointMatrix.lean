import FaltingsRRActualGlobalJacobianAPI
import FaltingsRRActualGlobalNondegeneracy

/-! The original geometric Jacobian evaluates to its actual cofactor
matrix, retaining the Euler-sequence sign and the fixed equation order. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Projective ArithCoh.Archimedean ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SerreLambda
namespace ArithCoh.Jorgenson.OmegaAdjKaehler

section Determinants
variable {A F V : Type*} [CommRing A] [CommRing F] [AddCommGroup V] [Module A V]
  {c N : ℕ}

def evaluatedRows (b : Module.Basis (Fin N) A V) (ε : A →+* F) (v : Fin N → V) :
    Matrix (Fin N) (Fin N) F := fun i j => ε (b.repr (v i) j)

lemma eval_basis_det (b : Module.Basis (Fin N) A V) (ε : A →+* F) (v : Fin N → V) :
    ε (b.det v) = (evaluatedRows b ε v).det := by
  rw [Module.Basis.det_apply, ε.map_det]
  have hm : (b.toMatrix v).map ε = (evaluatedRows b ε v).transpose := by
    ext i j
    rfl
  change ((b.toMatrix v).map ε).det = _
  rw [hm, Matrix.det_transpose]

lemma eval_basis_det_cons (hc : c + 1 = N) (b : Module.Basis (Fin N) A V)
    (ε : A →+* F) (z : V) (f : Fin c → V) :
    ε (b.det (fun i => (Matrix.vecCons z f : Fin (c + 1) → V) (finCongr hc.symm i))) =
      (consRowMatrix hc (fun j => ε (b.repr z j)) (fun i j => ε (b.repr (f i) j))).det := by
  rw [eval_basis_det]
  congr 1
  ext i j
  simp only [evaluatedRows, consRowMatrix, Matrix.of_apply]
  generalize finCongr hc.symm i = ii
  refine Fin.cases ?_ (fun k => ?_) ii <;> rfl
end Determinants

variable {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
local notation "P" => space (𝓞 K) C.dimension
local instance jacobianPointAlgebra (W : (P).Opens) : Algebra (𝓞 K) Γ(P, W) := ambientAlgebra C W

/-- Exact evaluation of the actual original ambient Jacobian in actual
ambient differential coordinates, with no chosen normalization scalar. -/
theorem ambientJacobian_evaluation_matrix {F : Type*} [CommRing F]
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (ε : Γ(P, W) →+* F) (r : Γ(P, W)) :
    ε (ambientJacobian C j a hj ha r) = (-1 : F) ^ a.val *
      (consRowMatrix C.codimension_add_one
        (fun i => ε ((ambientDifferentialBasis C hW a ha).repr
          (KaehlerDifferential.D (𝓞 K) Γ(P, W) r) i))
        (fun k i => ε ((ambientDifferentialBasis C hW a ha).repr
          (KaehlerDifferential.D (𝓞 K) Γ(P, W)
            (ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C j hj k)) i))).det := by
  unfold ambientJacobian
  rw [jacobianDerivation_apply, jacobianWedge, AlternatingMap.curryLeft_apply_apply,
    wedgeAlt_apply, ambientVol_eq_signed_det C hW a ha,
    map_mul, map_pow, map_neg, map_one, eval_basis_det_cons]

/-- On the actual restricted coordinate, the first Jacobian row is the
literal standard basis row, without an unspecified unit factor. -/
theorem ambientJacobian_coordinate_evaluation {F : Type*} [CommRing F]
    (j : C.regularImmersion.ι) (a : Fin (C.dimension + 1))
    {W : (P).Opens} (hW : IsAffineOpen W) (hj : W ≤ C.regularImmersion.U j)
    (ha : W ≤ standardOpen (𝓞 K) C.dimension a) (ε : Γ(P, W) →+* F)
    (b : Fin C.dimension) :
    ε (ambientJacobian C j a hj ha
      (resO ha (coordinateSection (𝓞 K) C.dimension a (a.succAbove b)))) =
      (-1 : F) ^ a.val * (consRowMatrix C.codimension_add_one (Pi.single b 1)
        (fun k i => ε ((ambientDifferentialBasis C hW a ha).repr
          (KaehlerDifferential.D (𝓞 K) Γ(P, W)
            (ArithCoh.Faltings.RiemannRochConstruction.ResidueJacobianCoordinates.residueAtlasEquationFamilyOn C j hj k)) i))).det := by
  rw [ambientJacobian_evaluation_matrix C j a hW hj ha ε]
  have hrow : (fun i => ε ((ambientDifferentialBasis C hW a ha).repr
      (KaehlerDifferential.D (𝓞 K) Γ(P, W)
        (resO ha (coordinateSection (𝓞 K) C.dimension a (a.succAbove b)))) i)) =
      Pi.single b 1 := by
    funext i
    rw [← ambientDifferentialBasis_apply C hW a ha b]
    by_cases h : i = b <;> simp [Module.Basis.repr_self, Pi.single_apply, h]
  rw [hrow]

end ArithCoh.Jorgenson.OmegaAdjKaehler
