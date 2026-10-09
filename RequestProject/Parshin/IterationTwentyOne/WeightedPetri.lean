import RequestProject.Parshin.IterationEighteen.PetriBasis
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-! Degree-two module presentation of Q=sW. This constructs its quotient,
its free integral coordinates and induced multiplication matrix. Identification
with the weighted family's relative bicanonical sections remains open. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ArithCoh.Parshin.IterationTwentyOne
variable {R : Type*} [CommRing R]

/-- Raw order x²,xy,xz,y²,yz,z²,W. -/
def degreeTwoRelation (s : R) : Fin 7→R := ![0,0,1,-1,0,0,-s]

/-- Target order x²,xy,y²,yz,z²,W. -/
def degreeTwoEliminate (s : R) : (Fin 7→R)→ₗ[R](Fin 6→R) where
  toFun a := ![a 0,a 1,a 2+a 3,a 4,a 5,s*a 2+a 6]
  map_add' a b := by ext i;fin_cases i <;> simp <;> ring
  map_smul' r a := by ext i;fin_cases i <;> simp <;> ring

theorem degree_two_kernel (s : R) :
    LinearMap.ker (degreeTwoEliminate s)=Submodule.span R {degreeTwoRelation s} := by
  ext a
  rw [LinearMap.mem_ker,Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    have h5 := congrFun h 5
    simp [degreeTwoEliminate] at h0 h1 h2 h3 h4 h5
    refine ⟨a 2,?_⟩
    ext i
    fin_cases i <;> simp [degreeTwoRelation,h0,h1,h3,h4]
    · linear_combination -h2
    · linear_combination -h5
  · rintro ⟨r,hr⟩
    rw [← hr]
    ext i
    fin_cases i <;> simp [degreeTwoEliminate,degreeTwoRelation] <;> ring

theorem degree_two_surjective (s : R) : Function.Surjective (degreeTwoEliminate s) := by
  intro b
  refine ⟨![b 0,b 1,0,b 2,b 3,b 4,b 5],?_⟩
  ext i
  fin_cases i <;> simp [degreeTwoEliminate]

abbrev weightedDegreeTwo (s : R) := (Fin 7→R) ⧸ Submodule.span R {degreeTwoRelation s}

def weightedDegreeTwoCoordinates (s : R) : weightedDegreeTwo s ≃ₗ[R](Fin 6→R) :=
  (Submodule.quotEquivOfEq _ _ (degree_two_kernel s).symm).trans
    ((degreeTwoEliminate s).quotKerEquivOfSurjective (degree_two_surjective s))

def rawQuadraticInclude : (Fin 6→R)→ₗ[R](Fin 7→R) where
  toFun a := ![a 0,a 1,a 2,a 3,a 4,a 5,0]
  map_add' a b := by ext i;fin_cases i <;> simp
  map_smul' r a := by ext i;fin_cases i <;> simp

/-- Actual quotient projection of the six ordinary quadratic generators. -/
def weightedPetri (s : R) : (Fin 6→R)→ₗ[R] weightedDegreeTwo s :=
  (Submodule.mkQ _).comp rawQuadraticInclude

theorem weighted_petri_coordinates (s : R) (a : Fin 6→R) :
    weightedDegreeTwoCoordinates s (weightedPetri s a)=
      ![a 0,a 1,a 2+a 3,a 4,a 5,s*a 2] := by
  simp [weightedDegreeTwoCoordinates,weightedPetri,
    LinearMap.quotKerEquivOfSurjective_apply_mk,rawQuadraticInclude,degreeTwoEliminate]

/-- The source is the actual degree-two symmetric algebra of the canonical
three-generator module, through the proved integral monomial coordinates. -/
def weightedSymmetricPetri (s : R) :
    IterationEighteen.symmetricQuadraticSubmodule R →ₗ[R] weightedDegreeTwo s :=
  (weightedPetri s).comp (IterationEighteen.symmetricQuadraticCoordinates (R:=R)).symm.toLinearMap

theorem weighted_symmetric_on_coordinates (s : R) (a : Fin 6→R) :
    weightedSymmetricPetri s (IterationEighteen.symmetricQuadraticCoordinates a)=weightedPetri s a := by
  simp [weightedSymmetricPetri]

/-- Entries are extracted from the quotient map on genuine quadratic generators. -/
def weightedPetriMatrix (s : R) : Matrix (Fin 6) (Fin 6) R :=
  fun i j => weightedDegreeTwoCoordinates s (weightedPetri s (Pi.single j 1)) i

theorem weighted_petri_det (s : R) : (weightedPetriMatrix s).det= -s := by
  have he : weightedPetriMatrix s=
      !![1,0,0,0,0,0;0,1,0,0,0,0;0,0,1,1,0,0;
        0,0,0,0,1,0;0,0,0,0,0,1;0,0,s,0,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weightedPetriMatrix,weighted_petri_coordinates,Pi.single_apply]
  rw [he]
  simp [Matrix.det_succ_row_zero,Matrix.det_unique,Fin.sum_univ_succ,
    Matrix.submatrix_apply,Fin.succAbove,Matrix.cons_val_two]

/-- A double modular-zero norm model derived from the presented Petri map.
Identifying the model with the actual chi18 norm is still required. -/
theorem modular_log_from_petri {s : ℂ} {b : ℝ} (hb : 0<b) (hs : s≠0) :
    Real.log (b*‖(weightedPetriMatrix s).det‖^2)=2*Real.log ‖s‖+Real.log b := by
  rw [weighted_petri_det,norm_neg,Real.log_mul (ne_of_gt hb) (pow_ne_zero _ (norm_ne_zero_iff.mpr hs)),
    Real.log_pow]
  norm_num
  ring

end ArithCoh.Parshin.IterationTwentyOne
