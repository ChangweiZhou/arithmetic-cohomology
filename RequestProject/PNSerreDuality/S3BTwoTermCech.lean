module

public import RequestProject.TwistGeneration.FiniteTwistResolution
public import RequestProject.PNSerreDuality.SheafCechComplex
public import RequestProject.PNCohomology.TwistResolution
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-! The two-term input uses the actual S3B map, with the target term in degree
zero and its preceding term in degree minus one. Its total Čech complex is the
ordinary mapping cone of the induced actual Čech map. No duality comparison or
quasi-isomorphism is asserted in this input construction. -/

@[expose] public section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ArithCoh.Projective ArithCoh.Curves ArithCoh.PNCoh
  ArithCoh.SheafCoh ArithCoh.TwistGeneration
namespace ArithCoh.PNSerre
variable (R : Type) [CommRing R] (N : ℕ)
  [IsNoetherianRing R] (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The actual presentation onto K(j+1), followed by its actual kernel inclusion. -/
def s3bTwistDifferential (j : ℕ) :
    resolutionTerm R N F (j+1) ⟶ resolutionTerm R N F j :=
  resolutionπ R N F (j+1) ≫
    eqToHom (resolutionKernel_succ R N F j) ≫ kernel.ι (resolutionπ R N F j)

@[reassoc (attr := simp)] theorem s3bTwistDifferential_comp_presentation (j : ℕ) :
    s3bTwistDifferential R N F j ≫ resolutionπ R N F j = 0 := by
  simp [s3bTwistDifferential, Category.assoc]

/-- The actual Čech complex of each constructed twist sum. -/
def s3bTermCech (j : ℕ) : CochainComplex (ModuleCat R) ℕ :=
  sheafCechComplex (baseAction (pnBase R N) (resolutionTerm R N F j)) (pnSys R N)

/-- The Čech map induced by the actual S3B differential, with no replacement
of the varying-twist sheaf map by an abstract coefficient map. -/
def s3bTwistCechDifferential (j : ℕ) :
    s3bTermCech R N F (j+1) ⟶ s3bTermCech R N F j :=
  sheafCechComplexMap
    (baseAction (pnBase R N) (resolutionTerm R N F (j+1))) (pnSys R N)
    (baseAction (pnBase R N) (resolutionTerm R N F j))
    ((SheafOfModules.toSheaf _).map (s3bTwistDifferential R N F j))
    (toSheaf_map_baseAct_comm _ (s3bTwistDifferential R N F j))

/-- Extension of the same map to integer degrees. -/
def s3bTwistCechDifferentialZ (j : ℕ) :
    (s3bTermCech R N F (j+1)).extend ComplexShape.embeddingUpNat ⟶
      (s3bTermCech R N F j).extend ComplexShape.embeddingUpNat :=
  HomologicalComplex.extendMap (s3bTwistCechDifferential R N F j)
    ComplexShape.embeddingUpNat

/-- The actual two-column total complex, retaining its horizontal differential. -/
def s3bTwoTermCech (j : ℕ) : CochainComplex (ModuleCat R) ℤ :=
  CochainComplex.mappingCone (s3bTwistCechDifferentialZ R N F j)

end ArithCoh.PNSerre
