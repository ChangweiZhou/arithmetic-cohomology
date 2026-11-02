module

public import RequestProject.SerreLambda.CommonTwistDualSheafComplex
public import RequestProject.SerreLambda.CommonTwistAffineComparison

/-! The strict contravariant dual sheaf comparisons of the actual common
resolution. Their local Hom maps are the original section precomposition. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.PNCoh ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G)

def commonTwistDualSheafLeftTermMap (m : ℕ) :
    s3bAffineDualTerm R N F m ⟶ commonTwistDualSheafTerm R N F G f m :=
  commonTwistDualSheafTranspose (commonTwistStage R N F G f m).leftTermMap (-((N : ℤ) + 1))

def commonTwistDualSheafRightTermMap (m : ℕ) :
    s3bAffineDualTerm R N G m ⟶ commonTwistDualSheafTerm R N F G f m :=
  commonTwistDualSheafTranspose (commonTwistStage R N F G f m).rightTermMap (-((N : ℤ) + 1))

/-- Literal reversal of the already proved original left sheaf square. -/
theorem commonTwistDualSheafLeftTermMap_chain (m : ℕ) :
    commonTwistDualSheafLeftTermMap R N F G f m ≫ commonTwistDualSheafDifferential R N F G f m =
      s3bDualSheafDifferential R N F m ≫ commonTwistDualSheafLeftTermMap R N F G f (m + 1) := by
  unfold commonTwistDualSheafLeftTermMap commonTwistDualSheafDifferential
  rw [← commonTwistDualSheafTranspose_s3bDifferential F m,
    ← commonTwistDualSheafTranspose_comp, ← commonTwistDualSheafTranspose_comp,
    commonTwist_left_chain]

/-- Literal reversal of the original right sheaf square, for arbitrary f. -/
theorem commonTwistDualSheafRightTermMap_chain (m : ℕ) :
    commonTwistDualSheafRightTermMap R N F G f m ≫ commonTwistDualSheafDifferential R N F G f m =
      s3bDualSheafDifferential R N G m ≫ commonTwistDualSheafRightTermMap R N F G f (m + 1) := by
  unfold commonTwistDualSheafRightTermMap commonTwistDualSheafDifferential
  rw [← commonTwistDualSheafTranspose_s3bDifferential G m,
    ← commonTwistDualSheafTranspose_comp, ← commonTwistDualSheafTranspose_comp,
    commonTwist_right_chain]

/-- The actual global left omega-dual sheaf cochain map. -/
def commonTwistDualSheafLeft :
    s3bDualSheafComplex R N F ⟶ commonTwistDualSheafComplex R N F G f where
  f m := commonTwistDualSheafLeftTermMap R N F G f m
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    rw [commonTwistDualSheafComplex_d, s3bDualSheafComplex_d]
    exact commonTwistDualSheafLeftTermMap_chain R N F G f i

/-- The actual global right omega-dual sheaf cochain map. -/
def commonTwistDualSheafRight :
    s3bDualSheafComplex R N G ⟶ commonTwistDualSheafComplex R N F G f where
  f m := commonTwistDualSheafRightTermMap R N F G f m
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    rw [commonTwistDualSheafComplex_d, s3bDualSheafComplex_d]
    exact commonTwistDualSheafRightTermMap_chain R N F G f i

/-- The actual left dual comparison is precomposition by the original left
map of affine section resolutions, without an added sign or scalar. -/
theorem commonTwistDualSheafLeftTermMap_hom (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ)
    (y : Γ(s3bAffineDualTerm R N F m, V)) :
    commonTwistDualSheafHomEquiv R N F G f V a ha m
      ((commonTwistDualSheafLeftTermMap R N F G f m).app V y) =
      (commonTwistSectionLeft R N F G f V).f m ≫
        s3bAffineHomRowTermEquiv R N F V a ha m y := by
  rw [show (commonTwistDualSheafLeftTermMap R N F G f m).app V y =
      twistSumSectionTranspose (commonTwistStage R N F G f m).leftTermMap
        (-((N : ℤ) + 1)) a ha y from
    commonTwistDualSheafTranspose_app _ _ V a ha y]
  apply ModuleCat.hom_ext
  exact twistSumSectionHomEquiv_transpose (commonTwistStage R N F G f m).leftTermMap
    (-((N : ℤ) + 1)) a ha y

/-- The actual right dual comparison is precisely the Hom-row pullback
whose Ext class was identified independently with the geometric target map. -/
theorem commonTwistDualSheafRightTermMap_hom (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ)
    (y : Γ(s3bAffineDualTerm R N G m, V)) :
    commonTwistDualSheafHomEquiv R N F G f V a ha m
      ((commonTwistDualSheafRightTermMap R N F G f m).app V y) =
      (commonTwistSectionRight R N F G f V).f m ≫
        s3bAffineHomRowTermEquiv R N G V a ha m y := by
  rw [show (commonTwistDualSheafRightTermMap R N F G f m).app V y =
      twistSumSectionTranspose (commonTwistStage R N F G f m).rightTermMap
        (-((N : ℤ) + 1)) a ha y from
    commonTwistDualSheafTranspose_app _ _ V a ha y]
  apply ModuleCat.hom_ext
  exact twistSumSectionHomEquiv_transpose (commonTwistStage R N F G f m).rightTermMap
    (-((N : ℤ) + 1)) a ha y

end ArithCoh.SerreLambda
