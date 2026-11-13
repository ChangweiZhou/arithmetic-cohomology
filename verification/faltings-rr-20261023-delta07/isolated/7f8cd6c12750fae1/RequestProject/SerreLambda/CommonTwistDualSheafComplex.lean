module

public import RequestProject.SerreLambda.CommonTwistDualSheafTranspose
public import RequestProject.SerreLambda.CommonTwistAffineResolution
public import RequestProject.SerreLambda.CommonTwistTraceComparison

/-! The concrete all-column omega-dual sheaf complex of the actual common
finite-twist resolution, including its prescribed affine Hom coordinates. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite Finset
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.Laurent
  ArithCoh.PNCoh ArithCoh.PN ArithCoh.Geom ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G)

/-- The complementary twist in the actual omega-valued degree-m Hom row. -/
def commonTwistDualSheafDegree (m : ℕ) : ℤ :=
  -((N : ℤ) + 1) - -((commonTwistPresentation R N F G f m).degree : ℤ)

/-- Actual finite twist sums representing the degree-m affine Hom term. -/
def commonTwistDualSheafTerm (m : ℕ) : (space R N).Modules :=
  twistSum R N (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
    commonTwistDualSheafDegree R N F G f m)

/-- The original section resolution's actual Hom cochain complex. -/
def commonTwistDualSheafHomRow (V : (space R N).Opens) :
    CochainComplex (ModuleCat Γ(space R N, V)) ℕ :=
  (commonTwistSectionComplex R N F G f V).linearYonedaObj Γ(space R N, V)
    (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V))

/-- Complementary-twist sections give actual omega-valued linear maps. -/
def commonTwistDualSheafHomEquiv (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ) :
    Γ(commonTwistDualSheafTerm R N F G f m, V) ≃ₗ[Γ(space R N, V)]
      (commonTwistDualSheafHomRow R N F G f V).X m :=
  (twistSumSectionHomEquiv
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ))
    (-((N : ℤ) + 1)) a ha).trans ModuleCat.homLinearEquiv.symm

/-- This transpose is independently defined using the original sheaf entries
and their actual local multiplication maps. -/
def commonTwistDualSheafSectionDifferential (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ) :
    Γ(commonTwistDualSheafTerm R N F G f m, V) →ₗ[Γ(space R N, V)]
      Γ(commonTwistDualSheafTerm R N F G f (m + 1), V) :=
  twistSumSectionTranspose (commonTwistDifferential R N F G f m)
    (-((N : ℤ) + 1)) a ha

/-- The section Hom differential is precomposition by the actual S3B map. -/
theorem commonTwistDualSheafHomRow_d_apply (V : (space R N).Opens) (m : ℕ)
    (u : (commonTwistDualSheafHomRow R N F G f V).X m) :
    (commonTwistDualSheafHomRow R N F G f V).d m (m + 1) u =
      (commonTwistSectionComplex R N F G f V).d (m + 1) m ≫ u := rfl

/-- The actual independently constructed transpose realizes that Hom differential. -/
theorem commonTwistDualSheafHomEquiv_d (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ)
    (y : Γ(commonTwistDualSheafTerm R N F G f m, V)) :
    (commonTwistDualSheafHomRow R N F G f V).d m (m + 1)
        (commonTwistDualSheafHomEquiv R N F G f V a ha m y) =
      commonTwistDualSheafHomEquiv R N F G f V a ha (m + 1)
        (commonTwistDualSheafSectionDifferential R N F G f V a ha m y) := by
  apply ModuleCat.hom_ext
  change (twistSumSectionHomEquiv _ (-((N : ℤ) + 1)) a ha y).comp
      ((commonTwistSectionComplex R N F G f V).d (m + 1) m).hom = _
  rw [commonTwistSectionComplex_d]
  exact (twistSumSectionHomEquiv_transpose
    (commonTwistDifferential R N F G f m) (-((N : ℤ) + 1)) a ha y).symm

/-- The homology of the prescribed actual omega-valued row computes modern Ext. -/
def commonTwistDualSheafHomExtEquiv (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    (commonTwistDualSheafHomRow R N F G f V).homology q ≃ₗ[Γ(space R N, V)]
      Ext (ModuleCat.of Γ(space R N, V) Γ(F, V))
        (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q :=
  (commonTwistSectionResolution R N F G f V hV a ha).homologyLinearYonedaEquivExt
    (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q

/-- The comparison is prescribed by the modern Ext class of the original
closed Hom cochain, rather than an unspecified linear isomorphism. -/
theorem commonTwistDualSheafHomExtEquiv_class (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)
    (u : (commonTwistSectionComplex R N F G f V).X q ⟶
      ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V))
    (hf : (commonTwistSectionComplex R N F G f V).d (q + 1) q ≫ u = 0) :
    commonTwistDualSheafHomExtEquiv R N F G f V hV a ha q
      ((commonTwistSectionResolution R N F G f V hV a ha).linearYonedaHomologyClass u hf) =
        (commonTwistSectionResolution R N F G f V hV a ha).extMk u (q + 1) rfl hf :=
  (commonTwistSectionResolution R N F G f V hV a ha).homologyLinearYonedaEquivExt_class u hf

/-- The actual dual polynomial slot has the complementary twist degree. -/
theorem commonTwistDualSheafDegree_eq_poly (hN : 0 < N) (m : ℕ) :
    (commonTwistPolyData R N F G f hN).dual.deg (m : ℤ) = commonTwistDualSheafDegree R N F G f m := by
  rw [PolyData.dual_deg]
  change -commonTwistDeg R N F G f (-(m : ℤ)) - N - 1 = _
  rw [commonTwistDeg_nat R N F G f m rfl]
  unfold commonTwistDualSheafDegree
  ring

/-- Every resolution term is retained in the actual transposed row. -/
theorem commonTwistDualSheafRank_eq_poly (hN : 0 < N) (m : ℕ) :
    (commonTwistPolyData R N F G f hN).dual.rank (m : ℤ) =
      (commonTwistPresentation R N F G f m).rank :=
  commonTwistRank_nat R N F G f m rfl

/-- The coefficient in the unchanged dual polynomial data is the original
S3B matrix entry with source and target slots exchanged. -/
theorem commonTwistDualSheafMatrix_eq_poly (hN : 0 < N) (m : ℕ)
    (b : Fin (commonTwistPresentation R N F G f (m + 1)).rank)
    (b' : Fin (commonTwistPresentation R N F G f m).rank) :
    (commonTwistPolyData R N F G f hN).dual.mat ((m : ℤ) + 1) b b' =
      twistSumMat R N (commonTwistDifferential R N F G f m) b' b := by
  rw [PolyData.dual_mat]
  exact commonTwistMat_nat R N F G f m (by omega) b' b b'.isLt b.isLt

/-- On each actual standard intersection, the Hom-row transpose is precisely
the row of the untruncated dual Laurent total, before its totalization sign. -/
theorem commonTwistDualSheafSectionDifferential_laurent (hN : 0 < N) (m : ℕ)
    {I : Finset (Fin (N + 1))} (hI : I.Nonempty)
    {a : Fin (N + 1)} (ha : a ∈ I)
    (y : Γ(commonTwistDualSheafTerm R N F G f m, stdInter R N I))
    (b : Fin (commonTwistPresentation R N F G f (m + 1)).rank) :
    Λ (commonTwistDualSheafDegree R N F G f (m + 1)) hI
        ((twistSumπ R N (fun _ : Fin (commonTwistPresentation R N F G f (m + 1)).rank =>
          commonTwistDualSheafDegree R N F G f (m + 1)) b).app (stdInter R N I)
            (commonTwistDualSheafSectionDifferential R N F G f (stdInter R N I) a (Finset.inf_le ha) m y)) =
      ∑ b' : Fin (commonTwistPresentation R N F G f m).rank,
        toLaurentAlg ((commonTwistPolyData R N F G f hN).dual.mat ((m : ℤ) + 1) b b') *
          toLaurentAlg (Λ (commonTwistDualSheafDegree R N F G f m) hI
            ((twistSumπ R N (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
              commonTwistDualSheafDegree R N F G f m) b').app (stdInter R N I) y)) := by
  simp_rw [commonTwistDualSheafMatrix_eq_poly]
  exact Λ_twistSumSectionTranspose (commonTwistDifferential R N F G f m)
    (-((N : ℤ) + 1)) hI ha y b

/-- The actual sheaf differential is the glued original omega-transpose. -/
def commonTwistDualSheafDifferential (m : ℕ) :
    commonTwistDualSheafTerm R N F G f m ⟶ commonTwistDualSheafTerm R N F G f (m + 1) :=
  commonTwistDualSheafTranspose (commonTwistDifferential R N F G f m) (-((N : ℤ) + 1))

/-- Every chart retains the original explicit transpose, before any total sign. -/
theorem commonTwistDualSheafDifferential_app (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ)
    (y : Γ(commonTwistDualSheafTerm R N F G f m, V)) :
    (commonTwistDualSheafDifferential R N F G f m).app V y =
      commonTwistDualSheafSectionDifferential R N F G f V a ha m y :=
  commonTwistDualSheafTranspose_app (commonTwistDifferential R N F G f m)
    (-((N : ℤ) + 1)) V a ha y

/-- The original common differential square gives the genuine dual sheaf square. -/
theorem commonTwistDualSheafDifferential_comp (m : ℕ) :
    commonTwistDualSheafDifferential R N F G f m ≫
      commonTwistDualSheafDifferential R N F G f (m + 1) = 0 := by
  unfold commonTwistDualSheafDifferential
  rw [← commonTwistDualSheafTranspose_comp, commonTwistDifferential_comp,
    commonTwistDualSheafTranspose_zero]

/-- The concrete all-column omega-dual cochain complex of module sheaves. -/
def commonTwistDualSheafComplex : CochainComplex (space R N).Modules ℕ :=
  CochainComplex.of (commonTwistDualSheafTerm R N F G f)
    (commonTwistDualSheafDifferential R N F G f)
    (commonTwistDualSheafDifferential_comp R N F G f)

@[simp] theorem commonTwistDualSheafComplex_X (m : ℕ) :
    (commonTwistDualSheafComplex R N F G f).X m = commonTwistDualSheafTerm R N F G f m := rfl

@[simp] theorem commonTwistDualSheafComplex_d (m : ℕ) :
    (commonTwistDualSheafComplex R N F G f).d m (m + 1) =
      commonTwistDualSheafDifferential R N F G f m :=
  CochainComplex.of_d _ _ _ m

section Evaluation
variable (V : (space R N).Opens) (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a)

local instance commonTwistDualSheafComplex_evaluationAdditiveExplicit : Functor.Additive (C := (space R N).Modules)
    (SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)) where
  map_add := rfl
local instance commonTwistDualSheafComplex_evaluationAdditive :
    (SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).Additive where
  map_add := rfl

/-- The actual evaluated sheaf complex is the original omega-valued Hom row,
through the canonical complementary-twist multiplication pairing. -/
def commonTwistDualSheafEvaluationIso :
    (((SheafOfModules.evaluation.{0} (space R N).ringCatSheaf (op V)).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj (commonTwistDualSheafComplex R N F G f)) ≅
        commonTwistDualSheafHomRow R N F G f V := by
  refine HomologicalComplex.Hom.isoOfComponents
    (fun m => (commonTwistDualSheafHomEquiv R N F G f V a ha m).toModuleIso) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  change (commonTwistDualSheafHomRow R N F G f V).d i (i + 1)
      (commonTwistDualSheafHomEquiv R N F G f V a ha i y) =
    commonTwistDualSheafHomEquiv R N F G f V a ha (i + 1)
      (((commonTwistDualSheafComplex R N F G f).d i (i + 1)).app V y)
  rw [commonTwistDualSheafComplex_d]
  exact (commonTwistDualSheafHomEquiv_d R N F G f V a ha i y).trans
    (congrArg (fun z => commonTwistDualSheafHomEquiv R N F G f V a ha (i + 1) z)
      (commonTwistDualSheafDifferential_app R N F G f V a ha i y)).symm

end Evaluation
end ArithCoh.SerreLambda
