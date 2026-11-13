module

public import RequestProject.PNSerreDuality.S3BAffineProjectiveResolution
public import RequestProject.PNSerreDuality.TwistSumSectionTranspose
public import RequestProject.PNSerreDuality.S3BLocalTrace
public import RequestProject.PNSerreDuality.Canonical
public import RequestProject.SerreLambda.AffineResolutionExt

/-! The prescribed omega-valued Hom row of the actual all-column S3B
section resolution. Its complementary-twist coordinates have exactly the
transposed polynomial matrices retained in `s3bDualTotalCech`. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite Finset
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.Laurent
  ArithCoh.PNCoh ArithCoh.PN ArithCoh.Geom
namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]

/-- The complementary twist in the actual omega-valued degree-m Hom row. -/
def s3bAffineDualDegree (m : ℕ) : ℤ :=
  -((N : ℤ) + 1) - -((resolutionPresentation R N F m).degree : ℤ)

/-- Actual finite twist sums representing the degree-m affine Hom term. -/
def s3bAffineDualTerm (m : ℕ) : (space R N).Modules :=
  twistSum R N (fun _ : Fin (resolutionPresentation R N F m).rank =>
    s3bAffineDualDegree R N F m)

/-- The original section resolution's actual Hom cochain complex. -/
def s3bAffineHomRow (V : (space R N).Opens) :
    CochainComplex (ModuleCat Γ(space R N, V)) ℕ :=
  (s3bAffineSectionComplex R N F V).linearYonedaObj Γ(space R N, V)
    (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V))

/-- Complementary-twist sections give actual omega-valued linear maps. -/
def s3bAffineHomRowTermEquiv (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ) :
    Γ(s3bAffineDualTerm R N F m, V) ≃ₗ[Γ(space R N, V)]
      (s3bAffineHomRow R N F V).X m :=
  (twistSumSectionHomEquiv
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      -((resolutionPresentation R N F m).degree : ℤ))
    (-((N : ℤ) + 1)) a ha).trans ModuleCat.homLinearEquiv.symm

/-- This transpose is independently defined using the original sheaf entries
and their actual local multiplication maps. -/
def s3bAffineDualDifferential (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ) :
    Γ(s3bAffineDualTerm R N F m, V) →ₗ[Γ(space R N, V)]
      Γ(s3bAffineDualTerm R N F (m + 1), V) :=
  twistSumSectionTranspose (s3bTwistDifferential R N F m)
    (-((N : ℤ) + 1)) a ha

/-- The section Hom differential is precomposition by the actual S3B map. -/
theorem s3bAffineHomRow_d_apply (V : (space R N).Opens) (m : ℕ)
    (f : (s3bAffineHomRow R N F V).X m) :
    (s3bAffineHomRow R N F V).d m (m + 1) f =
      (s3bAffineSectionComplex R N F V).d (m + 1) m ≫ f := rfl

/-- The actual independently constructed transpose realizes that Hom differential. -/
theorem s3bAffineHomRowTermEquiv_d (V : (space R N).Opens)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (m : ℕ)
    (y : Γ(s3bAffineDualTerm R N F m, V)) :
    (s3bAffineHomRow R N F V).d m (m + 1)
        (s3bAffineHomRowTermEquiv R N F V a ha m y) =
      s3bAffineHomRowTermEquiv R N F V a ha (m + 1)
        (s3bAffineDualDifferential R N F V a ha m y) := by
  apply ModuleCat.hom_ext
  change (twistSumSectionHomEquiv _ (-((N : ℤ) + 1)) a ha y).comp
      ((s3bAffineSectionComplex R N F V).d (m + 1) m).hom = _
  rw [s3bAffineSectionComplex_d]
  exact (twistSumSectionHomEquiv_transpose
    (s3bTwistDifferential R N F m) (-((N : ℤ) + 1)) a ha y).symm

/-- The homology of the prescribed actual omega-valued row computes modern Ext. -/
def s3bAffineHomRowExtEquiv (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ) :
    (s3bAffineHomRow R N F V).homology q ≃ₗ[Γ(space R N, V)]
      Ext (ModuleCat.of Γ(space R N, V) Γ(F, V))
        (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q :=
  (s3bAffineSectionResolution R N F V hV a ha).homologyLinearYonedaEquivExt
    (ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V)) q

/-- The comparison is prescribed by the modern Ext class of the original
closed Hom cochain, rather than an unspecified linear isomorphism. -/
theorem s3bAffineHomRowExtEquiv_class (V : (space R N).Opens) (hV : IsAffineOpen V)
    (a : Fin (N + 1)) (ha : V ≤ stdOpen R N a) (q : ℕ)
    (f : (s3bAffineSectionComplex R N F V).X q ⟶
      ModuleCat.of Γ(space R N, V) Γ(omegaPN R N, V))
    (hf : (s3bAffineSectionComplex R N F V).d (q + 1) q ≫ f = 0) :
    s3bAffineHomRowExtEquiv R N F V hV a ha q
      ((s3bAffineSectionResolution R N F V hV a ha).linearYonedaHomologyClass f hf) =
        (s3bAffineSectionResolution R N F V hV a ha).extMk f (q + 1) rfl hf :=
  (s3bAffineSectionResolution R N F V hV a ha).homologyLinearYonedaEquivExt_class f hf

/-- The actual dual polynomial slot has the complementary twist degree. -/
theorem s3bAffineDualDegree_eq_poly (hN : 0 < N) (m : ℕ) :
    (s3bPolyData R N F hN).dual.deg (m : ℤ) = s3bAffineDualDegree R N F m := by
  rw [PolyData.dual_deg]
  change -s3bDeg R N F (-(m : ℤ)) - N - 1 = _
  rw [s3bDeg_nat R N F m rfl]
  unfold s3bAffineDualDegree
  ring

/-- Every resolution term is retained in the actual transposed row. -/
theorem s3bAffineDualRank_eq_poly (hN : 0 < N) (m : ℕ) :
    (s3bPolyData R N F hN).dual.rank (m : ℤ) =
      (resolutionPresentation R N F m).rank :=
  s3bRank_nat R N F m rfl

/-- The coefficient in the unchanged dual polynomial data is the original
S3B matrix entry with source and target slots exchanged. -/
theorem s3bAffineDualMatrix_eq_poly (hN : 0 < N) (m : ℕ)
    (b : Fin (resolutionPresentation R N F (m + 1)).rank)
    (b' : Fin (resolutionPresentation R N F m).rank) :
    (s3bPolyData R N F hN).dual.mat ((m : ℤ) + 1) b b' =
      twistSumMat R N (s3bTwistDifferential R N F m) b' b := by
  rw [PolyData.dual_mat]
  exact s3bMat_nat R N F m (by omega) b' b b'.isLt b.isLt

/-- On each actual standard intersection, the Hom-row transpose is precisely
the row of the untruncated dual Laurent total, before its totalization sign. -/
theorem s3bAffineDualDifferential_laurent (hN : 0 < N) (m : ℕ)
    {I : Finset (Fin (N + 1))} (hI : I.Nonempty)
    {a : Fin (N + 1)} (ha : a ∈ I)
    (y : Γ(s3bAffineDualTerm R N F m, stdInter R N I))
    (b : Fin (resolutionPresentation R N F (m + 1)).rank) :
    Λ (s3bAffineDualDegree R N F (m + 1)) hI
        ((twistSumπ R N (fun _ : Fin (resolutionPresentation R N F (m + 1)).rank =>
          s3bAffineDualDegree R N F (m + 1)) b).app (stdInter R N I)
            (s3bAffineDualDifferential R N F (stdInter R N I) a (Finset.inf_le ha) m y)) =
      ∑ b' : Fin (resolutionPresentation R N F m).rank,
        toLaurentAlg ((s3bPolyData R N F hN).dual.mat ((m : ℤ) + 1) b b') *
          toLaurentAlg (Λ (s3bAffineDualDegree R N F m) hI
            ((twistSumπ R N (fun _ : Fin (resolutionPresentation R N F m).rank =>
              s3bAffineDualDegree R N F m) b').app (stdInter R N I) y)) := by
  simp_rw [s3bAffineDualMatrix_eq_poly]
  exact Λ_twistSumSectionTranspose (s3bTwistDifferential R N F m)
    (-((N : ℤ) + 1)) hI ha y b

end ArithCoh.PNSerre
