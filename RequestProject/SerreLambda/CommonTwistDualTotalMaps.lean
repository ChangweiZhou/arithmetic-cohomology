module

public import RequestProject.SerreLambda.CommonTwistDualSheafComparison
public import RequestProject.SerreLambda.CommonTwistDualTotalComparison
public import RequestProject.SerreLambda.S3BSerreDualTotalComparison

/-! The frozen Laurent common-dual maps are exactly the Cech maps of the
concrete complementary-twist sheaf transposes, before total normalization. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent ArithCoh.TwistGeneration ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (φ : F ⟶ G) (hN : 0 < N)

section Target
variable (H : (space R N).Modules) [H.IsFinitePresentation]

/-- The actual sheaf transpose has the original transposed matrix on
literal Cech cochains over every standard intersection. -/
theorem commonTwistDualTotalCechLaurentEquiv_transpose (m q : ℕ)
    (c : commonTwistTerm R N F G φ m ⟶ resolutionTerm R N H m)
    (y : actualModuleCochains (s3bAffineDualTerm R N H m) q)
    (b : Fin (commonTwistPresentation R N F G φ m).rank) :
    (commonTwistDualTotalCechLaurentEquiv R N F G φ m q
      (moduleCechLinearMap (commonTwistDualSheafTranspose c (-((N : ℤ) + 1))) q y) b).1 =
      ∑ a : Fin (resolutionPresentation R N H m).rank,
        mulCochain (twistSumMat R N c a b) (s3bDualCechLaurentEquiv R N H m q y a).1 := by
  funext I
  change ΛC (commonTwistDualSheafDegree R N F G φ m)
      (fun J => (twistSumπ R N
        (fun _ : Fin (commonTwistPresentation R N F G φ m).rank =>
          commonTwistDualSheafDegree R N F G φ m) b).app (stdInter R N J)
        ((commonTwistDualSheafTranspose c (-((N : ℤ) + 1))).app
          (stdInter R N J) (y.1 J))) I =
    (∑ a : Fin (resolutionPresentation R N H m).rank,
      mulCochain (twistSumMat R N c a b)
        (ΛC (s3bAffineDualDegree R N H m) (fun J =>
          (twistSumπ R N (fun _ : Fin (resolutionPresentation R N H m).rank =>
            s3bAffineDualDegree R N H m) a).app (stdInter R N J) (y.1 J)))) I
  rw [Finset.sum_apply]
  by_cases hI : I.Nonempty
  · let a := hI.choose
    have ha : a ∈ I := hI.choose_spec
    rw [ΛC_pos _ _ hI, commonTwistDualSheafTranspose_app c _ _ a (Finset.inf_le ha)]
    simpa only [ΛC_pos _ _ hI, mulCochain] using
      Λ_twistSumSectionTranspose c (-((N : ℤ) + 1)) hI ha (y.1 I) b
  · simp [ΛC, hI, mulCochain, toLaurentAlg_zero]

variable (c : ∀ n, commonTwistTerm R N F G φ n ⟶ resolutionTerm R N H n)
  (hc : ∀ n, commonTwistDifferential R N F G φ n ≫ c n =
    c (n + 1) ≫ s3bTwistDifferential R N H n)

/-- Literal column readback of the original transposed polynomial total map. -/
theorem commonTwistDualTotalMap_columnActual (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (x : (s3bDualTotalCech R N H hN).X k) :
    commonTwistDualTotalColumnActual R N F G φ hN m q k hk
      (((commonTwistPolyHomToS3B R N F G φ H c hN hc).dualTotalMap.f k).hom x) =
      moduleCechLinearMap (commonTwistDualSheafTranspose (c m) (-((N : ℤ) + 1))) q
        (s3bDualColumnActual R N H hN m q k hk x) := by
  apply (commonTwistDualTotalCechLaurentEquiv R N F G φ m q).injective
  rw [commonTwistDualTotalColumnActual_laurent]
  funext b
  apply Subtype.ext
  have hm := commonTwistDualTotalCechLaurentEquiv_transpose R N F G φ H m q (c m)
    (s3bDualColumnActual R N H hN m q k hk x) b
  rw [s3bDualColumnActual_laurent] at hm
  apply Eq.trans ?_ hm.symm
  change (commonTwistPolyHomToS3B R N F G φ H c hN hc).dual.columnMap x.1 (m : ℤ) b =
    ∑ a : Fin (resolutionPresentation R N H m).rank,
      mulCochain (twistSumMat R N (c m) a b) (x.1 (m : ℤ) a)
  rw [PolyDataHom.columnMap_apply, if_pos (show
      b.1 < (commonTwistPolyData R N F G φ hN).dual.rank (m : ℤ) from by
    rw [commonTwistDualSheafRank_eq_poly R N F G φ hN m]
    exact b.2)]
  change (∑ a ∈ range (s3bRank R N H (-(m : ℤ))),
      mulCochain (commonTwistComparisonMat R N F G φ H c (-(m : ℤ)) a b)
        (x.1 (m : ℤ) a)) = _
  rw [s3bRank_nat R N H m rfl]
  rw [← Fin.sum_univ_eq_sum_range (fun a =>
    mulCochain (commonTwistComparisonMat R N F G φ H c (-(m : ℤ)) a b)
      (x.1 (m : ℤ) a))]
  apply sum_congr rfl
  intro a _
  rw [commonTwistComparisonMat_nat R N F G φ H c m rfl a b a.2 b.2]

end Target

/-- The frozen left Laurent-dual total map is the actual left dual sheaf map
on every original column. -/
theorem commonTwistDualCechLeft_columnActual (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (x : (s3bDualTotalCech R N F hN).X k) :
    commonTwistDualTotalColumnActual R N F G φ hN m q k hk
      (((commonTwistDualCechLeft R N F G φ hN).f k).hom x) =
      moduleCechLinearMap (commonTwistDualSheafLeftTermMap R N F G φ m) q
        (s3bDualColumnActual R N F hN m q k hk x) :=
  commonTwistDualTotalMap_columnActual R N F G φ hN F
    (fun n => (commonTwistStage R N F G φ n).leftTermMap)
    (commonTwist_left_chain R N F G φ) m q k hk x

/-- The frozen right Laurent-dual total map is the actual right dual sheaf map
on every original column, for arbitrary original source morphism φ. -/
theorem commonTwistDualCechRight_columnActual (m q : ℕ) (k : ℤ) (hk : k = m + q)
    (x : (s3bDualTotalCech R N G hN).X k) :
    commonTwistDualTotalColumnActual R N F G φ hN m q k hk
      (((commonTwistDualCechRight R N F G φ hN).f k).hom x) =
      moduleCechLinearMap (commonTwistDualSheafRightTermMap R N F G φ m) q
        (s3bDualColumnActual R N G hN m q k hk x) :=
  commonTwistDualTotalMap_columnActual R N F G φ hN G
    (fun n => (commonTwistStage R N F G φ n).rightTermMap)
    (commonTwist_right_chain R N F G φ) m q k hk x

/-- The genuine left dual sheaf map on all integer degrees. -/
def commonTwistDualSheafLeftZ :
    s3bSerreDualExtended R N F ⟶ commonTwistDualTotalExtended R N F G φ :=
  HomologicalComplex.extendMap (commonTwistDualSheafLeft R N F G φ) ComplexShape.embeddingUpNat

/-- The genuine right dual sheaf map on all integer degrees. -/
def commonTwistDualSheafRightZ :
    s3bSerreDualExtended R N G ⟶ commonTwistDualTotalExtended R N F G φ :=
  HomologicalComplex.extendMap (commonTwistDualSheafRight R N F G φ) ComplexShape.embeddingUpNat

section ExtendedMap
variable (H : (space R N).Modules) [H.IsFinitePresentation]
  (ψ : s3bDualSheafComplex R N H ⟶ commonTwistDualSheafComplex R N F G φ)

/-- Extension coordinates preserve the exact original same-column sheaf map. -/
theorem commonTwistDualTotalSheafCechEquiv_map (m q : ℕ) (j : ℤ) (hj : (m : ℤ) = j)
    (x : actualModuleCochains ((s3bSerreDualExtended R N H).X j) q) :
    commonTwistDualTotalSheafCechEquiv R N F G φ m q j hj
      (moduleCechLinearMap
        ((HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat).f j) q x) =
      moduleCechLinearMap (ψ.f m) q (s3bDualSheafCechEquiv R N H m q j hj x) := by
  have hd : (HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat).f j ≫
      ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat hj).hom =
    ((s3bDualSheafComplex R N H).extendXIso ComplexShape.embeddingUpNat hj).hom ≫ ψ.f m := by
    rw [HomologicalComplex.extendMap_f ψ ComplexShape.embeddingUpNat hj]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change moduleCechLinearMap
      ((commonTwistDualSheafComplex R N F G φ).extendXIso ComplexShape.embeddingUpNat hj).hom q
      (moduleCechLinearMap ((HomologicalComplex.extendMap ψ ComplexShape.embeddingUpNat).f j) q x) =
    moduleCechLinearMap (ψ.f m) q
      (moduleCechLinearMap
        ((s3bDualSheafComplex R N H).extendXIso ComplexShape.embeddingUpNat hj).hom q x)
  have h := congrArg (fun g => moduleCechLinearMap g q) hd
  dsimp only at h
  rw [← moduleCechLinearMap_comp, ← moduleCechLinearMap_comp] at h
  exact congrArg (fun g => g x) h

end ExtendedMap
end ArithCoh.SerreLambda
