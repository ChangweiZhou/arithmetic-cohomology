module

public import RequestProject.SerreLambda.CommonTwistPolyComparison
public import RequestProject.PNSerreDuality.S3BColumns

/-! Literal sheaf/Laurent compatibility of the common-resolution comparisons.
Column extraction uses the accepted inverse twist-sum Čech equivalence.
The comparison identity is before cohomology, with the original signs. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

/-- Extract column `-m` in total degree `k`, whose actual Čech degree is `q = k+m`. -/
def commonTwistColumnCoordinates (m q : ℕ) (k : ℤ) (hk : k + m = q) :
    (commonTwistTotalCech R N F G f hN).X k →ₗ[R]
      (Fin (commonTwistPresentation R N F G f m).rank →
        laurentTerm R N (-((commonTwistPresentation R N F G f m).degree : ℤ)) q) where
  toFun x l := ⟨x.1 (-(m : ℤ)) l.1, by
    have hm := (x.2 (-(m : ℤ)) l.1).1 (show
      l.1 < (commonTwistPolyData R N F G f hN).rank (-(m : ℤ)) from by
        change l.1 < commonTwistRank R N F G f (-(m : ℤ))
        rw [commonTwistRank_nat R N F G f m rfl]
        exact l.2)
    change _ ∈ laurentTerm R N (commonTwistDeg R N F G f (-(m : ℤ))) (k - -(m : ℤ)) at hm
    rw [commonTwistDeg_nat R N F G f m rfl, show k - -(m : ℤ) = q by omega] at hm
    exact hm⟩
  map_add' x y := by ext l; rfl
  map_smul' r x := by ext l; rfl

/-- Reconstruct the genuine `E_m`-valued Čech cochain in that column. -/
def commonTwistColumnActual (m q : ℕ) (k : ℤ) (hk : k + m = q) :
    (commonTwistTotalCech R N F G f hN).X k →ₗ[R]
      actualModuleCochains (commonTwistTerm R N F G f m) q :=
  (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ)) q).symm.toLinearMap.comp
    (commonTwistColumnCoordinates R N F G f hN m q k hk)

lemma commonTwistColumnActual_laurent (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    twistSumCechLaurentEquiv (R := R) (N := N)
      (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
        -((commonTwistPresentation R N F G f m).degree : ℤ)) q
      (commonTwistColumnActual R N F G f hN m q k hk x) = commonTwistColumnCoordinates R N F G f hN m q k hk x :=
  LinearEquiv.apply_symm_apply _ _

section ToS3B
variable (H : (space R N).Modules) [H.IsFinitePresentation]
  (c : ∀ n, commonTwistTerm R N F G f n ⟶ resolutionTerm R N H n)
  (hc : ∀ n, commonTwistDifferential R N F G f n ≫ c n =
    c (n + 1) ≫ s3bTwistDifferential R N H n)

/-- The actual polynomial total map induces the original sheaf map on
 every column, in every nonnegative Čech degree. -/
theorem commonTwistPolyHom_columnActual (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    s3bColumnActual R N H hN m q k hk
      (((commonTwistPolyHomToS3B R N F G f H c hN hc).primalTotalMap.f k).hom x) =
      moduleCechLinearMap (c m) q (commonTwistColumnActual R N F G f hN m q k hk x) := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N H m).rank =>
      -((resolutionPresentation R N H m).degree : ℤ)) q).injective
  rw [s3bColumnActual_laurent]
  funext b
  apply Subtype.ext
  have hm := twistSumCechLaurentEquiv_map (R := R) (N := N)
    (fun _ : Fin (commonTwistPresentation R N F G f m).rank =>
      -((commonTwistPresentation R N F G f m).degree : ℤ))
    (fun _ : Fin (resolutionPresentation R N H m).rank =>
      -((resolutionPresentation R N H m).degree : ℤ))
    (c m) q (commonTwistColumnActual R N F G f hN m q k hk x) b
  rw [commonTwistColumnActual_laurent] at hm
  apply Eq.trans ?_ hm.symm
  change (commonTwistPolyHomToS3B R N F G f H c hN hc).columnMap x.1 (-(m : ℤ)) b =
    ∑ a : Fin (commonTwistPresentation R N F G f m).rank,
      mulCochain (twistSumMat R N (c m) b a) (x.1 (-(m : ℤ)) a)
  rw [PolyDataHom.columnMap_apply, if_pos (show
      b.1 < (s3bPolyData R N H hN).rank (-(m : ℤ)) from by
    change b.1 < s3bRank R N H (-(m : ℤ))
    rw [s3bRank_nat R N H m rfl]
    exact b.2)]
  change (∑ a ∈ range (commonTwistRank R N F G f (-(m : ℤ))),
      mulCochain (commonTwistComparisonMat R N F G f H c (-(m : ℤ)) b a)
        (x.1 (-(m : ℤ)) a)) = _
  rw [commonTwistRank_nat R N F G f m rfl]
  rw [← Fin.sum_univ_eq_sum_range (fun a =>
    mulCochain (commonTwistComparisonMat R N F G f H c (-(m : ℤ)) b a)
      (x.1 (-(m : ℤ)) a))]
  apply sum_congr rfl
  intro a _
  rw [commonTwistComparisonMat_nat R N F G f H c m rfl b a b.2 a.2]

end ToS3B

/-- The original-sign total comparison to the source S3B model. -/
def commonTwistCechLeft :
    commonTwistTotalCech R N F G f hN ⟶ s3bTotalCech R N F hN :=
  (commonTwistPolyLeft R N F G f hN).primalTotalMap

/-- The original-sign total comparison to the target S3B model. -/
def commonTwistCechRight :
    commonTwistTotalCech R N F G f hN ⟶ s3bTotalCech R N G hN :=
  (commonTwistPolyRight R N F G f hN).primalTotalMap

theorem commonTwistCechLeft_columnActual (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    s3bColumnActual R N F hN m q k hk
      (((commonTwistCechLeft R N F G f hN).f k).hom x) =
      moduleCechLinearMap (commonTwistStage R N F G f m).leftTermMap q
        (commonTwistColumnActual R N F G f hN m q k hk x) :=
  commonTwistPolyHom_columnActual R N F G f hN F
    (fun n => (commonTwistStage R N F G f n).leftTermMap)
    (commonTwist_left_chain R N F G f) m q k hk x

theorem commonTwistCechRight_columnActual (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (x : (commonTwistTotalCech R N F G f hN).X k) :
    s3bColumnActual R N G hN m q k hk
      (((commonTwistCechRight R N F G f hN).f k).hom x) =
      moduleCechLinearMap (commonTwistStage R N F G f m).rightTermMap q
        (commonTwistColumnActual R N F G f hN m q k hk x) :=
  commonTwistPolyHom_columnActual R N F G f hN G
    (fun n => (commonTwistStage R N F G f n).rightTermMap)
    (commonTwist_right_chain R N F G f) m q k hk x

/-- The genuine common presentation applied to the genuine zero column. -/
def commonTwistAugmentationNatLinear (q : ℕ) :
    (commonTwistTotalCech R N F G f hN).X (q : ℤ) →ₗ[R] actualModuleCochains F q :=
  (moduleCechLinearMap (commonTwistAugmentation R N F G f) q).comp
    (commonTwistColumnActual R N F G f hN 0 q q (by omega))

/-- The left total comparison preserves the original common augmentation
literally, rather than only after passing to a cohomology class. -/
theorem commonTwistCechLeft_augmentation (q : ℕ)
    (x : (commonTwistTotalCech R N F G f hN).X (q : ℤ)) :
    s3bAugmentationNatLinear R N F hN q
      (((commonTwistCechLeft R N F G f hN).f q).hom x) =
      commonTwistAugmentationNatLinear R N F G f hN q x := by
  change moduleCechLinearMap (resolutionπ R N F 0) q
    (s3bColumnActual R N F hN 0 q q (by omega) _) = _
  rw [commonTwistCechLeft_columnActual]
  change ((moduleCechLinearMap (resolutionπ R N F 0) q).comp
    (moduleCechLinearMap (commonTwistStage R N F G f 0).leftTermMap q)) _ = _
  rw [moduleCechLinearMap_comp, commonTwist_left_augmentation]
  rfl

/-- The right total comparison induces the originally given map f on the
actual augmented sheaf cochains. -/
theorem commonTwistCechRight_augmentation (q : ℕ)
    (x : (commonTwistTotalCech R N F G f hN).X (q : ℤ)) :
    s3bAugmentationNatLinear R N G hN q
      (((commonTwistCechRight R N F G f hN).f q).hom x) =
      moduleCechLinearMap f q (commonTwistAugmentationNatLinear R N F G f hN q x) := by
  change moduleCechLinearMap (resolutionπ R N G 0) q
    (s3bColumnActual R N G hN 0 q q (by omega) _) = _
  rw [commonTwistCechRight_columnActual]
  change ((moduleCechLinearMap (resolutionπ R N G 0) q).comp
    (moduleCechLinearMap (commonTwistStage R N F G f 0).rightTermMap q)) _ = _
  rw [moduleCechLinearMap_comp, commonTwist_right_augmentation,
    ← moduleCechLinearMap_comp]
  rfl

/-- An actual augmented cochain map on all integer degrees. Its nonnegative
components are proved below to be the genuine common presentation. -/
def commonTwistAugmentationCech :
    commonTwistTotalCech R N F G f hN ⟶
      sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N) :=
  commonTwistCechLeft R N F G f hN ≫ s3bAugmentation R N F hN

/-- Coordinate readback for the actual common augmentation cochain map. -/
theorem commonTwistAugmentationCech_coordinates (q : ℕ)
    (x : (commonTwistTotalCech R N F G f hN).X (q : ℤ)) :
    s3bResolvedCoordinates R N F q q rfl
      (((commonTwistAugmentationCech R N F G f hN).f q).hom x) =
      commonTwistAugmentationNatLinear R N F G f hN q x := by
  change s3bResolvedCoordinates R N F q q rfl
    (((s3bAugmentation R N F hN).f q).hom
      (((commonTwistCechLeft R N F G f hN).f q).hom x)) = _
  rw [s3bAugmentation_f_coordinates]
  exact commonTwistCechLeft_augmentation R N F G f hN q x

end ArithCoh.SerreLambda
