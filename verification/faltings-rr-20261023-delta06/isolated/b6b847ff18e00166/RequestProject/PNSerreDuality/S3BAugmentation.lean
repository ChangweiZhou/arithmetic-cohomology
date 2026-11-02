module

public import RequestProject.PNSerreDuality.S3BLocalTrace
public import RequestProject.PNSerreDuality.TwistSumCechLaurentEquiv
public import Mathlib.Algebra.Homology.Embedding.HomEquiv

/-!
# The actual S3B augmentation in Čech coordinates

Column extraction reconstructs the actual sheaf cochains using the inverse Laurent
equivalence. Column zero is then sent through the genuine presentation onto the resolved
sheaf. The actual chain map includes the incoming degree-minus-one boundary. Its quasi-isomorphism
through the finite Čech-degree filtration remains separate.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- Extract column `-m` in total degree `k`, whose actual Čech degree is `q = k+m`. -/
def s3bColumnCoordinates (m q : ℕ) (k : ℤ) (hk : k + m = q) :
    (s3bTotalCech R N F hN).X k →ₗ[R]
      (Fin (resolutionPresentation R N F m).rank →
        laurentTerm R N (-((resolutionPresentation R N F m).degree : ℤ)) q) where
  toFun x l := ⟨x.1 (-(m : ℤ)) l.1, by
    have hm := (x.2 (-(m : ℤ)) l.1).1 (show
      l.1 < (s3bPolyData R N F hN).rank (-(m : ℤ)) from by
        change l.1 < s3bRank R N F (-(m : ℤ))
        rw [s3bRank_nat R N F m rfl]
        exact l.2)
    change _ ∈ laurentTerm R N (s3bDeg R N F (-(m : ℤ))) (k - -(m : ℤ)) at hm
    rw [s3bDeg_nat R N F m rfl, show k - -(m : ℤ) = q by omega] at hm
    exact hm⟩
  map_add' x y := by ext l; rfl
  map_smul' r x := by ext l; rfl

/-- Reconstruct the genuine `E_m`-valued Čech cochain in that column. -/
def s3bColumnActual (m q : ℕ) (k : ℤ) (hk : k + m = q) :
    (s3bTotalCech R N F hN).X k →ₗ[R]
      actualModuleCochains (resolutionTerm R N F m) q :=
  (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F m).rank =>
      -((resolutionPresentation R N F m).degree : ℤ)) q).symm.toLinearMap.comp
    (s3bColumnCoordinates R N F hN m q k hk)

lemma s3bColumnActual_laurent (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (x : (s3bTotalCech R N F hN).X k) :
    twistSumCechLaurentEquiv (R := R) (N := N)
      (fun _ : Fin (resolutionPresentation R N F m).rank =>
        -((resolutionPresentation R N F m).degree : ℤ)) q
      (s3bColumnActual R N F hN m q k hk x) = s3bColumnCoordinates R N F hN m q k hk x :=
  LinearEquiv.apply_symm_apply _ _

/-- At column zero, the actual total differential is the Čech differential plus the
polynomial matrix of the actual first S3B map. -/
lemma s3bTotal_d_zero (k : ℤ) (x : (s3bTotalCech R N F hN).X k)
    (l : Fin (resolutionPresentation R N F 0).rank) :
    (((s3bTotalCech R N F hN).d k (k + 1)).hom x).1 0 l =
      (ArithCoh.Laurent.constSys (Fin (N + 1)) R).d (x.1 0 l) +
      ∑ l' : Fin (resolutionPresentation R N F 1).rank,
        mulCochain (twistSumMat R N (s3bTwistDifferential R N F 0) l l') (x.1 (-1) l') := by
  classical
  let P := s3bPolyData R N F hN
  change (if k + 1 = k + 1 then
      totD P (allSlots P) (fun j => j.negOnePow) 1 x.1 else 0) 0 l =
    (ArithCoh.Laurent.constSys (Fin (N + 1)) R).d (x.1 0 l) +
      ∑ l' : Fin (resolutionPresentation R N F 1).rank,
        mulCochain (twistSumMat R N (s3bTwistDifferential R N F 0) l l')
          (x.1 (-1) l')
  rw [if_pos rfl, totD_apply, if_pos (show allSlots P 0 l from by
    change l.1 < s3bRank R N F 0
    rw [s3bRank_nat R N F 0 (by omega)]
    exact l.2)]
  simp only [Int.negOnePow_zero, Units.val_one, one_smul, sub_zero, zero_sub]
  congr 1
  change ∑ l' ∈ Finset.range (s3bRank R N F (-1)),
      mulCochain (s3bMat R N F 0 l l') (x.1 (-1) l') = _
  rw [s3bRank_nat R N F 1 (by omega)]
  rw [← Fin.sum_univ_eq_sum_range (fun l' =>
    mulCochain (s3bMat R N F 0 l l') (x.1 (-1) l'))]
  apply Finset.sum_congr rfl
  intro l' _
  rw [s3bMat_nat R N F 0 (by omega) l l' l.2 l'.2]


lemma s3bColumnCoordinates_d_zero (q : ℕ) (x : (s3bTotalCech R N F hN).X (q : ℤ))
    (l : Fin (resolutionPresentation R N F 0).rank) :
    (s3bColumnCoordinates R N F hN 0 (q + 1) (q + 1) (by omega)
      (((s3bTotalCech R N F hN).d q (q + 1)).hom x) l).1 =
      (ArithCoh.Laurent.constSys (Fin (N + 1)) R).d
        (s3bColumnCoordinates R N F hN 0 q q (by omega) x l).1 +
      ∑ l' : Fin (resolutionPresentation R N F 1).rank,
        mulCochain (twistSumMat R N (s3bTwistDifferential R N F 0) l l')
          (s3bColumnCoordinates R N F hN 1 (q + 1) q (by omega) x l').1 :=
  s3bTotal_d_zero R N F hN q x l

/-- The same column identity on genuine sheaf Čech cochains. -/
lemma s3bColumnActual_d_zero (q : ℕ) (x : (s3bTotalCech R N F hN).X (q : ℤ)) :
    s3bColumnActual R N F hN 0 (q + 1) (q + 1) (by omega)
        (((s3bTotalCech R N F hN).d q (q + 1)).hom x) =
      concentratedDifferential
        (baseCechSystem (baseAction (pnBase R N) (resolutionTerm R N F 0)) (pnSys R N))
        (q + 1) (s3bColumnActual R N F hN 0 q q (by omega) x) +
      moduleCechLinearMap (s3bTwistDifferential R N F 0) (q + 1)
        (s3bColumnActual R N F hN 1 (q + 1) q (by omega) x) := by
  apply (twistSumCechLaurentEquiv (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F 0).rank =>
      -((resolutionPresentation R N F 0).degree : ℤ)) (q + 1)).injective
  rw [s3bColumnActual_laurent, map_add]
  funext l
  apply Subtype.ext
  simp only [Pi.add_apply, Submodule.coe_add]
  have hv := twistSumCechLaurentEquiv_d (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F 0).rank =>
      -((resolutionPresentation R N F 0).degree : ℤ)) q
    (s3bColumnActual R N F hN 0 q q (by omega) x) l
  have hh := twistSumCechLaurentEquiv_map (R := R) (N := N)
    (fun _ : Fin (resolutionPresentation R N F 1).rank =>
      -((resolutionPresentation R N F 1).degree : ℤ))
    (fun _ : Fin (resolutionPresentation R N F 0).rank =>
      -((resolutionPresentation R N F 0).degree : ℤ))
    (s3bTwistDifferential R N F 0) (q + 1)
    (s3bColumnActual R N F hN 1 (q + 1) q (by omega) x) l
  rw [s3bColumnActual_laurent] at hv hh
  exact (s3bColumnCoordinates_d_zero R N F hN q x l).trans
    (congrArg₂ (· + ·) hv.symm hh.symm)

/-- The degree-`q` augmentation is the actual presentation `E₀ → F`, with no sign correction. -/
def s3bAugmentationNatLinear (q : ℕ) :
    (s3bTotalCech R N F hN).X (q : ℤ) →ₗ[R] actualModuleCochains F q :=
  (moduleCechLinearMap (resolutionπ R N F 0) q).comp
    (s3bColumnActual R N F hN 0 q q (by omega))

/-- The actual presentation kills the horizontal contribution and commutes with Čech d. -/
lemma s3bAugmentationNatLinear_d (q : ℕ) (x : (s3bTotalCech R N F hN).X (q : ℤ)) :
    s3bAugmentationNatLinear R N F hN (q + 1)
        (((s3bTotalCech R N F hN).d q (q + 1)).hom x) =
      concentratedDifferential (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N))
        (q + 1) (s3bAugmentationNatLinear R N F hN q x) := by
  change moduleCechLinearMap (resolutionπ R N F 0) (q + 1)
    (s3bColumnActual R N F hN 0 (q + 1) (q + 1) (by omega)
      (((s3bTotalCech R N F hN).d q (q + 1)).hom x)) = _
  rw [s3bColumnActual_d_zero, map_add, moduleCechLinearMap_d]
  have hz : moduleCechLinearMap (resolutionπ R N F 0) (q + 1)
      (moduleCechLinearMap (s3bTwistDifferential R N F 0) (q + 1)
        (s3bColumnActual R N F hN 1 (q + 1) q (by omega) x)) = 0 := by
    change ((moduleCechLinearMap (resolutionπ R N F 0) (q + 1)).comp
      (moduleCechLinearMap (s3bTwistDifferential R N F 0) (q + 1))) _ = 0
    rw [moduleCechLinearMap_comp, s3bTwistDifferential_comp_presentation,
      moduleCechLinearMap_zero, LinearMap.zero_apply]
  rw [hz, add_zero]
  rfl

/-- The augmentation on the restriction to nonnegative degrees, using the actual Čech target. -/
def s3bAugmentationNat :
    (s3bTotalCech R N F hN).restriction ComplexShape.embeddingUpNat ⟶
      sheafCechComplex (baseAction (pnBase R N) F) (pnSys R N) where
  f q := ModuleCat.ofHom (s3bAugmentationNatLinear R N F hN q)
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ((sheafCechComplex (baseAction (pnBase R N) F) (pnSys R N)).d i (i + 1)).hom
        (s3bAugmentationNatLinear R N F hN i x) =
      s3bAugmentationNatLinear R N F hN (i + 1)
        (((s3bTotalCech R N F hN).d i (i + 1)).hom x)
    rw [show (sheafCechComplex (baseAction (pnBase R N) F) (pnSys R N)).d i (i + 1) =
      ModuleCat.ofHom (concentratedDifferential
        (baseCechSystem (baseAction (pnBase R N) F) (pnSys R N)) (i + 1)) from
      by simp only [sheafCechComplex, systemCechComplex, CochainComplex.of_d]]
    exact (s3bAugmentationNatLinear_d R N F hN i x).symm

/-- The incoming differential from degree minus one is killed by the augmentation. -/
lemma s3bAugmentationNatLinear_boundary (x : (s3bTotalCech R N F hN).X (-1)) :
    s3bAugmentationNatLinear R N F hN 0
      (((s3bTotalCech R N F hN).d (-1) 0).hom x) = 0 := by
  have hcol : s3bColumnActual R N F hN 0 0 0 (by omega)
      (((s3bTotalCech R N F hN).d (-1) 0).hom x) =
      moduleCechLinearMap (s3bTwistDifferential R N F 0) 0
        (s3bColumnActual R N F hN 1 0 (-1) (by omega) x) := by
    apply (twistSumCechLaurentEquiv (R := R) (N := N)
      (fun _ : Fin (resolutionPresentation R N F 0).rank =>
        -((resolutionPresentation R N F 0).degree : ℤ)) 0).injective
    rw [s3bColumnActual_laurent]
    funext l
    apply Subtype.ext
    have hh := twistSumCechLaurentEquiv_map (R := R) (N := N)
      (fun _ : Fin (resolutionPresentation R N F 1).rank =>
        -((resolutionPresentation R N F 1).degree : ℤ))
      (fun _ : Fin (resolutionPresentation R N F 0).rank =>
        -((resolutionPresentation R N F 0).degree : ℤ))
      (s3bTwistDifferential R N F 0) 0
      (s3bColumnActual R N F hN 1 0 (-1) (by omega) x) l
    rw [s3bColumnActual_laurent] at hh
    apply Eq.trans ?_ hh.symm
    change (((s3bTotalCech R N F hN).d (-1) 0).hom x).1 0 l =
      ∑ l' : Fin (resolutionPresentation R N F 1).rank,
        mulCochain (twistSumMat R N (s3bTwistDifferential R N F 0) l l') (x.1 (-1) l')
    have hd := s3bTotal_d_zero R N F hN (-1) x l
    have hl : l.1 < (s3bPolyData R N F hN).rank 0 := by
      change l.1 < s3bRank R N F 0
      rw [s3bRank_nat R N F 0 (by omega)]
      exact l.2
    have hx0 := eq_zero_of_mem_laurentTerm_neg ((x.2 0 l).1 hl) (by omega)
    rw [hx0, map_zero, zero_add] at hd
    exact hd
  change moduleCechLinearMap (resolutionπ R N F 0) 0
    (s3bColumnActual R N F hN 0 0 0 (by omega)
      (((s3bTotalCech R N F hN).d (-1) 0).hom x)) = 0
  rw [hcol]
  change ((moduleCechLinearMap (resolutionπ R N F 0) 0).comp
    (moduleCechLinearMap (s3bTwistDifferential R N F 0) 0)) _ = 0
  rw [moduleCechLinearMap_comp, s3bTwistDifferential_comp_presentation,
    moduleCechLinearMap_zero, LinearMap.zero_apply]

lemma s3bAugmentationNat_hasLift :
    ComplexShape.embeddingUpNat.HasLift (s3bAugmentationNat R N F hN) := by
  intro j hj i' hi
  have hj0 : j = 0 := by
    cases j with
    | zero => rfl
    | succ j =>
      exfalso
      exact hj.2 j (by simp [ComplexShape.up_Rel])
  subst j
  have hi' : i' = -1 := by
    change i' + 1 = (0 : ℤ) at hi
    omega
  subst i'
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact s3bAugmentationNatLinear_boundary R N F hN x

/-- The actual augmentation from the complete S3B Laurent total to the resolved sheaf's
existing integer-graded Čech complex. It is induced by the genuine presentation `E₀ → F`. -/
def s3bAugmentation :
    s3bTotalCech R N F hN ⟶
      sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N) :=
  ComplexShape.embeddingUpNat.liftExtend (s3bAugmentationNat R N F hN)
    (s3bAugmentationNat_hasLift R N F hN)

end ArithCoh.PNSerre
