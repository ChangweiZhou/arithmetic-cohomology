module

public import RequestProject.SerreLambda.CommonTwistDualSheafTranspose
public import RequestProject.SerreLambda.P1OneColumnTrace
public import RequestProject.SerreLambda.S3BSerreDualTotalComparison
public import RequestProject.PNSerreDuality.S3BColumns
public import RequestProject.PNSerreDuality.TwistCechLaurentComplex

/-! Literal Laurent and actual Čech coordinates for the original P¹ augmentation
and its global transpose. All coordinates are evaluation in column zero and
reconstruction by the original twist Čech equivalence. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset NumberField
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre ArithCoh.Curves
  ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent
  ArithCoh.TwistGeneration ArithCoh.RelativeCanonical

namespace ArithCoh.SerreLambda

section OneColumn
variable (R : Type) [CommRing R] (n : ℤ)

/-- Literal primal zero-slot evaluation, with its original Laurent degree. -/
def p1OneColumnPrimalCoordinates (q : ℕ)
    (x : (totT R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X (q : ℤ)) : laurentTerm R 1 n q :=
  ⟨x.1 0 0, by
    have h := (x.2 0 0).1 (show allSlots (p1OneColumnPolyData R n) 0 0 by
      simp [allSlots, p1OneColumnPolyData])
    simpa only [p1OneColumnPolyData, sub_zero] using h⟩

/-- Literal dual zero-slot evaluation in the omega-complement convention. -/
def p1OneColumnDualCoordinates (q : ℕ)
    (x : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X (q : ℤ)) :
    laurentTerm R 1 (-((1 : ℤ) + 1) - n) q :=
  ⟨x.1 0 0, by
    have h := (x.2 0 0).1 (show allSlots (p1OneColumnPolyData R n) (-0) 0 by
      simp [allSlots, p1OneColumnPolyData])
    change x.1 0 0 ∈ laurentTerm R 1 (-n - 1 - 1) ((q : ℤ) - 0) at h
    simpa only [sub_zero, show -n - 1 - 1 = -((1 : ℤ) + 1) - n by ring] using h⟩

/-- Reconstruct actual complementary-twist cochains from that literal slot. -/
def p1OneColumnDualActual (q : ℕ)
    (x : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X (q : ℤ)) :
    actualModuleCochains (PNTwist R 1 (-((1 : ℤ) + 1) - n)) q :=
  (twistCechLaurentEquiv R 1 (-((1 : ℤ) + 1) - n) q).symm
    (p1OneColumnDualCoordinates R n q x)

@[simp] theorem p1OneColumnDualActual_laurent (q : ℕ)
    (x : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X (q : ℤ)) :
    (twistCechLaurentEquiv R 1 (-((1 : ℤ) + 1) - n) q
      (p1OneColumnDualActual R n q x)).1 = x.1 0 0 := by
  rw [p1OneColumnDualActual, LinearEquiv.apply_symm_apply]
  rfl

/-- Insert an actual complementary-twist cochain in the literal zero slot.
This is the original `insLin 0 0`, using the accepted Laurent coordinates. -/
def p1OneColumnDualInsert (q : ℕ)
    (y : actualModuleCochains (PNTwist R 1 (-((1 : ℤ) + 1) - n)) q) :
    (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X (q : ℤ) := by
  classical
  refine ⟨insLin R 1 0 0
    (twistCechLaurentEquiv R 1 (-((1 : ℤ) + 1) - n) q y).1, ?_⟩
  intro j b
  rw [insLin_apply]
  constructor
  · intro hb
    have hj : j = 0 := by
      by_contra hj
      change b < (if -j = 0 then 1 else 0) at hb
      simp [show -j ≠ 0 by omega] at hb
    subst j
    have hb0 : b = 0 := by
      change b < (if -(0 : ℤ) = 0 then 1 else 0) at hb
      simpa using hb
    subst b
    rw [if_pos ⟨rfl, rfl⟩]
    change _ ∈ laurentTerm R 1 (-n - 1 - 1) ((q : ℤ) - 0)
    simpa only [sub_zero, show -n - 1 - 1 = -((1 : ℤ) + 1) - n by ring] using
      (twistCechLaurentEquiv R 1 (-((1 : ℤ) + 1) - n) q y).2
  · intro hb
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    apply hb
    simp [allSlots, p1OneColumnPolyData]

@[simp] theorem p1OneColumnDualInsert_zero (q : ℕ)
    (y : actualModuleCochains (PNTwist R 1 (-((1 : ℤ) + 1) - n)) q) :
    (p1OneColumnDualInsert R n q y).1 0 0 =
      (twistCechLaurentEquiv R 1 (-((1 : ℤ) + 1) - n) q y).1 := by
  simp [p1OneColumnDualInsert, insLin_apply]

@[simp] theorem p1OneColumnDualActual_insert (q : ℕ)
    (y : actualModuleCochains (PNTwist R 1 (-((1 : ℤ) + 1) - n)) q) :
    p1OneColumnDualActual R n q (p1OneColumnDualInsert R n q y) = y := by
  apply (twistCechLaurentEquiv R 1 (-((1 : ℤ) + 1) - n) q).injective
  apply Subtype.ext
  rw [p1OneColumnDualActual_laurent, p1OneColumnDualInsert_zero]

/-- The actual inverse Laurent--Čech chain isomorphism reads exactly the
original Laurent coordinates of the original natural-degree extension readback. -/
theorem p1TwistLaurentCechIso_inv_coordinates (q : ℕ)
    (z : (sheafCechComplexZ (baseAction (pnBase R 1) (PNTwist R 1 n))
      (pnSys R 1)).X (q : ℤ)) :
    (((twistLaurentCechIso R 1 n).inv.f q).hom z).1 =
      (twistCechLaurentEquiv R 1 n q
        (s3bResolvedCoordinates R 1 (PNTwist R 1 n) q q rfl z)).1 := by
  let y := ((twistLaurentCechIso R 1 n).inv.f q).hom z
  have hc : s3bResolvedCoordinates R 1 (PNTwist R 1 n) q q rfl
      (((twistLaurentToCech R 1 n).f q).hom y) =
      (twistCechLaurentEquiv R 1 n q).symm y := by
    exact congrArg (fun f => (f.f q).hom y)
      (ComplexShape.embeddingUpNat.homRestrict_liftExtend
        (twistLaurentToCechNat R 1 n) (twistLaurentToCechNat_hasLift R 1 n))
  have hz : ((twistLaurentToCech R 1 n).f q).hom y = z := by
    exact congrArg (fun f => (f.f (q : ℤ)).hom z)
      (Iso.inv_hom_id (twistLaurentCechIso R 1 n))
  rw [hz] at hc
  have h := congrArg (twistCechLaurentEquiv R 1 n q) hc
  rw [LinearEquiv.apply_symm_apply] at h
  exact (congrArg Subtype.val h).symm

/-- Transport along an equality of twist degrees leaves the actual Laurent
coefficient unchanged. This includes the two omega-complement spellings. -/
theorem p1TwistDegreeTransport_laurent (a b : ℤ) (h : a = b) (q : ℕ)
    (y : actualModuleCochains (PNTwist R 1 a) q) :
    (twistCechLaurentEquiv R 1 b q
      (moduleCechLinearMap (eqToIso (congrArg (PNTwist R 1) h)).hom q y)).1 =
      (twistCechLaurentEquiv R 1 a q y).1 := by
  subst b
  rfl

end OneColumn

section Augmentation
variable (R : Type) [CommRing R] [IsNoetherianRing R]
  (F : (space R 1).Modules) [F.IsFinitePresentation]
  (n : ℤ) (e : F ⟶ PNTwist R 1 n)

/-- The original augmentation transpose as an actual complementary-twist map. -/
def p1AugmentationTransposeTerm :
    PNTwist R 1 (-((1 : ℤ) + 1) - n) ⟶ s3bAffineDualTerm R 1 F 0 :=
  twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0 ≫
    commonTwistDualSheafTranspose (p1S3BAugmentationToOne R F n e) (-((1 : ℤ) + 1))

/-- The polynomial primal map is the original augmentation and genuine
source map, on every actual nonnegative Čech degree. -/
theorem p1AugmentationPrimalTotal_coordinates (q : ℕ)
    (x : (s3bTotalCech R 1 F (by decide)).X (q : ℤ)) :
    (((p1S3BAugmentationPolyMap R F n e).primalTotalMap.f q).hom x).1 0 0 =
      (twistCechLaurentEquiv R 1 n q
        (moduleCechLinearMap e q
          (s3bResolvedCoordinates R 1 F q q rfl
            (((s3bAugmentation R 1 F (by decide)).f q).hom x)))).1 := by
  classical
  rw [s3bAugmentation_f_coordinates]
  have hm :
      (twistSumCechLaurentEquiv (R := R) (N := 1) (fun _ : Fin 1 => n) q
        (moduleCechLinearMap (p1S3BAugmentationToOne R F n e) q
          (s3bColumnActual R 1 F (by decide) 0 q q (by omega) x)) (0 : Fin 1)).1 =
      ∑ a : Fin (resolutionPresentation R 1 F 0).rank,
        mulCochain (twistSumMat R 1 (p1S3BAugmentationToOne R F n e) (0 : Fin 1) a)
          (x.1 0 a) := by
    have hraw := twistSumCechLaurentEquiv_map
      (fun _ : Fin (resolutionPresentation R 1 F 0).rank =>
        -((resolutionPresentation R 1 F 0).degree : ℤ))
      (fun _ : Fin 1 => n) (p1S3BAugmentationToOne R F n e) q
      (s3bColumnActual R 1 F (by decide) 0 q q (by omega) x) (0 : Fin 1)
    rw [s3bColumnActual_laurent] at hraw
    exact hraw
  have hp : p1S3BAugmentationToOne R F n e ≫
      twistSumπ R 1 (fun _ : Fin 1 => n) 0 = resolutionπ R 1 F 0 ≫ e := by
    simp only [p1S3BAugmentationToOne, Category.assoc, twistSumι_π_self,
      Category.comp_id]
  have hl : (twistSumCechLaurentEquiv (fun _ : Fin 1 => n) q
      (moduleCechLinearMap (p1S3BAugmentationToOne R F n e) q
        (s3bColumnActual R 1 F (by decide) 0 q q (by omega) x)) 0).1 =
      (twistCechLaurentEquiv R 1 n q
        (moduleCechLinearMap e q
          (moduleCechLinearMap (resolutionπ R 1 F 0) q
            (s3bColumnActual R 1 F (by decide) 0 q q (by omega) x)))).1 := by
    change (twistCechLaurentEquiv R 1 n q
      ((moduleCechLinearMap (twistSumπ R 1 (fun _ : Fin 1 => n) 0) q).comp
        (moduleCechLinearMap (p1S3BAugmentationToOne R F n e) q) _)).1 = _
    rw [moduleCechLinearMap_comp, hp, ← moduleCechLinearMap_comp]
    rfl
  refine Eq.trans ?_ (hm.symm.trans hl)
  change (p1S3BAugmentationPolyMap R F n e).columnMap x.1 0 0 = _
  rw [PolyDataHom.columnMap_apply, if_pos (show 0 < (p1OneColumnPolyData R n).rank 0 by
    simp [p1OneColumnPolyData])]
  change (∑ a ∈ range (s3bRank R 1 F 0),
    mulCochain (p1S3BAugmentationMatrix R F n e 0 0 a) (x.1 0 a)) = _
  rw [s3bRank_nat R 1 F 0 (by simp),
    ← Fin.sum_univ_eq_sum_range (fun a =>
      mulCochain (p1S3BAugmentationMatrix R F n e 0 0 a) (x.1 0 a))]
  apply sum_congr rfl
  intro a _
  exact congrArg (fun p => mulCochain p (x.1 0 a))
    (p1S3BAugmentationMatrix_zero R F n e 0 a (by decide) a.2)

/-- The actual global complementary-twist map has exactly the transposed
augmentation matrix on each standard intersection. -/
theorem p1AugmentationTransposeTerm_laurent (q : ℕ)
    (y : actualModuleCochains (PNTwist R 1 (-((1 : ℤ) + 1) - n)) q)
    (b : Fin (resolutionPresentation R 1 F 0).rank) :
    (s3bDualCechLaurentEquiv R 1 F 0 q
      (moduleCechLinearMap (p1AugmentationTransposeTerm R F n e) q y) b).1 =
      mulCochain (p1S3BAugmentationMatrix R F n e 0 0 b)
        (twistCechLaurentEquiv R 1 (-((1 : ℤ) + 1) - n) q y).1 := by
  funext I
  change ΛC (s3bAffineDualDegree R 1 F 0)
    (fun J => (twistSumπ R 1
      (fun _ : Fin (resolutionPresentation R 1 F 0).rank => s3bAffineDualDegree R 1 F 0)
      b).app (stdInter R 1 J)
        ((p1AugmentationTransposeTerm R F n e).app (stdInter R 1 J) (y.1 J))) I = _
  by_cases hI : I.Nonempty
  · let a := hI.choose
    have ha : a ∈ I := hI.choose_spec
    rw [ΛC_pos _ _ hI]
    change Λ _ hI ((twistSumπ R 1 _ b).app _
      ((commonTwistDualSheafTranspose (p1S3BAugmentationToOne R F n e)
        (-((1 : ℤ) + 1))).app _
        ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app _ (y.1 I)))) = _
    rw [commonTwistDualSheafTranspose_app _ _ _ a (Finset.inf_le ha)]
    refine (Λ_twistSumSectionTranspose (p1S3BAugmentationToOne R F n e)
      (-((1 : ℤ) + 1)) hI ha
      ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app _ (y.1 I)) b).trans ?_
    rw [Fin.sum_univ_one,
      p1S3BAugmentationMatrix_zero R F n e 0 b (by decide) b.2]
    change _ * toLaurentAlg (Λ _ hI
      ((twistSumι R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0 ≫
        twistSumπ R 1 (fun _ : Fin 1 => -((1 : ℤ) + 1) - n) 0).app _ (y.1 I))) = _
    rw [twistSumι_π_self]
    simp only [mulCochain, twistCechLaurentEquiv_apply, ΛC_pos _ _ hI]
    rfl
  · simp [ΛC, hI, mulCochain, twistCechLaurentEquiv_apply, toLaurentAlg_zero]

/-- Literal readback of the polynomial dual map is the original global
augmentation transpose, with no unknown scalar or sign. -/
theorem p1AugmentationDualTotal_columnActual (q : ℕ)
    (y : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X (q : ℤ)) :
    s3bDualColumnActual R 1 F (by decide) 0 q q (by omega)
      (((p1S3BAugmentationPolyMap R F n e).dualTotalMap.f q).hom y) =
      moduleCechLinearMap (p1AugmentationTransposeTerm R F n e) q
        (p1OneColumnDualActual R n q y) := by
  apply (s3bDualCechLaurentEquiv R 1 F 0 q).injective
  rw [s3bDualColumnActual_laurent]
  funext b
  apply Subtype.ext
  rw [p1AugmentationTransposeTerm_laurent, p1OneColumnDualActual_laurent]
  change (p1S3BAugmentationPolyMap R F n e).dual.columnMap y.1 0 b = _
  rw [PolyDataHom.columnMap_apply, if_pos (show
    b.val < (s3bPolyData R 1 F (by decide)).dual.rank 0 by
      change b.val < s3bRank R 1 F 0
      rw [s3bRank_nat R 1 F 0 (by simp)]
      exact b.2)]
  change (∑ a ∈ range 1,
    mulCochain (p1S3BAugmentationMatrix R F n e 0 a b) (y.1 0 a)) = _
  simp only [sum_range_one]

/-- Every other dual column is literally zero: the augmentation matrix is
supported only in sheaf degree zero. -/
theorem p1AugmentationDualTotal_other (k j : ℤ) (hj : j ≠ 0) (b : ℕ)
    (y : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X k) :
    (((p1S3BAugmentationPolyMap R F n e).dualTotalMap.f k).hom y).1 j b = 0 := by
  classical
  change (p1S3BAugmentationPolyMap R F n e).dual.columnMap y.1 j b = 0
  rw [PolyDataHom.columnMap_apply]
  split_ifs
  · change (∑ a ∈ range (if -j = 0 then 1 else 0), _) = 0
    simp only [if_neg (show -j ≠ 0 by omega), range_zero, sum_empty]
  · rfl

/-- In all nonnegative total degrees, the polynomial transpose is exactly
insertion of the actual sheaf transpose into the original dual column. -/
theorem p1AugmentationDualTotal_eq_insert (q : ℕ)
    (y : (totG R 1 (p1OneColumnPolyData R n) (allSlots (p1OneColumnPolyData R n))
      (allSlots_ok (p1OneColumnPolyData R n))).X (q : ℤ)) :
    ((p1S3BAugmentationPolyMap R F n e).dualTotalMap.f q).hom y =
      s3bDualColumnInsert R 1 F (by decide) 0 q q (by omega)
        (moduleCechLinearMap (p1AugmentationTransposeTerm R F n e) q
          (p1OneColumnDualActual R n q y)) := by
  apply Subtype.ext
  funext j b
  by_cases hj : j = 0
  · subst j
    by_cases hb : b < (resolutionPresentation R 1 F 0).rank
    · have h := congrArg (fun z => (s3bDualCechLaurentEquiv R 1 F 0 q z ⟨b, hb⟩).1)
        (p1AugmentationDualTotal_columnActual R F n e q y)
      have hread := congrArg
        (fun z : (∀ b' : Fin (resolutionPresentation R 1 F 0).rank,
          laurentTerm R 1 (s3bAffineDualDegree R 1 F 0) q) => (z ⟨b, hb⟩).1)
        (s3bDualColumnActual_laurent R 1 F (by decide) 0 q q (by omega)
          (((p1S3BAugmentationPolyMap R F n e).dualTotalMap.f q).hom y))
      exact hread.symm.trans (h.trans
        (s3bDualColumnInsert_same R 1 F (by decide) 0 q q (by omega)
          (moduleCechLinearMap (p1AugmentationTransposeTerm R F n e) q
            (p1OneColumnDualActual R n q y)) ⟨b, hb⟩).symm)
    · have hz (z : (s3bDualTotalCech R 1 F (by decide)).X (q : ℤ)) : z.1 0 b = 0 := by
        apply (z.2 0 b).2
        change ¬ b < s3bRank R 1 F 0
        rwa [s3bRank_nat R 1 F 0 (by simp)]
      rw [hz, hz]
  · rw [p1AugmentationDualTotal_other R F n e q j hj b y,
      s3bDualColumnInsert_other R 1 F (by decide) 0 q q (by omega) _ j hj b]

end Augmentation

end ArithCoh.SerreLambda
