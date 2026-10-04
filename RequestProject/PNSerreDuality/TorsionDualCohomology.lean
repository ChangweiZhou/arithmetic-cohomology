module

public import RequestProject.PNSerreDuality.TorsionCechConeRegression
public import RequestProject.PNSerreDuality.TorsionLaurentScalar
public import RequestProject.PNSerreDuality.P1TopResidue
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.Homology

/-! The nonzero two-torsion in degree two of the actual shifted dual is computed
on its checked trace source, using the integral Laurent residue modulo two. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.CechSys ArithCoh.Laurent

namespace ArithCoh.PNSerre

abbrev p1TwoDualTotal := twistHomTwoTermDualTotal p1TwoTwistMap (by decide)
abbrev p1TwoPolyData := twistHomTwoTermData p1TwoTwistMap (by decide)

lemma p1TwoDual_slot_iff (j : ℤ) (l : ℕ) :
    allSlots p1TwoPolyData (-j) l ↔ (j = 0 ∨ j = 1) ∧ l = 0 := by
  change l < (if -j = -1 ∨ -j = 0 then 1 else 0) ↔ _
  split_ifs with hj <;> omega

lemma p1TwoDual_column_mem (k j : ℤ) (x : p1TwoDualTotal.X k) (hj : j = 0 ∨ j = 1) :
    x.1 j 0 ∈ laurentTerm ℤ 1 (-2) (k - j) := by
  have h := (x.2 j 0).1 ((p1TwoDual_slot_iff j 0).2 ⟨hj, rfl⟩)
  simpa [PolyData.dual_deg, p1TwoPolyData, twistHomTwoTermData, twoTermPolyData] using h

lemma p1TwoDual_outside (k j : ℤ) (l : ℕ) (x : p1TwoDualTotal.X k)
    (h : ¬ ((j = 0 ∨ j = 1) ∧ l = 0)) : x.1 j l = 0 :=
  (x.2 j l).2 (fun hs => h ((p1TwoDual_slot_iff j l).1 hs))

/-- Column one is the entire degree-two term. -/
def p1TwoDualTop : p1TwoDualTotal.X 2 →ₗ[ℤ] laurentTerm ℤ 1 (-2) 1 where
  toFun x := ⟨x.1 1 0, by simpa using p1TwoDual_column_mem 2 1 x (Or.inr rfl)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Insertion of a top Cech cochain in column one. -/
def p1TwoDualTopInsert : laurentTerm ℤ 1 (-2) 1 →ₗ[ℤ] p1TwoDualTotal.X 2 where
  toFun c := ⟨fun j l => if j = 1 ∧ l = 0 then c.1 else 0, by
    intro j l
    dsimp only
    constructor
    · intro hjl
      change _ ∈ laurentTerm ℤ 1 (p1TwoPolyData.dual.deg j) (2-j)
      split_ifs with h
      · rcases h with ⟨rfl,rfl⟩
        simpa [PolyData.dual_deg, p1TwoPolyData, twistHomTwoTermData, twoTermPolyData] using c.2
      · exact zero_mem _
    · intro hjl
      rw [if_neg]
      rintro ⟨rfl,rfl⟩
      exact hjl ((p1TwoDual_slot_iff 1 0).2 ⟨Or.inr rfl,rfl⟩)⟩
  map_add' x y := by
    apply Subtype.ext
    funext j l
    change (if j = 1 ∧ l = 0 then x.1 + y.1 else 0) =
      (if j = 1 ∧ l = 0 then x.1 else 0) + (if j = 1 ∧ l = 0 then y.1 else 0)
    split_ifs <;> simp
  map_smul' r x := by
    apply Subtype.ext
    funext j l
    change (if j = 1 ∧ l = 0 then r • x.1 else 0) =
      r • (if j = 1 ∧ l = 0 then x.1 else 0)
    split_ifs <;> simp

@[simp] lemma p1TwoDualTop_insert (c : laurentTerm ℤ 1 (-2) 1) :
    p1TwoDualTop (p1TwoDualTopInsert c) = c := by
  apply Subtype.ext
  simp [p1TwoDualTop, p1TwoDualTopInsert]

lemma p1TwoDualTop_injective : Function.Injective p1TwoDualTop := by
  intro x y h
  apply Subtype.ext
  funext j l
  by_cases hs : (j = 0 ∨ j = 1) ∧ l = 0
  · rcases hs with ⟨hj,rfl⟩
    rcases hj with rfl | rfl
    · exact (eq_zero_of_mem_laurentTerm_gt (p1TwoDual_column_mem 2 0 x (Or.inl rfl))
        (by norm_num)).trans
        (eq_zero_of_mem_laurentTerm_gt (p1TwoDual_column_mem 2 0 y (Or.inl rfl))
          (by norm_num)).symm
    · exact congrArg Subtype.val h
  · rw [p1TwoDual_outside _ _ _ x hs, p1TwoDual_outside _ _ _ y hs]

/-- The two columns of a degree-one cochain, with their actual Cech degrees. -/
def p1TwoDualPrev (u : laurentTerm ℤ 1 (-2) 1) (v : laurentTerm ℤ 1 (-2) 0) :
    p1TwoDualTotal.X 1 :=
  ⟨fun j l => if l = 0 then if j = 0 then u.1 else if j = 1 then v.1 else 0 else 0, by
    intro j l
    dsimp only
    constructor
    · intro hs
      rcases (p1TwoDual_slot_iff j l).1 hs with ⟨hj,rfl⟩
      rcases hj with rfl | rfl
      · simpa [PolyData.dual_deg, p1TwoPolyData, twistHomTwoTermData, twoTermPolyData] using u.2
      · simpa [PolyData.dual_deg, p1TwoPolyData, twistHomTwoTermData, twoTermPolyData] using v.2
    · intro hs
      have h := mt (p1TwoDual_slot_iff j l).2 hs
      split_ifs with hl hj0 hj1 <;> simp_all⟩

/-- At the top, the actual dual total differential is d_Cech plus twice column zero. -/
lemma p1TwoDual_d_top (x : p1TwoDualTotal.X 1) :
    (p1TwoDualTop ((p1TwoDualTotal.d 1 2).hom x)).1 =
      (constSys (Fin 2) ℤ).d (x.1 1 0) + (2 : ℤ) • x.1 0 0 := by
  change (if (1 : ℤ) + 1 = 2 then
    totD p1TwoPolyData.dual (fun j l => allSlots p1TwoPolyData (-j) l)
      (fun _ => 1) ((1 : ℤ)-1).negOnePow x.1 else 0) 1 0 = _
  rw [if_pos (by norm_num), totD_apply,
    if_pos ((p1TwoDual_slot_iff 1 0).2 ⟨Or.inr rfl,rfl⟩)]
  simp only [Int.reduceSub, Int.negOnePow_zero, Units.val_one, one_smul]
  have hr : p1TwoPolyData.dual.rank 0 = 1 := by
    simp [PolyData.dual_rank, p1TwoPolyData, twistHomTwoTermData, twoTermPolyData]
  rw [hr]
  simp only [Finset.sum_range_one]
  change _ + mulCochain (chartSigma p1TwoTwistMap 0) (x.1 0 0) = _
  rw [p1TwoTwistMap_mulCochain]

lemma p1TwoDual_d_prev (u : laurentTerm ℤ 1 (-2) 1) (v : laurentTerm ℤ 1 (-2) 0) :
    (p1TwoDualTop ((p1TwoDualTotal.d 1 2).hom (p1TwoDualPrev u v))).1 =
      (constSys (Fin 2) ℤ).d v.1 + (2 : ℤ) • u.1 := by
  rw [p1TwoDual_d_top]
  simp [p1TwoDualPrev]

lemma p1TwoDual_degree_three_zero : IsZero (p1TwoDualTotal.X 3) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  refine ⟨fun x y => ?_⟩
  apply Subtype.ext
  funext j l
  by_cases hs : (j = 0 ∨ j = 1) ∧ l = 0
  · rcases hs with ⟨hj,rfl⟩
    exact (eq_zero_of_mem_laurentTerm_gt (p1TwoDual_column_mem 3 j x hj)
      (by rcases hj with rfl | rfl <;> norm_num)).trans
      (eq_zero_of_mem_laurentTerm_gt (p1TwoDual_column_mem 3 j y hj)
        (by rcases hj with rfl | rfl <;> norm_num)).symm
  · rw [p1TwoDual_outside _ _ _ x hs, p1TwoDual_outside _ _ _ y hs]

/-- A top residue class with an arbitrary integral coefficient. -/
def p1TwoTopClass (n : ℤ) : laurentTerm ℤ 1 (-2) 1 :=
  ⟨topC (Finsupp.single (topExp 1) n), p1TopRepresentative_mem n⟩

/-- Top residue, reduced modulo two, on the actual degree-two dual total. -/
def p1TwoDualResidue : p1TwoDualTotal.X 2 →ₗ[ℤ] ZMod 2 where
  toFun x := (p1TopResidue (p1TwoDualTop x).1 : ZMod 2)
  map_add' x y := by
    change (p1TopResidue ((p1TwoDualTop x).1 + (p1TwoDualTop y).1) : ZMod 2) = _
    rw [map_add, Int.cast_add]
  map_smul' r x := by
    change (p1TopResidue (r • (p1TwoDualTop x).1) : ZMod 2) = _
    rw [map_smul]
    simp [zsmul_eq_mul]

lemma p1TwoDualResidue_surjective : Function.Surjective p1TwoDualResidue := by
  intro z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨p1TwoDualTopInsert (p1TwoTopClass n), ?_⟩
  change (p1TopResidue (p1TwoDualTop (p1TwoDualTopInsert (p1TwoTopClass n))).1 : ZMod 2) = _
  rw [p1TwoDualTop_insert]
  exact congrArg (fun n : ℤ => (n : ZMod 2)) (p1TopResidue_topC n)

/-- Every boundary has even residue. -/
lemma p1TwoDualResidue_d (x : p1TwoDualTotal.X 1) :
    p1TwoDualResidue ((p1TwoDualTotal.d 1 2).hom x) = 0 := by
  change (p1TopResidue (p1TwoDualTop ((p1TwoDualTotal.d 1 2).hom x)).1 : ZMod 2) = 0
  rw [p1TwoDual_d_top, map_add, map_smul,
    p1TopResidue_d _ (p1TwoDual_column_mem 1 1 x (Or.inr rfl)).1]
  norm_num [zsmul_eq_mul]
  exact Or.inl (by decide)

/-- An even residue has an explicit preimage under the actual total differential. -/
lemma p1TwoDualResidue_kernel (x : p1TwoDualTotal.X 2) (hx : p1TwoDualResidue x = 0) :
    ∃ y : p1TwoDualTotal.X 1, (p1TwoDualTotal.d 1 2).hom y = x := by
  let c := p1TwoDualTop x
  have hc : c.1 ∈ laurentTerm ℤ 1 (-2) 1 := c.2
  have hdiv : (2 : ℤ) ∣ p1TopResidue c.1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hx
  obtain ⟨n, hn⟩ := hdiv
  let u := p1TwoTopClass n
  let v : laurentTerm ℤ 1 (-2) 0 := ⟨hFun ℤ 1 1 c.1, p1TopPrimitive_mem c.1 hc⟩
  refine ⟨p1TwoDualPrev u v, ?_⟩
  apply p1TwoDualTop_injective
  apply Subtype.ext
  rw [p1TwoDual_d_prev]
  change (constSys (Fin 2) ℤ).d (hFun ℤ 1 1 c.1) +
    (2 : ℤ) • topC (Finsupp.single (topExp 1) n) = c.1
  have hscale : (2 : ℤ) • topC (Finsupp.single (topExp 1) n) =
      topC (Finsupp.single (topExp 1) (2 * n)) := by
    change (2 : ℤ) • topCLin ℤ 1 (Finsupp.single (topExp 1) n) = _
    rw [← map_smul, Finsupp.smul_single]
    rfl
  rw [hscale, ← hn]
  exact (p1TopResidue_decomposition c.1 hc).symm

lemma p1TwoDualResidue_exact :
    Function.Exact (p1TwoDualTotal.d 1 2).hom p1TwoDualResidue := by
  intro x
  constructor
  · exact p1TwoDualResidue_kernel x
  · rintro ⟨y, rfl⟩
    exact p1TwoDualResidue_d y

/-- Cokernel data computing H2 of the actual transposed Laurent total. -/
def p1TwoDualH2Cofork : CokernelCofork (p1TwoDualTotal.d 1 2) :=
  CokernelCofork.ofπ (ModuleCat.ofHom p1TwoDualResidue) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact p1TwoDualResidue_d)

def p1TwoDualH2CoforkIsColimit : IsColimit p1TwoDualH2Cofork :=
  ModuleCat.isColimitCokernelCofork (p1TwoDualTotal.d 1 2)
    (ModuleCat.ofHom p1TwoDualResidue) p1TwoDualResidue_exact p1TwoDualResidue_surjective

/-- The actual trace source has H2=Z/2, with no assumed cohomology isomorphism. -/
def p1TwoDualTotalH2Iso : p1TwoDualTotal.homology 2 ≅ ModuleCat.of ℤ (ZMod 2) :=
  p1TwoDualTotal.homologyIsoSc' 1 2 3 (by simp) (by simp) ≪≫
    (ShortComplex.HomologyData.ofIsColimitCokernelCofork (p1TwoDualTotal.sc' 1 2 3)
      (p1TwoDual_degree_three_zero.eq_of_tgt _ _) p1TwoDualH2Cofork
      p1TwoDualH2CoforkIsColimit).left.homologyIso

/-- The checked residue-trace quasi-isomorphism carries the torsion to H2 of D_1
of exactly the actual [O --2--> O] Cech cone used by the augmentation. -/
def p1TwoActualShiftedDualH2Iso :
    (dualCx (twistHomActualCechCone p1TwoTwistMap) 1).homology 2 ≅ ModuleCat.of ℤ (ZMod 2) := by
  haveI := twistHomActualConeTraceMap_quasiIso p1TwoTwistMap (by decide)
  exact (asIso (HomologicalComplex.homologyMap
    (twistHomActualConeTraceMap p1TwoTwistMap (by decide)) 2)).symm ≪≫ p1TwoDualTotalH2Iso

/-- Nonzero torsion survives in the correctly shifted dual degree N+1=2. -/
theorem p1TwoActualShiftedDualH2_torsion :
    ∃ x : (dualCx (twistHomActualCechCone p1TwoTwistMap) 1).homology 2,
      x ≠ 0 ∧ x + x = 0 := by
  let e := p1TwoActualShiftedDualH2Iso.toLinearEquiv
  refine ⟨e.symm 1, ?_, ?_⟩
  · intro h
    exact one_ne_zero (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e h)
  · rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]

end ArithCoh.PNSerre
