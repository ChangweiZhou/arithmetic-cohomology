module

public import RequestProject.PNSerreDuality.S3BColumns
public import RequestProject.PNSerreDuality.S3BCochainRows
public import RequestProject.PNSerreDuality.FiniteCechFiltration
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

/-!
# Cycle correction in the actual S3B augmentation cone

The filtration is by the actual Čech degree.  In cone degree `k` its left
component has total degree `k + 1`, so column `j` has Čech degree `k + 1 - j`;
the right component has Čech degree `k`.  The last filtration step vanishes
because the standard cover has `N + 1` members.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration

namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation] (hN : 0 < N)

/-- The concrete decreasing Čech-degree filtration of the genuine augmentation cone. -/
def s3bConeCechLevel (p : ℕ) (k : ℤ) :
    Submodule R ((s3bAugmentationCone R N F hN).X k) where
  carrier := {z | (∀ (j : ℤ) (l : ℕ), k + 1 - j < p →
      (s3bConeLeft R N F hN k z).1 j l = 0) ∧
    (k < p → s3bConeRight R N F hN k z = 0)}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {x y} hx hy := by
    constructor
    · intro j l hj
      simp only [map_add, Submodule.coe_add, Pi.add_apply, hx.1 j l hj,
        hy.1 j l hj, add_zero]
    · intro hk
      rw [map_add, hx.2 hk, hy.2 hk, add_zero]
  smul_mem' r x hx := by
    constructor
    · intro j l hj
      simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, hx.1 j l hj, smul_zero]
    · intro hk
      rw [map_smul, hx.2 hk, smul_zero]

lemma s3bConeCechLevel_zero (k : ℤ) : s3bConeCechLevel R N F hN 0 k = ⊤ := by
  apply top_unique
  intro z _
  constructor
  · intro j l hj
    let x := s3bConeLeft R N F hN k z
    by_cases hl : allSlots (s3bPolyData R N F hN) j l
    · exact eq_zero_of_mem_laurentTerm_neg ((x.2 j l).1 hl) (by omega)
    · exact (x.2 j l).2 hl
  · intro hk
    exact (ModuleCat.subsingleton_of_isZero
      (s3bResolvedCech_isZero R N F k (Or.inl (by omega)))).elim _ _

lemma s3bConeCechLevel_last (k : ℤ) :
    s3bConeCechLevel R N F hN (N + 1) k = ⊥ := by
  apply bot_unique
  intro z hz
  rw [Submodule.mem_bot]
  apply s3bCone_ext R N F hN k
  · rw [map_zero]
    apply Subtype.ext
    funext j l
    change (s3bConeLeft R N F hN k z).1 j l = 0
    by_cases hj : k + 1 - j < (N + 1 : ℕ)
    · exact hz.1 j l hj
    · let x := s3bConeLeft R N F hN k z
      by_cases hl : allSlots (s3bPolyData R N F hN) j l
      · exact eq_zero_of_mem_laurentTerm_gt ((x.2 j l).1 hl) (by omega)
      · exact (x.2 j l).2 hl
  · rw [map_zero]
    by_cases hk : k < (N + 1 : ℕ)
    · exact hz.2 hk
    · exact (ModuleCat.subsingleton_of_isZero
        (s3bResolvedCech_isZero R N F k (Or.inr (by omega)))).elim _ _

lemma s3bConeCechLevel_anti {p q : ℕ} (hpq : p ≤ q) (k : ℤ) :
    s3bConeCechLevel R N F hN q k ≤ s3bConeCechLevel R N F hN p k := by
  intro z hz
  exact ⟨fun j l hj => hz.1 j l (by omega), fun hk => hz.2 (by omega)⟩

/-- The two coordinate equations of an actual cone cycle, with the cone signs explicit. -/
lemma s3bCone_cycle_coordinates (k : ℤ) (z : (s3bAugmentationCone R N F hN).X k)
    (hz : ((s3bAugmentationCone R N F hN).d k (k + 1)).hom z = 0) :
    ((s3bTotalCech R N F hN).d (k + 1) (k + 1 + 1)).hom
        (s3bConeLeft R N F hN k z) = 0 ∧
      ((s3bAugmentation R N F hN).f (k + 1)).hom (s3bConeLeft R N F hN k z) +
        ((sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N)).d k (k + 1)).hom
          (s3bConeRight R N F hN k z) = 0 := by
  constructor
  · have h := congrArg (s3bConeLeft R N F hN (k + 1)) hz
    rw [s3bConeLeft_d, map_zero, neg_eq_zero] at h
    exact h
  · have h := congrArg (s3bConeRight R N F hN (k + 1)) hz
    rwa [s3bConeRight_d, map_zero] at h

/-- Positive columns of the actual S3B total are zero. -/
lemma s3bTotal_column_pos (k : ℤ) (x : (s3bTotalCech R N F hN).X k)
    (j : ℤ) (hj : 0 < j) (l : ℕ) : x.1 j l = 0 := by
  apply (x.2 j l).2
  change ¬ l < s3bRank R N F j
  rw [s3bRank, if_neg (by omega)]
  omega

/-- Equality of the actual cochains in one column implies equality of every Laurent slot
in that column, including the slots outside its rank. -/
lemma s3bColumnActual_eq_slots (m q : ℕ) (k : ℤ) (hk : k + m = q)
    (x y : (s3bTotalCech R N F hN).X k)
    (hxy : s3bColumnActual R N F hN m q k hk x =
      s3bColumnActual R N F hN m q k hk y) (l : ℕ) :
    x.1 (-(m : ℤ)) l = y.1 (-(m : ℤ)) l := by
  by_cases hl : l < (resolutionPresentation R N F m).rank
  · have h := congrArg
      (twistSumCechLaurentEquiv (R := R) (N := N)
        (fun _ : Fin (resolutionPresentation R N F m).rank =>
          -((resolutionPresentation R N F m).degree : ℤ)) q) hxy
    rw [s3bColumnActual_laurent, s3bColumnActual_laurent] at h
    exact congrArg Subtype.val (congrFun h ⟨l, hl⟩)
  · have hl' : ¬ allSlots (s3bPolyData R N F hN) (-(m : ℤ)) l := by
      change ¬ l < s3bRank R N F (-(m : ℤ))
      rwa [s3bRank_nat R N F m rfl]
    rw [(x.2 _ l).2 hl', (y.2 _ l).2 hl']

/-- Above the current filtration index the actual cone has no associated-graded term. -/
lemma s3bConeCechLevel_of_degree_gt (p : ℕ) (k : ℤ) (hk : (p : ℤ) < k)
    (z : (s3bAugmentationCone R N F hN).X k) :
    z ∈ s3bConeCechLevel R N F hN (p + 1) k := by
  constructor
  · intro j l hj
    exact s3bTotal_column_pos R N F hN (k + 1) _ j (by omega) l
  · intro h
    omega

/-- The degree-`p` left component of a filtered cone cycle is a boundary in the
actual affine section row. -/
lemma s3bCone_cycle_row_boundary (m p : ℕ) (k : ℤ)
    (hk : k + 1 + m = p) (z : (s3bAugmentationCone R N F hN).X k)
    (hlevel : z ∈ s3bConeCechLevel R N F hN p k)
    (hcycle : ((s3bAugmentationCone R N F hN).d k (k + 1)).hom z = 0) :
    ∃ a : actualModuleCochains (resolutionTerm R N F (m + 1)) p,
      moduleCechLinearMap (s3bTwistDifferential R N F m) p a =
        s3bColumnActual R N F hN m p (k + 1) hk (s3bConeLeft R N F hN k z) := by
  obtain ⟨hleft, hright⟩ := s3bCone_cycle_coordinates R N F hN k z hcycle
  cases m with
  | zero =>
      apply s3bPresentation_cochains_exact R N F 0 p
      have hr : s3bConeRight R N F hN k z = 0 := hlevel.2 (by omega)
      rw [hr, map_zero, add_zero] at hright
      have hc := congrArg (s3bResolvedCoordinates R N F p (k + 1) (by omega)) hright
      rw [s3bAugmentation_f_coordinates, map_zero] at hc
      exact hc
  | succ m =>
      apply s3bDifferential_cochains_exact R N F m p
      apply s3bDifferential_column_eq_zero R N F hN m p (k + 1) (by omega)
      · exact hleft
      · intro l
        exact hlevel.1 (-(m : ℤ)) l (by omega)

/-- Actual one-step correction when the degree-`p` piece lies in a resolution column. -/
lemma s3bCone_cycle_correct_below (p : ℕ) (k : ℤ) (hk : k < (p : ℤ))
    (z : (s3bAugmentationCone R N F hN).X k)
    (hlevel : z ∈ s3bConeCechLevel R N F hN p k)
    (hcycle : ((s3bAugmentationCone R N F hN).d k (k + 1)).hom z = 0) :
    ∃ y : (s3bAugmentationCone R N F hN).X (k - 1),
      z - ((s3bAugmentationCone R N F hN).d (k - 1) k).hom y ∈
        s3bConeCechLevel R N F hN (p + 1) k := by
  let m := ((p : ℤ) - k - 1).toNat
  have hm : k + 1 + m = p := by dsimp [m]; omega
  obtain ⟨a, ha⟩ := s3bCone_cycle_row_boundary R N F hN m p k hm z hlevel hcycle
  let w := s3bColumnInsert R N F hN (m + 1) p k (by omega) a
  let y := s3bConeInl R N F hN k (-w)
  have hyl : s3bConeLeft R N F hN k
      (((s3bAugmentationCone R N F hN).d (k - 1) k).hom y) =
        ((s3bTotalCech R N F hN).d k (k + 1)).hom w := by
    calc
      _ = -((s3bTotalCech R N F hN).d k (k + 1)).hom (-w) :=
        s3bConeLeft_d_inl R N F hN k (-w)
      _ = _ := by rw [map_neg, neg_neg]
  have hyr : s3bConeRight R N F hN k
      (((s3bAugmentationCone R N F hN).d (k - 1) k).hom y) = 0 := by
    dsimp [y]
    rw [s3bConeRight_d_inl, map_neg, neg_eq_zero]
    apply s3bAugmentation_f_eq_zero_of_column_zero R N F hN k w
    intro l
    exact s3bColumnInsert_other R N F hN (m + 1) p k (by omega) a (by omega) l
  have hsame : s3bColumnActual R N F hN m p (k + 1) hm
      (((s3bTotalCech R N F hN).d k (k + 1)).hom w) =
        s3bColumnActual R N F hN m p (k + 1) hm (s3bConeLeft R N F hN k z) := by
    exact (s3bColumnInsert_horizontal R N F hN m p k (by omega) a).trans ha
  refine ⟨y, ?_⟩
  constructor
  · intro j l hj
    rw [map_sub, hyl]
    change (s3bConeLeft R N F hN k z).1 j l -
      (((s3bTotalCech R N F hN).d k (k + 1)).hom w).1 j l = 0
    apply sub_eq_zero.mpr
    by_cases hlt : k + 1 - j < (p : ℤ)
    · rw [hlevel.1 j l hlt]
      exact (s3bColumnInsert_d_below R N F hN (m + 1) p k (by omega) a j l hlt).symm
    · have hjm : j = -(m : ℤ) := by omega
      subst j
      exact (s3bColumnActual_eq_slots R N F hN m p (k + 1) hm _ _ hsame l).symm
  · intro _
    rw [map_sub, hlevel.2 hk, hyr, sub_self]

/-- At Čech degree `p`, surjectivity of the actual presentation corrects the
resolved-sheaf component. -/
lemma s3bCone_cycle_correct_at (p : ℕ)
    (z : (s3bAugmentationCone R N F hN).X (p : ℤ)) :
    ∃ y : (s3bAugmentationCone R N F hN).X ((p : ℤ) - 1),
      z - ((s3bAugmentationCone R N F hN).d ((p : ℤ) - 1) p).hom y ∈
        s3bConeCechLevel R N F hN (p + 1) p := by
  obtain ⟨a, ha⟩ := s3bPresentation_cochains_surjective R N F 0 p
    (s3bResolvedCoordinates R N F p p rfl (s3bConeRight R N F hN p z))
  let w := s3bColumnInsert R N F hN 0 p p (by omega) a
  let y := s3bConeInl R N F hN p w
  have haug : ((s3bAugmentation R N F hN).f p).hom w = s3bConeRight R N F hN p z := by
    apply (s3bResolvedCoordinates R N F p p rfl).injective
    rw [s3bAugmentation_f_coordinates]
    dsimp [w]
    rw [s3bColumnActual_insert]
    exact ha
  refine ⟨y, ?_⟩
  constructor
  · intro j l hj
    exact s3bTotal_column_pos R N F hN ((p : ℤ) + 1) _ j (by omega) l
  · intro _
    rw [map_sub]
    change s3bConeRight R N F hN p z - s3bConeRight R N F hN p
      (((s3bAugmentationCone R N F hN).d ((p : ℤ) - 1) p).hom
        (s3bConeInl R N F hN p w)) = 0
    rw [s3bConeRight_d_inl, haug, sub_self]

/-- One step of the finite Čech filtration on the actual augmentation cone.
The correction is built from the genuine affine row lifts, and uses the
negative cone sign on the total-complex component. -/
theorem s3bCone_cycle_correction (p : ℕ) (k : ℤ)
    (z : (s3bAugmentationCone R N F hN).X k)
    (hlevel : z ∈ s3bConeCechLevel R N F hN p k)
    (hcycle : ((s3bAugmentationCone R N F hN).d k (k + 1)).hom z = 0) :
    ∃ y : (s3bAugmentationCone R N F hN).X (k - 1),
      z - ((s3bAugmentationCone R N F hN).d (k - 1) k).hom y ∈
        s3bConeCechLevel R N F hN (p + 1) k := by
  rcases lt_trichotomy k (p : ℤ) with hk | hk | hk
  · exact s3bCone_cycle_correct_below R N F hN p k hk z hlevel hcycle
  · subst k
    exact s3bCone_cycle_correct_at R N F hN p z
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact s3bConeCechLevel_of_degree_gt R N F hN p k hk z

/-- The actual S3B augmentation cone is acyclic, by finite induction through its
concrete Čech filtration. -/
theorem s3bAugmentationCone_acyclic : (s3bAugmentationCone R N F hN).Acyclic := by
  apply acyclic_of_finite_cech_filtration (s3bAugmentationCone R N F hN) N
    (s3bConeCechLevel R N F hN)
  · exact s3bConeCechLevel_zero R N F hN
  · exact s3bConeCechLevel_last R N F hN
  · intro p _ k z hz hcycle
    exact s3bCone_cycle_correction R N F hN p k z hz hcycle

/-- The genuine, untruncated S3B augmentation to the resolved sheaf's Čech
complex is a quasi-isomorphism. -/
theorem s3bAugmentation_quasiIso : QuasiIso (s3bAugmentation R N F hN) := by
  apply (HomologicalComplex.mem_quasiIso_iff _).1
  apply (HomotopyCategory.quotient_map_mem_quasiIso_iff _).1
  rw [HomotopyCategory.quasiIso_eq_subcategoryAcyclic_W]
  apply CategoryTheory.ObjectProperty.trW.mk _
    (HomotopyCategory.mappingCone_triangleh_distinguished (s3bAugmentation R N F hN))
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).2
    (s3bAugmentationCone_acyclic R N F hN)

end ArithCoh.PNSerre
