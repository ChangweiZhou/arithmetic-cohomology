import FaltingsRRPointOriginalData29
import RequestProject.PNSerreDuality.LaurentTotalLocal
import RequestProject.PNSerreDuality.LaurentRetraction
import Mathlib.RingTheory.Localization.Away.Basic

/-! SOURCE ONLY / UNCOMPILED. The SAME homogeneous point Koszul total,
its original containing-chart augmentation, and the actual Laurent trace.
Negative columns are removed using the existing Laurent contracting homotopy.
No arbitrary-cycle evaluation is inferred from the unit alone; the proof
retains the total boundary and proves that the original augmentation kills it.
-/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.PNCoh ArithCoh.PNSerre
open ArithCoh.Archimedean ArithCoh.Laurent ArithCoh.CechSys
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Faltings.RiemannRochConstruction
open ArithCoh.Faltings.RRIndexedPointLaurent
open scoped Classical BigOperators
local macro "pointTotalData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointOriginalData29
    (`ArithCoh.Faltings.RRPointOriginalApplication ++ n.getId.eraseMacroScopes))
local macro "pointTotalCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRPointHomogeneousComparison
    (`ArithCoh.Faltings.RRPointComparison ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RRPointOriginalApplication
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  [IsIntegral E.D] (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
attribute [local instance] coordinateAlgebra
local instance : Field (primeHorizontalGenericField C₀ E) := primeHorizontalGenericField_field C₀ E
local instance : FiniteDimensional K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_finite C₀ E
local instance : Algebra.IsSeparable K (primeHorizontalGenericField C₀ E) :=
  primeHorizontalGenericField_separable C₀ E
local notation "J" => (letI : Algebra K ℂ := σ.toAlgebra
  primeHorizontalPointIndex K (primeHorizontalGenericField C₀ E))
variable (k : ((letI : Algebra K ℂ := σ.toAlgebra
      primeHorizontalPointIndex K (primeHorizontalGenericField (C.toProjectiveFlatRelativeCurve) E))))
local notation "N" => C.dimension
local notation "P" => (pointTotalData% originalPointEquationPolyData) C E σ k
local notation "i₀" => (pointTotalData% originalPointChart) C E σ k
local notation "a₀" => (pointTotalData% originalPointCoordinates) C E σ k
local notation "T" => totT ℂ N P (allSlots P) (allSlots_ok P)
local notation "G" => totG ℂ N P (allSlots P) (allSlots_ok P)
local notation "y" => (pointTotalData% originalPointLaurentTerm) C E σ k
local notation "dC" => (constSys (Fin (N+1)) ℂ).d

private theorem originalPointTotal_rank_zero :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (P).rank 0 = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h : ∀ n : ℕ,
      @Fintype.card ((pointTotalCoordinates% PointIndex) n 0)
        ((pointTotalCoordinates% pointIndexFintype) n 0) = 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  simpa only [pointTotalData% originalPointEquationPolyData, if_pos le_rfl,
    neg_zero, Int.toNat_zero, pointTotalData% originalPointEquationRank] using h N

/-- The literal global unit in K_0=O, in the original Laurent coordinates. -/
def originalPointTotalUnit :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (T).X 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨fun j l => if j = 0 ∧ l = 0 then
    constC (Finsupp.single 0 (1 : ℂ)) else 0, ?_⟩
  intro j l
  constructor
  · intro hl
    by_cases h : j = 0 ∧ l = 0
    · rcases h with ⟨rfl,rfl⟩
      rw [if_pos ⟨rfl,rfl⟩]
      apply H0sub_le_laurentTerm
      apply constC_mem_H0sub
      intro α hα
      have hα0 : α = 0 := Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
      subst α
      simp [mem_polyFin]
    · rw [if_neg h]; exact zero_mem _
  · intro hl
    rw [if_neg]
    rintro ⟨rfl,rfl⟩
    exact hl (by simp [allSlots,originalPointTotal_rank_zero C E σ k])

private theorem originalPointTotalUnit_closed :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (T).D 0 (originalPointTotalUnit C E σ k).val = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  funext j l
  change totD P (allSlots P) (fun j => j.negOnePow) 1 _ j l = 0
  rw [totD_apply]
  split_ifs with hl
  · by_cases hj : j = 0
    · subst j
      have hl0 : l = 0 := by
        have hlt : l < (P).rank 0 := hl
        rw [originalPointTotal_rank_zero C E σ k] at hlt
        omega
      subst l
      simp [originalPointTotalUnit, d_constC, mulCochain_zero]
    · have hj1 : j - 1 ≠ 0 := by
        intro he
        have : j = 1 := by omega
        subst j
        simp [allSlots,pointTotalData% originalPointEquationPolyData] at hl
      simp [originalPointTotalUnit,hj,hj1,mulCochain_zero]
  · rfl

/-- The accepted Laurent homotopy is exact on EACH actual negative twist
O(-m), 1≤m≤N, including its top Čech degree. -/
private theorem originalPointTotal_negative_column
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ N)
    (c : (constSys (Fin (N+1)) ℂ).Cochain)
    (hc : c ∈ laurentTerm ℂ N (-(m : ℤ)) (m : ℤ)) (hdc : dC c = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    homotopy c ∈ laurentTerm ℂ N (-(m : ℤ)) ((m : ℤ)-1) ∧
      dC (homotopy c) = c := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨?_, d_homotopy c hdc ?_⟩
  · refine ⟨homotopy_adm hc.1, ?_⟩
    have hconc : (constSys (Fin (N+1)) ℂ).Conc (m+1) c := by
      intro I hI
      exact hc.2 I (by intro h; exact hI (by exact_mod_cast h.2))
    intro I hI
    exact homotopy_conc hconc I (by intro h; apply hI; constructor <;> omega)
  · intro I α hα
    by_contra hne
    have hs := (hc.1 I α (Finsupp.mem_support_iff.mpr hne)).1
    have hneg : ∀ v, α v ≤ -1 := by
      intro v
      have : α v < 0 := mem_neg.mp (by
        rw [(neg_eq_univ_iff α).mpr hα]
        exact mem_univ v)
      omega
    have hh := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset (Fin (N+1)))) => hneg v)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hh
    omega

/-- Remove exactly the lowest remaining original Koszul column. The
sign is the actual primal vertical sign, not a changed total convention. -/
private theorem originalPointTotal_remove_column (m : ℕ) (hmN : m+1 ≤ N)
    (z : (T).X 0) (hz : (T).D 0 z.val = 0)
    (hlow : ∀ j l, j < -((m+1 : ℕ) : ℤ) → z.val j l = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ b : (T).X (-1),
      ∀ j l, j < -(m : ℤ) → (z.val - (T).D (-1) b.val) j l = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let j₀ : ℤ := -((m+1 : ℕ) : ℤ)
  have hc (l : ℕ) (hl : allSlots P j₀ l) :
      z.val j₀ l ∈ laurentTerm ℂ N j₀ (-j₀) := by
    simpa only [pointTotalData% originalPointEquationPolyData,zero_sub] using (z.property j₀ l).1 hl
  have hd (l : ℕ) (hl : allSlots P j₀ l) : dC (z.val j₀ l) = 0 := by
    have h := congrFun (congrFun hz j₀) l
    change totD P (allSlots P) (fun j => j.negOnePow) 1 z.val j₀ l = 0 at h
    rw [totD_apply,if_pos hl] at h
    simp only [hlow (j₀-1) _ (by dsimp [j₀]; omega),mulCochain_zero,
      Finset.sum_const_zero,smul_zero,add_zero] at h
    have hh := congrArg (fun t => (j₀.negOnePow : ℤ) • t) h
    simpa only [smul_smul,negOnePow_mul_self_zsmul,smul_zero] using hh
  let bval : Amb ℂ N := fun j l => if j = j₀ then
    (j₀.negOnePow : ℤ) • homotopy (z.val j₀ l) else 0
  have hb : bval ∈ (T).X (-1) := by
    intro j l
    constructor
    · intro hl
      by_cases hj : j = j₀
      · subst j
        rw [show bval j₀ l = (j₀.negOnePow : ℤ) • homotopy (z.val j₀ l) from if_pos rfl]
        apply zsmul_mem
        change homotopy (z.val j₀ l) ∈ laurentTerm ℂ N j₀ (-1-j₀)
        rw [show -1-j₀ = ((m+1 : ℕ) : ℤ)-1 by dsimp [j₀]; omega]
        exact (originalPointTotal_negative_column C (m+1) (by omega) hmN
          (z.val j₀ l) (hc l hl) (hd l hl)).1
      · change (if j = j₀ then _ else 0) ∈ _
        rw [if_neg hj]; exact zero_mem _
    · intro hl
      by_cases hj : j = j₀
      · subst j
        simp only [bval,if_pos rfl,(z.property j₀ l).2 hl,homotopy_zero,smul_zero]
      · exact if_neg hj
  refine ⟨⟨bval,hb⟩, ?_⟩
  intro j l hj
  by_cases he : j = j₀
  · subst j
    change z.val j₀ l - totD P (allSlots P) (fun j => j.negOnePow) 1 bval j₀ l = 0
    rw [totD_apply]
    by_cases hl : allSlots P j₀ l
    · rw [if_pos hl]
      have hc' := (originalPointTotal_negative_column C (m+1) (by omega) hmN
        (z.val j₀ l) (hc l hl) (hd l hl)).2
      simp only [bval,if_pos rfl,if_neg (show j₀-1 ≠ j₀ by omega),
        mulCochain_zero,Finset.sum_const_zero,smul_zero,add_zero,map_zsmul,
        smul_smul,negOnePow_mul_self_zsmul,hc',sub_self]
    · rw [if_neg hl,(z.property j₀ l).2 hl,sub_self]
  · have hj' : j < j₀ := by dsimp [j₀] at *; omega
    change z.val j l - totD P (allSlots P) (fun j => j.negOnePow) 1 bval j l = 0
    rw [hlow j l hj',totD_apply]
    split_ifs <;> simp [bval,he,show j-1 ≠ j₀ by omega,mulCochain_zero]

/-- Every degree-zero cycle has its actual negative columns removed by an
explicit finite sum of Laurent boundaries. No cohomology-rank argument. -/
private theorem originalPointTotal_remove_negative (z : (T).X 0) (hz : (T).D 0 z.val = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ b : (T).X (-1), ∀ j l, j < 0 → (z.val - (T).D (-1) b.val) j l = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have step : ∀ m : ℕ, m ≤ N → ∀ x : (T).X 0, (T).D 0 x.val = 0 →
      (∀ j l, j < -(m : ℤ) → x.val j l = 0) →
      ∃ b : (T).X (-1), ∀ j l, j < 0 → (x.val - (T).D (-1) b.val) j l = 0 := by
    intro m
    induction m with
    | zero =>
      intro hm x hx hlow
      refine ⟨0, ?_⟩
      simpa only [map_zero,sub_zero,Int.natCast_zero,neg_zero] using hlow
    | succ m ih =>
      intro hm x hx hlow
      obtain ⟨b,hb⟩ := originalPointTotal_remove_column C E σ k m hm x hx hlow
      let x' : (T).X 0 := ⟨x.val - (T).D (-1) b.val,
        sub_mem x.property (by simpa using (T).D_mem (-1) b.val b.property)⟩
      have hx' : (T).D 0 x'.val = 0 := by
        change (T).D 0 (x.val-(T).D (-1) b.val)=0
        rw [map_sub,hx,show (T).D 0 ((T).D (-1) b.val)=0 from by
          simpa using (T).D_D (-1) b.val b.property,sub_self]
      obtain ⟨c,hc⟩ := ih (by omega) x' hx' hb
      refine ⟨b+c, ?_⟩
      intro j l hj
      have h := hc j l hj
      change ((x.val-(T).D (-1) b.val)-(T).D (-1) c.val) j l=0 at h
      simpa only [Submodule.coe_add,map_add,sub_add_eq_sub_sub] using h
  apply step N le_rfl z hz
  intro j l hj
  exact totTerm_eq_zero_of_outside P z.property j l (by simp only [mem_Icc]; omega)

/-- The remaining zero column is a literal constant global unit. -/
private theorem originalPointTotal_cycle_normal_form (z : (T).X 0) (hz : (T).D 0 z.val = 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∃ (c : ℂ) (b : (T).X (-1)),
      z.val = c • (originalPointTotalUnit C E σ k).val + (T).D (-1) b.val := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨b,hb⟩ := originalPointTotal_remove_negative C E σ k z hz
  let u : (T).X 0 := ⟨z.val-(T).D (-1) b.val,
    sub_mem z.property (by simpa using (T).D_mem (-1) b.val b.property)⟩
  have hu : (T).D 0 u.val=0 := by
    change (T).D 0 (z.val-(T).D (-1) b.val)=0
    rw [map_sub,hz,show (T).D 0 ((T).D (-1) b.val)=0 from by
      simpa using (T).D_D (-1) b.val b.property,sub_self]
  have hslot : allSlots P 0 0 := by simp [allSlots,originalPointTotal_rank_zero C E σ k]
  have hq : u.val 0 0 ∈ laurentTerm ℂ N 0 0 := by
    simpa only [pointTotalData% originalPointEquationPolyData,sub_zero] using
      (u.property 0 0).1 hslot
  have hdq : dC (u.val 0 0)=0 := by
    have h := congrFun (congrFun hu 0) 0
    change totD P (allSlots P) (fun j => j.negOnePow) 1 u.val 0 0=0 at h
    rw [totD_apply,if_pos hslot] at h
    simpa only [Int.negOnePow_zero,Units.val_one,one_smul,zero_sub,
      hb (-1) _ (by omega),mulCochain_zero,Finset.sum_const_zero,add_zero] using h
  have hconst : u.val 0 0 = constC (homotopy (u.val 0 0) ∅) := by
    have h := retraction_identity C.dimension_pos hq
    have hh0 : hFun ℂ N 0 = 0 := if_neg (by omega)
    have hp0 : projFun ℂ N 0 = proj0 ℂ N := if_pos rfl
    rw [hdq,map_zero,hh0,LinearMap.zero_apply,map_zero,hp0,
      zero_add,zero_add,proj0_apply] at h
    exact h
  let c : ℂ := homotopy (u.val 0 0) ∅ 0
  have hp : homotopy (u.val 0 0) ∅ = Finsupp.single 0 c := by
    ext α
    by_cases hα : α=0
    · subst α; simp [c]
    · rw [Finsupp.single_eq_of_ne hα]
      by_contra hne
      obtain ⟨hs,hneg⟩ := homotopy_adm hq.1 ∅ α (Finsupp.mem_support_iff.mpr hne)
      have hnonneg (v : Fin (N+1)) : 0≤α v := by
        by_contra hv
        exact Finset.notMem_empty v (hneg (mem_neg.mpr (by omega)))
      have hzero : α=0 := by
        funext v
        have hv := Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset (Fin (N+1)))) =>
          hnonneg j) (Finset.mem_univ v)
        simpa only [Pi.zero_apply] using le_antisymm (hs ▸ hv) (hnonneg v)
      exact hα hzero
  have he : u.val=c • (originalPointTotalUnit C E σ k).val := by
    funext j l
    by_cases hj : j=0
    · subst j
      by_cases hl : l=0
      · subst l
        rw [hconst,hp]
        change constC (Finsupp.single 0 c)=c • constC (Finsupp.single 0 (1:ℂ))
        rw [← constCLin_apply,← constCLin_apply,← map_smul,Finsupp.smul_single]
        simp
      · have hnot : ¬allSlots P 0 l := by
          simp only [allSlots,originalPointTotal_rank_zero C E σ k]
          omega
        simp only [(u.property 0 l).2 hnot,originalPointTotalUnit,hl,and_false,
          if_false,Pi.smul_apply,smul_zero]
    · have hzero : u.val j l=0 := by
        by_cases hneg : j<0
        · exact hb j l hneg
        · exact totTerm_eq_zero_of_outside P u.property j l
            (by simp only [mem_Icc]; omega)
      simp only [hzero,originalPointTotalUnit,hj,false_and,if_false,Pi.smul_apply,smul_zero]
  refine ⟨c,b,?_⟩
  exact sub_eq_iff_eq_add.mp he

/-- The actual closed Laurent representative kills actual total boundaries. -/
private theorem originalPointTotal_pairing_boundary (b : (T).X (-1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing P (N : ℤ) (y).val ((T).D (-1) b.val)=0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := localTotPairing_chain P (allSlots_ok P) (N : ℤ) (y).val b.val
    (y).property (by simpa using b.property)
  rw [(pointTotalData% originalPointLaurentTerm_closed) C E σ k] at h
  simpa only [map_zero,LinearMap.zero_apply,sub_self,Int.negOnePow_zero,
    Units.val_one,one_smul,show (N:ℤ)-(N+1) = -1 by omega] using h.symm

private theorem originalPointTotal_pairing_unit :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing P (N : ℤ) (y).val (originalPointTotalUnit C E σ k).val = 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [localTotPairing,totPairing_apply]
  rw [Finset.sum_eq_single 0]
  · rw [originalPointTotal_rank_zero C E σ k]
    simp only [Finset.range_one,Finset.sum_singleton,sub_self,sub_zero,Int.toNat_zero,
      originalPointTotalUnit,if_pos ⟨rfl,rfl⟩,neg_zero]
    have hb : (pointTotalData% originalPointRecursiveBasis) ℂ N 0
        ((pointTotalData% originalPointEquationIndex) C 0
          ⟨0,by simpa only [pointTotalData% originalPointEquationPolyData,if_pos le_rfl,
            neg_zero,Int.toNat_zero] using
              (show 0<(P).rank 0 by rw [originalPointTotal_rank_zero C E σ k]; omega)⟩) =
        (equationZeroEquiv ℂ N).symm 1 := by
      apply (equationZeroEquiv ℂ N).injective
      rw [(pointTotalData% originalPointRecursiveBasis_zero),LinearEquiv.apply_symm_apply]
    have hy0 : (y).val 0 0 Finset.univ=Finsupp.single (topExp N) 1 := by
      change (pointTotalData% originalPointLaurentAmb) C E σ k 0 0 Finset.univ = _
      rw [pointTotalData% originalPointLaurentAmb,dif_pos]
      · rw [hb]
        exact pointLaurentComponent_zero_univ i₀ a₀
      · constructor
        · omega
        · simpa only [pointTotalData% originalPointEquationPolyData,if_pos le_rfl,
            neg_zero,Int.toNat_zero] using
              (show 0<(P).rank 0 by rw [originalPointTotal_rank_zero C E σ k]; omega)
    have hpre : pre N 0 = {0} := by ext v; simp [pre,Fin.ext_iff]
    have hsuf : suf N 0 = Finset.univ := by ext v; simp [suf]
    rw [laurentPairing,hpre,hsuf,constC_singleton,hy0]
    simp [laurentTrace,AddMonoidAlgebra.single_mul_single]
  · intro j hj hj0
    apply Finset.sum_eq_zero
    intro l hl
    simp only [originalPointTotalUnit,hj0,false_and,if_false,laurentPairing_zero_left]
  · intro h
    exact False.elim (h (by simp))

/-! The augmentation below is fixed independently of the Laurent trace.
Only Xi₀ is inverted. The original point sends Xi₀ to 1, so no coordinate
which vanishes at the point is ever inverted or evaluated illegally. -/
private def originalPointTotalHomogeneousEvaluation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    MvPolynomial (Fin (N+1)) ℂ →+* ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  MvPolynomial.eval₂Hom (RingHom.id ℂ)
    ((pointTotalData% originalPointHomogeneousCoordinates) C E σ k)

private def originalPointTotalChartLocalizationEvaluation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Localization.Away (Xprod ℂ N ({i₀} : Finset (Fin (N+1)))) →+* ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  IsLocalization.Away.lift (Xprod ℂ N ({i₀} : Finset (Fin (N+1))))
    (g := originalPointTotalHomogeneousEvaluation C E σ k) (by
      simp [originalPointTotalHomogeneousEvaluation,Xprod,
        pointTotalData% originalPointHomogeneousCoordinates])

private def originalPointTotalLaurentRangeEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    Localization.Away (Xprod ℂ N ({i₀} : Finset (Fin (N+1)))) ≃+*
      (ell (R := ℂ) ({i₀} : Finset (Fin (N+1)))).range :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  RingEquiv.ofBijective (ell (R := ℂ) ({i₀} : Finset (Fin (N+1)))).rangeRestrict
    ⟨fun x z h => ell_injective _ (congrArg Subtype.val h),
      RingHom.rangeRestrict_surjective _⟩

private def originalPointTotalLaurentEvaluation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ell (R := ℂ) ({i₀} : Finset (Fin (N+1)))).range →+* ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (originalPointTotalChartLocalizationEvaluation C E σ k).comp
    (originalPointTotalLaurentRangeEquiv C E σ k).symm.toRingHom

private theorem originalPointTotalLaurentEvaluation_ell
    (t : Localization.Away (Xprod ℂ N ({i₀} : Finset (Fin (N+1))))) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointTotalLaurentEvaluation C E σ k
      ⟨ell ({i₀} : Finset (Fin (N+1))) t,⟨t,rfl⟩⟩ =
      originalPointTotalChartLocalizationEvaluation C E σ k t := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change originalPointTotalChartLocalizationEvaluation C E σ k
    ((originalPointTotalLaurentRangeEquiv C E σ k).symm
      ((originalPointTotalLaurentRangeEquiv C E σ k) t)) = _
  rw [RingEquiv.symm_apply_apply]

private theorem originalPointTotalLaurentEvaluation_polynomial
    (f : MvPolynomial (Fin (N+1)) ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointTotalLaurentEvaluation C E σ k
      ⟨polyToL ℂ N f,⟨algebraMap _ _ f,ell_algebraMap _ f⟩⟩ =
      originalPointTotalHomogeneousEvaluation C E σ k f := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := originalPointTotalLaurentEvaluation_ell C E σ k (algebraMap _ _ f)
  simpa only [ell_algebraMap,originalPointTotalChartLocalizationEvaluation,
    IsLocalization.Away.lift_eq] using h

private theorem originalPointTotalLaurent_mem_range {n : ℤ}
    (f : L (Fin (N+1)) ℂ) (hf : Adm n ({i₀} : Finset (Fin (N+1))) f) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    toLaurentAlg f ∈ (ell (R := ℂ) ({i₀} : Finset (Fin (N+1)))).range := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨t,ht,he⟩ := exists_ell_of_adm (Finset.singleton_nonempty i₀) f hf
  exact ⟨t,he⟩

/-- The actual degree-zero point augmentation on the total. Its only
component is K_0=O on the ORIGINAL containing chart. -/
def originalPointTotalAugmentation : (T).X 0 →+ ℂ where
  toFun z := originalPointTotalLaurentEvaluation C E σ k
    ⟨toLaurentAlg (z.val 0 0 {i₀}),
      originalPointTotalLaurent_mem_range C E σ k _
        (((z.property 0 0).1 (by
          simp [allSlots,originalPointTotal_rank_zero C E σ k])).1 {i₀})⟩
  map_zero' := by change originalPointTotalLaurentEvaluation C E σ k 0=0; exact map_zero _
  map_add' z z' := by
    change originalPointTotalLaurentEvaluation C E σ k (_+_) = _+_
    exact map_add _ _ _

/-- Literal readback to the existing AFFINE equation augmentation. This is
why the chart functional above is the point augmentation, not trace-defined. -/
private def originalPointAffineQuotientEvaluation :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (pointTotalData% originalPointAffineQuotient) C E σ k →+* ℂ :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  Ideal.Quotient.lift ((pointTotalData% originalPointAffineIdeal) C E σ k)
    (MvPolynomial.aeval a₀).toRingHom (by
      apply Ideal.span_le.mpr
      rintro _ ⟨r,rfl⟩
      change (MvPolynomial.aeval a₀)
        ((pointTotalData% originalPointAffineEquations) C E σ k r)=0
      rw [(pointTotalData% originalPointAffineEquations_apply)]
      simp)

theorem originalPointTotalAugmentation_equation_coordinate
    (f : MvPolynomial (Fin (N+1)) ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointTotalLaurentEvaluation C E σ k
      ⟨polyToL ℂ N f,⟨algebraMap _ _ f,ell_algebraMap _ f⟩⟩ =
    originalPointAffineQuotientEvaluation C E σ k
      (equationAugmentation ((pointTotalData% originalPointAffineEquations) C E σ k)
        ((equationZeroEquiv ((pointTotalData% originalPointAffineRing) C) N).symm
          ((pointTotalData% originalPointAffineDehom) C E σ k f))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalPointTotalLaurentEvaluation_polynomial]
  change originalPointTotalHomogeneousEvaluation C E σ k f =
    (MvPolynomial.aeval a₀) ((pointTotalData% originalPointAffineDehom) C E σ k f)
  have h : originalPointTotalHomogeneousEvaluation C E σ k =
      (MvPolynomial.aeval a₀).toRingHom.comp
        ((pointTotalData% originalPointAffineDehom) C E σ k) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [originalPointTotalHomogeneousEvaluation,
        pointTotalData% originalPointAffineDehom]
    · intro v
      refine Fin.succAboveCases i₀ ?_ (fun r => ?_) v <;>
        simp [originalPointTotalHomogeneousEvaluation,
          pointTotalData% originalPointAffineDehom,
          pointTotalData% originalPointHomogeneousCoordinates]
  exact RingHom.congr_fun h f

private theorem originalPointTotal_zero_coordinate (n : ℕ)
    (z : EquationTerm (MvPolynomial (Fin (N+1)) ℂ) n 0)
    (b : (pointTotalCoordinates% PointIndex) n 0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (pointTotalCoordinates% pointCoordinates) N n 0 z b =
      equationZeroEquiv (MvPolynomial (Fin (N+1)) ℂ) n z := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  induction n with
  | zero => rfl
  | succ n ih => exact ih z b

private theorem originalPointTotal_first_matrix_evaluation
    (b : Fin ((pointTotalData% originalPointEquationRank) C 0))
    (a : Fin ((pointTotalData% originalPointEquationRank) C 1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointTotalHomogeneousEvaluation C E σ k
      ((pointTotalData% originalPointEquationMatrix) C E σ k 0 b a)=0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let f := (pointTotalData% originalPointEquations) C E σ k
  let v := (pointTotalCoordinates% pointBasis) N N 1
    ((pointTotalData% originalPointEquationIndex) C 1 a)
  have hker : Ideal.span (Set.range f) ≤
      RingHom.ker (originalPointTotalHomogeneousEvaluation C E σ k) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨r,rfl⟩
    change originalPointTotalHomogeneousEvaluation C E σ k (f r)=0
    simp [f,originalPointTotalHomogeneousEvaluation,
      pointTotalData% originalPointEquations,
      pointTotalData% originalPointHomogeneousCoordinates]
  have hz := (equationAugmentation_exact f (equationDifferential f 0 v)).mpr ⟨v,rfl⟩
  change Ideal.Quotient.mk (Ideal.span (Set.range f))
    (equationZeroEquiv (MvPolynomial (Fin (N+1)) ℂ) N
      (equationDifferential f 0 v))=0 at hz
  have hm := hker (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  change (pointTotalCoordinates% pointCoordinates) N N 0
      (equationDifferential f 0 v)
      ((pointTotalData% originalPointEquationIndex) C 0 b) ∈
        RingHom.ker (originalPointTotalHomogeneousEvaluation C E σ k)
  rw [originalPointTotal_zero_coordinate]
  exact hm

/-- The genuine original augmentation kills every ACTUAL total boundary.
Only K_{-1}->K_0 contributes: its entries are the same original point
equations, and the retained affine equation augmentation annihilates them. -/
theorem originalPointTotalAugmentation_boundary (b : (T).X (-1)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointTotalAugmentation C E σ k
      ⟨(T).D (-1) b.val,by simpa using (T).D_mem (-1) b.val b.property⟩ = 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let R₀ := (ell (R := ℂ) ({i₀} : Finset (Fin (N+1)))).range
  let ev := originalPointTotalLaurentEvaluation C E σ k
  have hslot : allSlots P 0 0 := by simp [allSlots,originalPointTotal_rank_zero C E σ k]
  have hb0 : b.val 0 0=0 :=
    eq_zero_of_mem_laurentTerm_neg ((b.property 0 0).1 hslot) (by omega)
  let mat (l : Fin ((P).rank (-1))) : R₀ :=
    ⟨toLaurentAlg ((P).mat 0 0 l),by
      have hl : l.val < (pointTotalData% originalPointEquationRank) C 1 := by
        simpa [pointTotalData% originalPointEquationPolyData] using l.isLt
      have h0 : 0 < (pointTotalData% originalPointEquationRank) C 0 := by
        simpa only [pointTotalData% originalPointEquationPolyData,if_pos le_rfl,
          neg_zero,Int.toNat_zero] using
            (show 0<(P).rank 0 by rw [originalPointTotal_rank_zero C E σ k]; omega)
      refine ⟨algebraMap _ _
        ((pointTotalData% originalPointEquationMatrix) C E σ k 0 ⟨0,h0⟩ ⟨l,hl⟩), ?_⟩
      simpa [pointTotalData% originalPointEquationPolyData,h0,hl,
        pointTotalData% originalPointPolynomialEmbedding] using
          (ell_algebraMap ({i₀} : Finset (Fin (N+1)))
            ((pointTotalData% originalPointEquationMatrix) C E σ k 0 ⟨0,h0⟩ ⟨l,hl⟩))⟩
  let col (l : Fin ((P).rank (-1))) : R₀ :=
    ⟨toLaurentAlg (b.val (-1) l {i₀}),originalPointTotalLaurent_mem_range C E σ k _
      (((b.property (-1) l).1 (by exact l.isLt)).1 {i₀})⟩
  have hm (l : Fin ((P).rank (-1))) : ev (mat l)=0 := by
    have hl : l.val < (pointTotalData% originalPointEquationRank) C 1 := by
      simpa [pointTotalData% originalPointEquationPolyData] using l.isLt
    have h0 : 0 < (pointTotalData% originalPointEquationRank) C 0 := by
      simpa only [pointTotalData% originalPointEquationPolyData,if_pos le_rfl,
        neg_zero,Int.toNat_zero] using
          (show 0<(P).rank 0 by rw [originalPointTotal_rank_zero C E σ k]; omega)
    change originalPointTotalLaurentEvaluation C E σ k
      ⟨polyToL ℂ N ((pointTotalData% originalPointEquationMatrix) C E σ k 0 ⟨0,h0⟩ ⟨l,hl⟩),_⟩=0
    rw [originalPointTotalLaurentEvaluation_polynomial]
    exact originalPointTotal_first_matrix_evaluation C E σ k _ _
  have hcomponent : toLaurentAlg ((T).D (-1) b.val 0 0 {i₀}) =
      ((∑ l : Fin ((P).rank (-1)), mat l * col l : R₀) : LR ℂ N) := by
    change totD P (allSlots P) (fun j => j.negOnePow) 1 b.val 0 0 {i₀} = _
    rw [totD_apply,if_pos hslot]
    simp only [hb0,map_zero,smul_zero,zero_add,Units.val_one,one_smul,
      zero_sub,Finset.sum_apply,mulCochain]
    rw [← Fin.sum_univ_eq_sum_range]
    rfl
  change ev ⟨toLaurentAlg ((T).D (-1) b.val 0 0 {i₀}),_⟩=0
  rw [show (⟨toLaurentAlg ((T).D (-1) b.val 0 0 {i₀}),_⟩ : R₀) =
      ∑ l : Fin ((P).rank (-1)),mat l*col l from Subtype.ext hcomponent]
  simp only [map_sum,map_mul,hm,zero_mul,Finset.sum_const_zero]

private theorem originalPointTotalAugmentation_smul_unit (c : ℂ) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalPointTotalAugmentation C E σ k (c • originalPointTotalUnit C E σ k)=c := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h := originalPointTotalLaurentEvaluation_polynomial C E σ k (MvPolynomial.C c)
  simpa only [originalPointTotalAugmentation,originalPointTotalUnit,Submodule.coe_smul,
    Pi.smul_apply,if_pos ⟨rfl,rfl⟩,constC_singleton,Finsupp.smul_single,
    smul_eq_mul,mul_one,polyToL_C,originalPointTotalHomogeneousEvaluation,
    MvPolynomial.eval₂Hom_C,RingHom.id_apply] using h

/-- The full-cycle readback requested by the original point trace proof.
The actual Laurent point cocycle evaluates EVERY original degree-zero
cycle by its genuine containing-chart point augmentation. The proof uses
all negative-column contractions and annihilation of the resulting total
boundary; normalization on the unit alone is not used as a substitute. -/
theorem originalPointTotalLaurentTrace_augmentation
    (z : (T).X 0) (hz : (T).D 0 z.val=0) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    localTotPairing P (N : ℤ) (y).val z.val =
      originalPointTotalAugmentation C E σ k z := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨c,b,hzform⟩ := originalPointTotal_cycle_normal_form C E σ k z hz
  have hpoint : originalPointTotalAugmentation C E σ k z=c := by
    have he : z = c • originalPointTotalUnit C E σ k +
        ⟨(T).D (-1) b.val,by simpa using (T).D_mem (-1) b.val b.property⟩ :=
      Subtype.ext hzform
    rw [he,map_add,originalPointTotalAugmentation_smul_unit,
      originalPointTotalAugmentation_boundary,add_zero]
  rw [hzform,map_add,map_smul,originalPointTotal_pairing_unit,
    originalPointTotal_pairing_boundary,smul_eq_mul,mul_one,add_zero,hpoint]

end ArithCoh.Faltings.RRPointOriginalApplication
