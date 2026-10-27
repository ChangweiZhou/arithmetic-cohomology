import FormalSchemes.TateAnnulus
import Mathlib.Tactic.Ring
import GateANativeThetaLaurentIntegralBounds

/-! SOURCE ONLY. Actual finite polynomial partials and their completion limit.
Zero is counted once; the negative branch starts at1. Coefficient ideal decay
is the ordinary input produced by LaurentIntegralBounds, not an assumed formal
section/evaluation/model map. No completion of full radical constants occurs. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaLaurentFormalSection
open scoped BigOperators
universe u
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- Positive powers in x and negative powers in y, with coefficient0 only once. -/
def partial (cplus cminus : ℕ→R) (x y : A) (M : ℕ) : A :=
  (∑ n ∈ Finset.range M, algebraMap R A (cplus n)*x^n) +
    (∑ n ∈ Finset.range M, algebraMap R A (cminus (n+1))*y^(n+1))

theorem partial_step (cplus cminus : ℕ→R) (x y : A) (M : ℕ) :
    partial cplus cminus x y (M+1) = partial cplus cminus x y M +
      algebraMap R A (cplus M)*x^M + algebraMap R A (cminus (M+1))*y^(M+1) := by
  simp only [partial,Finset.sum_range_succ]
  ring

/-- Actual tails of the finite partial POLYNOMIALS lie in the extended ideal. -/
theorem partial_difference (I : Ideal R) (cplus cminus : ℕ→R) (x y : A)
    (k M : ℕ) (h : ∀ n≥M,cplus n∈I^k ∧ cminus n∈I^k)
    (a b : ℕ) (ha : M≤a) (hb : M≤b) :
    partial cplus cminus x y a-partial cplus cminus x y b ∈
      (I.map (algebraMap R A))^k := by
  let J : Ideal A := (I.map (algebraMap R A))^k
  let π : A→+* A⧸J := Ideal.Quotient.mk J
  have hc (n : ℕ) (hn : M≤n) (pos : Bool) :
      π (algebraMap R A (if pos then cplus n else cminus n))=0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have hm : algebraMap R A (if pos then cplus n else cminus n) ∈
        (I^k).map (algebraMap R A) := Ideal.mem_map_of_mem _ (by
          cases pos
          · exact (h n hn).2
          · exact (h n hn).1)
    rwa [Ideal.map_pow] at hm
  have hs (t : ℕ) : π (partial cplus cminus x y (M+t)) =
      π (partial cplus cminus x y M) := by
    induction t with
    | zero => rfl
    | succ t ht =>
      rw [show M+(t+1)=M+t+1 by omega,partial_step,map_add,map_add,map_mul,map_mul,
        hc (M+t) (by omega) true,hc (M+t+1) (by omega) false]
      simpa only [zero_mul,add_zero] using ht
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (partial cplus cminus x y a-partial cplus cminus x y b)=0
  rw [map_sub,show a=M+(a-M) by omega,show b=M+(b-M) by omega,hs,hs,sub_self]

/-- A canonical increasing cutoff enforces all earlier coefficient precisions. -/
def cutoff (bound : ℕ→ℕ) (k : ℕ) : ℕ :=
  max k ((Finset.range (k+1)).sup bound)

theorem bound_le_cutoff (bound : ℕ→ℕ) {m n : ℕ} (hmn : m≤n) :
    bound m≤cutoff bound n :=
  (Finset.le_sup (Finset.mem_range.mpr (by omega))).trans (le_max_right _ _)

theorem cutoff_ge (bound : ℕ→ℕ) (k : ℕ) : k≤cutoff bound k :=
  le_max_left _ _

section CompletedPolynomials
variable (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)
  (cplus cminus : ℕ→R)
  (hdecay : ∀ k : ℕ,∃ M : ℕ,∀ n≥M,cplus n∈I^k ∧ cminus n∈I^k)

/-- The index is chosen from PROVED tail bounds, not from a formal-section premise. -/
def coefficientBound (k : ℕ) : ℕ := Classical.choose (hdecay k)

def completedPartial (k : ℕ) : RestrictedPowerSeries R I 2 :=
  partial cplus cminus (annulusX R I) (annulusY R I)
    (cutoff (coefficientBound R I cplus cminus hdecay) k)

/-- The actual completion contains a limit of the specified finite polynomials. -/
theorem exists_completedSection :
    ∃ s : RestrictedPowerSeries R I 2, ∀ k : ℕ,
      completedPartial R I cplus cminus hdecay k-s ∈
        (RestrictedPowerSeries.idealOfDefinition R I 2)^k := by
  let J := RestrictedPowerSeries.idealOfDefinition R I 2
  letI : IsAdicComplete J (RestrictedPowerSeries R I 2) :=
    (RestrictedPowerSeries.isAdicRing R I 2 hI).toIsAdicComplete
  have hc : ∀ {m n : ℕ},m≤n →
      completedPartial R I cplus cminus hdecay m ≡
      completedPartial R I cplus cminus hdecay n [SMOD (J^m • ⊤ :
        Submodule (RestrictedPowerSeries R I 2) (RestrictedPowerSeries R I 2))] := by
    intro m n hmn
    apply SModEq.sub_mem.mpr
    rw [Ideal.mem_smul_top_self_iff]
    unfold completedPartial
    rw [RestrictedPowerSeries.idealOfDefinition_eq_map]
    apply partial_difference I cplus cminus _ _ m
      (coefficientBound R I cplus cminus hdecay m)
    · exact Classical.choose_spec (hdecay m)
    · exact bound_le_cutoff _ le_rfl
    · exact bound_le_cutoff _ hmn
  obtain ⟨s,hs⟩ := (inferInstance : IsAdicComplete J (RestrictedPowerSeries R I 2)).toIsPrecomplete.prec
    (f := completedPartial R I cplus cminus hdecay) hc
  refine ⟨s,fun k => ?_⟩
  have h := SModEq.sub_mem.mp (hs k)
  rwa [Ideal.mem_smul_top_self_iff] at h

end CompletedPolynomials
end Iut.SourceFaithful.GateANativeThetaLaurentFormalSection
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentFormalSection.partial
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentFormalSection.partial_step
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentFormalSection.partial_difference
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentFormalSection.cutoff
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentFormalSection.bound_le_cutoff
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentFormalSection.completedPartial
#print axioms Iut.SourceFaithful.GateANativeThetaLaurentFormalSection.exists_completedSection

#print axioms Iut.SourceFaithful.GateANativeThetaLaurentFormalSection.cutoff_ge
