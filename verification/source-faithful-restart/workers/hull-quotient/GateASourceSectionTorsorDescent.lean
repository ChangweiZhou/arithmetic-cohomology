import GateASourceEtaConstants
/-! Source draft: finite normalized-section ratios descend in the LITERAL
radical fields. Input scalar power equalities are to be obtained from the actual
fixed line-power composition theorem, not assumed as source compatibility. -/
noncomputable section
namespace Iut.SourceFaithful.GateASourceSectionTorsorDescent
section Field
variable {F : Type*} [Field F]

/-- Ratio calculation after both sections are transported to the SAME line. -/
theorem normalized_ratio_pow (x y z : F) (M N k : ℕ)
    (hN : k*M=N) (hy : y ≠ 0) (hx : x^N=z) (hym : y^M=z) :
    (x^k/y)^M=1 := by
  rw [div_pow, ← pow_mul, hN, hx, ← hym, div_self (pow_ne_zero M hy)]

/-- Every root-of-unity transition is surjective over an algebraic closure;
no compatible independent root choices are made. -/
theorem rootUnity_power_surjective [IsAlgClosed F] (M N k : ℕ)
    (hk : 0<k) (hN : k*M=N) (η : F) (hη : η^M=1) :
    ∃ ζ : F, ζ^N=1 ∧ ζ^k=η := by
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq η hk
  refine ⟨ζ, ?_, hζ⟩
  rw [← hN, pow_mul, hζ, hη]
end Field

open GateASourceEtaConstants ActualGaloisUnits ActualThetaRadicalFields
variable (p : ℕ) [Fact p.Prime]
  (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ)

/-- ALL roots, including those needed for smaller-level descent, already lie
in the prescribed J-double field; no enlargement is introduced. -/
theorem rootUnity_mem_literal (M : ℕ) (hM : 0<M)
    {η : PadicAlgCl p} (hη : η^M=1) : η ∈ doubleRadicalField p K q M := by
  apply unitRoot_mem_double p K q M
  refine ⟨?_, ?_⟩
  · intro hzero
    have : (0 : PadicAlgCl p)=1 := by simpa [hzero, zero_pow (Nat.ne_of_gt hM)] using hη
    exact zero_ne_one this
  · rw [hη]
    exact (tateField p K q (2*M)).one_mem

/-- Actual literal-field descent of a normalized ratio, once the original
coherent power maps have supplied the displayed scalar equalities. -/
theorem normalized_ratio_mem_literal (x y z : PadicAlgCl p) (M N k : ℕ)
    (hM : 0<M) (hN : k*M=N) (hy : y ≠ 0) (hx : x^N=z) (hym : y^M=z) :
    x^k/y ∈ doubleRadicalField p K q M :=
  rootUnity_mem_literal p K q M hM (normalized_ratio_pow x y z M N k hN hy hx hym)

/-- The chosen transition preimage also lies in literal J-double_N, because
its Nth power is 1. This is a finite torsor statement, not a new root system. -/
theorem literal_rootUnity_transition (M N k : ℕ) (hNpos : 0<N)
    (hk : 0<k) (hN : k*M=N) (η : PadicAlgCl p) (hη : η^M=1) :
    ∃ ζ : PadicAlgCl p, ζ ∈ doubleRadicalField p K q N ∧ ζ^N=1 ∧ ζ^k=η := by
  obtain ⟨ζ,hζN,hζk⟩ := rootUnity_power_surjective M N k hk hN η hη
  exact ⟨ζ,rootUnity_mem_literal p K q N hNpos hζN,hζN,hζk⟩
end Iut.SourceFaithful.GateASourceSectionTorsorDescent
#print axioms Iut.SourceFaithful.GateASourceSectionTorsorDescent.normalized_ratio_pow
#print axioms Iut.SourceFaithful.GateASourceSectionTorsorDescent.rootUnity_power_surjective
#print axioms Iut.SourceFaithful.GateASourceSectionTorsorDescent.rootUnity_mem_literal
#print axioms Iut.SourceFaithful.GateASourceSectionTorsorDescent.normalized_ratio_mem_literal
#print axioms Iut.SourceFaithful.GateASourceSectionTorsorDescent.literal_rootUnity_transition
