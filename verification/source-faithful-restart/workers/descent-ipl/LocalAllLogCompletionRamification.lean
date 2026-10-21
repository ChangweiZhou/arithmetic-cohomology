import LocalAllLogCompletionInertia

/-!
# The actual completion ramification and degree formulas

The scalar action throughout is the ORIGINAL `padicAlgebra hw`. Equality of
the two actual unit balls identifies the LCF uniformizer as a uniformizer for
the original completion norm. The existing original normalized-valuation
theorem then gives `Valued.v x = exp (-PadicField.v p x)` for every nonzero x.
At the actual rational prime this compares the already derived global
ramification index with the LCF ramification index. Together with the exact
residue calculation, it proves the finite-completion degree formula.

DRAFT: not yet checked. No compiler was run while the shared slot is occupied.
-/
noncomputable section
namespace Iut.SourceFaithful.LocalAllLogCompletionRamification
open NumberField Iut.LocalConstruct LocalAllLogCompletionNorm
open LocalAllLogCompletionInertia

variable {F : Type*} [Field F] [NumberField F] {p : ℕ} [hp : Fact p.Prime]
variable (w : FinitePlace F) (hw : residueChar w = p)
local notation "Kw" => Iut.completionAt F w
/-- Norm-one comparison on the same completion, derived from the actual
continuous scalar action rather than supplied as an extra normalization. -/
theorem completion_norm_eq_one_iff (x : Kw) :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    ‖x‖ = 1 ↔ PadicField.nrm p Kw x = 1 := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  have h₁ := norm_le_norm_iff (hball_completionAt hw) x 1
  have h₂ := norm_le_norm_iff (hball_completionAt hw) 1 x
  rw [norm_one, PadicField.nrm_one] at h₁ h₂
  exact ⟨fun h => le_antisymm (h₁.mp h.le) (h₂.mp h.ge),
    fun h => le_antisymm (h₁.mpr h.le) (h₂.mpr h.ge)⟩

/-- A LOCAL LCF uniformizer generates the original completion's norm group.
The field element itself is unchanged. -/
theorem completion_isUniformizer {π : Kw} :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    PadicField.IsUniformizer p Kw π → TateCurvesTheta.IsUniformizer π := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  intro hπ
  refine ⟨hπ.ne_zero, ?_, ?_⟩
  · exact (norm_lt_one_iff' (hball_completionAt hw) π).mpr hπ.nrm_lt_one
  · intro x
    obtain ⟨u, hu, hx⟩ := PadicField.eq_zpow_mul_unit hπ x.ne_zero
    refine ⟨PadicField.v p (x : Kw), ?_⟩
    calc
      ‖(x : Kw)‖ = ‖π ^ PadicField.v p (x : Kw) * u‖ := congrArg norm hx
      _ = ‖π‖ ^ PadicField.v p (x : Kw) := by
        rw [norm_mul, norm_zpow, (completion_norm_eq_one_iff w hw u).mpr hu, mul_one]

/-- Exact normalized valuation compatibility on ORIGINAL completion values. -/
theorem completion_valued_eq_exp_neg_v {x : Kw} (hx : x ≠ 0) :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    Valued.v x = WithZero.exp (-PadicField.v p x) := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  let π : Kw := PadicField.uniformizer p Kw
  have hπ : PadicField.IsUniformizer p Kw π := PadicField.uniformizer_spec
  have hvπ : Valued.v π = WithZero.exp (-1 : ℤ) :=
    Iut.valued_eq_of_isUniformizer w (completion_isUniformizer w hw hπ)
  obtain ⟨u, hu, hxu⟩ := PadicField.eq_zpow_mul_unit hπ hx
  have hnu : ‖u‖ = 1 := (completion_norm_eq_one_iff w hw u).mpr hu
  have hvu : Valued.v u = 1 := by
    apply le_antisymm
    · exact Valued.toNormedField.norm_le_one_iff.mp hnu.le
    · have h : ‖(1 : Kw)‖ ≤ ‖u‖ := by rw [norm_one, hnu]
      simpa only [map_one] using Valued.toNormedField.norm_le_iff.mp h
  calc
    Valued.v x = Valued.v (π ^ PadicField.v p x * u) := congrArg Valued.v hxu
    _ = WithZero.exp (-PadicField.v p x) := by
      rw [map_mul, map_zpow₀, hvπ, hvu, mul_one, ←WithZero.exp_zsmul]
      congr 1
      simp [zsmul_eq_mul]

/-- The LOCAL LCF ramification index equals the ORIGINAL global index. -/
theorem completion_ramification_eq :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    PadicField.e p ℚ_[p] Kw = Iut.ramIdx F w := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  have hp0 : (p : Kw) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hlocal : Valued.v (p : Kw) = WithZero.exp (-(PadicField.e p ℚ_[p] Kw : ℤ)) := by
    rw [completion_valued_eq_exp_neg_v w hw hp0, v_natCast_p_eq]
  have hglobal : Valued.v (p : Kw) = WithZero.exp (-(Iut.ramIdx F w : ℤ)) := by
    have h := valued_residueChar w
    rw [map_natCast, hw] at h
    exact h
  have he : -(PadicField.e p ℚ_[p] Kw : ℤ) = -(Iut.ramIdx F w : ℤ) :=
    WithZero.exp_injective (hlocal.symm.trans hglobal)
  exact_mod_cast neg_injective he

/-- The exact finite-completion degree, with its ORIGINAL Qp scalar action. -/
theorem completion_degree_eq_localDeg :
    letI := padicAlgebra hw
    letI := finite_padicAlgebra hw
    Module.finrank ℚ_[p] Kw = Iut.localDeg F w := by
  letI := padicAlgebra hw
  letI := finite_padicAlgebra hw
  rw [completion_degree_eq_local_e_mul_global_f w hw, completion_ramification_eq w hw]
  rfl

end Iut.SourceFaithful.LocalAllLogCompletionRamification

#print axioms Iut.SourceFaithful.LocalAllLogCompletionRamification.completion_norm_eq_one_iff
#print axioms Iut.SourceFaithful.LocalAllLogCompletionRamification.completion_isUniformizer
#print axioms Iut.SourceFaithful.LocalAllLogCompletionRamification.completion_valued_eq_exp_neg_v
#print axioms Iut.SourceFaithful.LocalAllLogCompletionRamification.completion_ramification_eq
#print axioms Iut.SourceFaithful.LocalAllLogCompletionRamification.completion_degree_eq_localDeg
