import GateASourceEtaConstantsLevel
import GateASourceConstants

/-!
Compare the EXISTING coherent prescribed-root K_N model with the all-root
Tate field in the ORIGINAL p-adic closure. The root is an input from that
coherent system, not a fresh root choice. The integral-closure map below
lands in the full original doubled radical field. It requires no finiteness
or manufactured Noetherian instance for that field. Identifying its formal
model and pulling back the actual source line remain separate obligations.
-/
noncomputable section
namespace Iut.SourceFaithful.GateASourceEtaIntegralBridge
open ActualGaloisUnits ActualThetaRadicalFields GateASourceEtaConstants
  GateASourceConstants IntermediateField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ)

/-- One prescribed Nth root together with ALL intrinsic mu_N gives exactly
    the all-root Tate field, with no change of its ambient embedding. -/
theorem coherentField_eq (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
    (hr : r N ^ N = ((q : K) : PadicAlgCl p)) :
    (Kfield K r N).restrictScalars ℚ_[p] = tateField p K q N := by
  have hq : ((q : K) : PadicAlgCl p) ≠ 0 :=
    (map_ne_zero (algebraMap K (PadicAlgCl p))).mpr (Units.ne_zero q)
  have hr0 : r N ≠ 0 := by
    intro h
    apply hq
    rw [← hr, h, zero_pow (Nat.ne_of_gt hN)]
  apply le_antisymm
  · rw [Kfield, IntermediateField.restrictScalars_adjoin_eq_sup]
    refine sup_le (ground_le_tate p K q N) (IntermediateField.adjoin_le_iff.mpr ?_)
    rintro x (rfl | hx)
    · exact root_mem_tate p K q N (Or.inl hr)
    · exact root_mem_tate p K q N (Or.inr hx)
  · refine sup_le ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
    · intro x hx
      exact (Kfield K r N).algebraMap_mem ⟨x, hx⟩
    · intro x hx
      apply IntermediateField.mem_carrier.mpr
      apply (IntermediateField.mem_restrictScalars ℚ_[p]).mpr
      rcases hx with hx | hx
      · have hu : (x / r N) ^ N = 1 := by rw [div_pow, hx, hr, div_self hq]
        have hm := (Kfield K r N).mul_mem
          (rootUnit_mem_Kfield r hu) (root_mem_Kfield r N)
        simpa only [div_mul_cancel₀ _ hr0] using hm
      · exact rootUnit_mem_Kfield r hx

/-- The original GK action preserves the coherent source field because it
    is the literal all-root Tate field, not a chosen branch stabilizer. -/
theorem coherentField_galois (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
    (hr : r N ^ N = ((q : K) : PadicAlgCl p)) (σ : GK p K)
    {x : PadicAlgCl p} (hx : x ∈ Kfield K r N) : σ x ∈ Kfield K r N := by
  have he := coherentField_eq p K q r N hN hr
  apply (IntermediateField.mem_restrictScalars ℚ_[p]).mp
  rw [he]
  apply tateField_galois p K q N σ
  rw [← he]
  exact (IntermediateField.mem_restrictScalars ℚ_[p]).mpr hx

/-- Specialization uses the already constructed coherent root system and
    retains its prescribed level-m root exactly. -/
theorem prescribedField_eq (a : PadicAlgCl p) (m N : ℕ) (hN : 0 < N)
    (ha : a ^ m = ((q : K) : PadicAlgCl p)) :
    (Kfield K (qroot a m) N).restrictScalars ℚ_[p] = tateField p K q N :=
  coherentField_eq p K q _ N hN ((qroot_pow a m hN).trans ha)

/-- The SAME doubled radical field viewed over K. Its elements are unchanged. -/
def doubleOverK (N : ℕ) : IntermediateField K (PadicAlgCl p) :=
  IntermediateField.extendScalars
    (le_trans (ground_le_tate p K q (2 * N))
      (show tateField p K q (2 * N) ≤ doubleRadicalField p K q N from le_sup_left))

/-- Concrete coefficient-field map from the original coherent level-2N
    model into the full original doubled radical constants. -/
theorem coherentField_le_double (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
    (hr : r (2 * N) ^ (2 * N) = ((q : K) : PadicAlgCl p)) :
    Kfield K r (2 * N) ≤ doubleOverK p K q N := by
  intro x hx
  change x ∈ doubleRadicalField p K q N
  apply (show tateField p K q (2 * N) ≤ doubleRadicalField p K q N from le_sup_left)
  rw [← coherentField_eq p K q r (2 * N) (by omega) hr]
  exact hx

section Integers
variable {A : Type} [CommRing A] [Algebra A K]
  [Algebra A (PadicAlgCl p)] [IsScalarTower A K (PadicAlgCl p)]

/-- Actual integral-closure map into O_{J-double_N}; defined before and
    independently of any finiteness or Noetherian assertion about J-double_N. -/
def integerMap (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
    (hr : r (2 * N) ^ (2 * N) = ((q : K) : PadicAlgCl p)) :
    integralClosure A (Kfield K r (2 * N)) →+*
      integralClosure A (doubleOverK p K q N) :=
  GateASourceConstants.incl (coherentField_le_double p K q r N hN hr)

@[simp] theorem integerMap_val (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
    (hr : r (2 * N) ^ (2 * N) = ((q : K) : PadicAlgCl p))
    (x : integralClosure A (Kfield K r (2 * N))) :
    GateASourceConstants.val (integerMap p K q r N hN hr x) = GateASourceConstants.val x := rfl

/-- The actual ideals of definition map into one another before any formal
    spectrum is formed; this is the coefficient base-change input. -/
theorem integerMap_radical (I : Ideal A) (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
    (hr : r (2 * N) ^ (2 * N) = ((q : K) : PadicAlgCl p)) :
    (radIdeal I (Kfield K r (2 * N))).map (integerMap p K q r N hN hr) ≤
      radIdeal I (doubleOverK p K q N) :=
  radIdeal_map_le I (coherentField_le_double p K q r N hN hr)

end Integers
end Iut.SourceFaithful.GateASourceEtaIntegralBridge

#print axioms Iut.SourceFaithful.GateASourceEtaIntegralBridge.coherentField_eq
#print axioms Iut.SourceFaithful.GateASourceEtaIntegralBridge.prescribedField_eq
#print axioms Iut.SourceFaithful.GateASourceEtaIntegralBridge.integerMap_val

#print axioms Iut.SourceFaithful.GateASourceEtaIntegralBridge.integerMap_radical

#print axioms Iut.SourceFaithful.GateASourceEtaIntegralBridge.coherentField_galois
