import GateACanonicalActionConstants

/-! SOURCE-ONLY DRAFT. Restrict the SAME original GK coefficient action to
its actual integral closure, preserve its actual radical ideal, and retain
the forced scaling of the existing coherent period. No theta-line action
or completed node action is assumed or concluded. -/
noncomputable section
namespace Iut.SourceFaithful.GateACanonicalActionIntegers
open ActualGaloisUnits GateASourceConstants GateACanonicalActionConstants
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ)
  (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
  (hr : r N ^ N = ((q : K) : PadicAlgCl p))
variable {A : Type} [CommRing A] [Algebra A K]
  [Algebra A (PadicAlgCl p)] [IsScalarTower A K (PadicAlgCl p)]

/-- The restricted coefficient maps obey the original GK multiplication. -/
theorem fieldAction_mul (σ τ : GK p K) :
    fieldAction p K q r N hN hr (σ * τ) =
      fieldAction p K q r N hN hr σ * fieldAction p K q r N hN hr τ := by
  ext x
  rfl

/-- The period phase cocycle is DERIVED from its actual quotient formula;
    it is not an eta character or an assumed source monodromy cocycle. -/
theorem phase_mul (σ τ : GK p K) :
    phase p K q r N hN hr (σ * τ) =
      Units.map (fieldAction p K q r N hN hr σ).toMonoidHom
        (phase p K q r N hN hr τ) * phase p K q r N hN hr σ := by
  apply Units.ext
  change fieldAction p K q r N hN hr (σ * τ) (period p K r N) / period p K r N =
    fieldAction p K q r N hN hr σ (phase p K q r N hN hr τ : Kfield K r N) *
      (phase p K q r N hN hr σ : Kfield K r N)
  have he : fieldAction p K q r N hN hr (σ * τ) (period p K r N) =
      fieldAction p K q r N hN hr σ
        (fieldAction p K q r N hN hr τ (period p K r N)) := by
    apply Subtype.ext
    rfl
  rw [he, phase_val, phase_val, map_div₀, div_mul_div_cancel₀]
  exact (map_ne_zero (fieldAction p K q r N hN hr σ)).mpr (period_ne_zero p K q r N hN hr)

/-- Original GK action restricted to the literal integral closure. -/
def integerMap (σ : GK p K) :
    integralClosure A (Kfield K r N) →ₐ[A] integralClosure A (Kfield K r N) :=
  galRestrict' A (integralClosure A (Kfield K r N)) (integralClosure A (Kfield K r N))
    (fieldAction p K q r N hN hr σ).toAlgHom

@[simp] theorem integerMap_val (σ : GK p K) (x : integralClosure A (Kfield K r N)) :
    (integerMap p K q r N hN hr σ x : Kfield K r N) =
      fieldAction p K q r N hN hr σ x :=
  algebraMap_galRestrict'_apply (K := K) (L := Kfield K r N) (L₂ := Kfield K r N)
    A (integralClosure A (Kfield K r N)) (integralClosure A (Kfield K r N))
    (fieldAction p K q r N hN hr σ).toAlgHom x

/-- Actual coefficient automorphism, with its actual original inverse. -/
def integerAction (σ : GK p K) :
    integralClosure A (Kfield K r N) ≃ₐ[A] integralClosure A (Kfield K r N) where
  toFun := integerMap p K q r N hN hr σ
  invFun := integerMap p K q r N hN hr σ.symm
  left_inv x := by
    apply Subtype.ext
    rw [integerMap_val, integerMap_val]
    apply Subtype.ext
    exact σ.left_inv ((x : Kfield K r N) : PadicAlgCl p)
  right_inv x := by
    apply Subtype.ext
    rw [integerMap_val, integerMap_val]
    apply Subtype.ext
    exact σ.right_inv ((x : Kfield K r N) : PadicAlgCl p)
  map_mul' := (integerMap p K q r N hN hr σ).map_mul
  map_add' := (integerMap p K q r N hN hr σ).map_add
  commutes' := (integerMap p K q r N hN hr σ).commutes

@[simp] theorem integerAction_val (σ : GK p K) (x : integralClosure A (Kfield K r N)) :
    (integerAction p K q r N hN hr σ x : Kfield K r N) =
      fieldAction p K q r N hN hr σ x := integerMap_val p K q r N hN hr σ x

/-- Actual source adic ideal compatibility, because original GK fixes A. -/
theorem integerAction_ideal (I : Ideal A) (σ : GK p K) :
    (radIdeal I (Kfield K r N)).map
      (integerAction p K q r N hN hr σ).toRingHom ≤ radIdeal I (Kfield K r N) := by
  apply (Ideal.map_radical_le _).trans
  apply Ideal.radical_mono
  rw [Ideal.map_map]
  have hc : (integerAction p K q r N hN hr σ).toRingHom.comp
      (algebraMap A (integralClosure A (Kfield K r N))) =
      algebraMap A (integralClosure A (Kfield K r N)) :=
    RingHom.ext (integerAction p K q r N hN hr σ).commutes
  rw [hc]

/-- For the EXISTING integral period, the actual coefficient map has the
    exact forced phase required by the node relation. -/
theorem integerAction_period (σ : GK p K)
    (a : integralClosure A (Kfield K r N)) (ha : (a : Kfield K r N) = period p K r N) :
    integerAction p K q r N hN hr σ a =
      (integralPhase (A := A) p K q r N hN hr σ : integralClosure A (Kfield K r N)) * a := by
  apply Subtype.ext
  rw [integerAction_val]
  change fieldAction p K q r N hN hr σ (a : Kfield K r N) =
    (phase p K q r N hN hr σ : Kfield K r N) * (a : Kfield K r N)
  rw [ha]
  exact (phase_mul_period p K q r N hN hr σ).symm

end Iut.SourceFaithful.GateACanonicalActionIntegers
#print axioms Iut.SourceFaithful.GateACanonicalActionIntegers.integerAction
#print axioms Iut.SourceFaithful.GateACanonicalActionIntegers.integerAction_ideal
#print axioms Iut.SourceFaithful.GateACanonicalActionIntegers.integerAction_period

#print axioms Iut.SourceFaithful.GateACanonicalActionIntegers.fieldAction_mul
#print axioms Iut.SourceFaithful.GateACanonicalActionIntegers.phase_mul
