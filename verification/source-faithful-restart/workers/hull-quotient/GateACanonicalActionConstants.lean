import GateASourceEtaIntegralBridge

/-!
The actual coefficient action and its forced node scaling factors, derived
from the ORIGINAL GK action on the SAME coherent source field. No character,
monodromy action, theta-line linearization or eta is supplied as an input.
The phase is sigma(q_N)/q_N, not a freely chosen root of unity. Constructing
the completed semilinear node maps and comparing the two source line actions
remain subsequent obligations.
-/
noncomputable section
namespace Iut.SourceFaithful.GateACanonicalActionConstants
open ActualGaloisUnits ActualThetaRadicalFields GateASourceConstants
  GateASourceEtaIntegralBridge
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ)
  (r : ℕ → PadicAlgCl p) (N : ℕ) (hN : 0 < N)
  (hr : r N ^ N = ((q : K) : PadicAlgCl p))

/-- Restriction of the original full GK automorphism to the original
    coherent K_N. Its stability is PROVED by the all-root field comparison. -/
def fieldAction (σ : GK p K) : Kfield K r N ≃ₐ[K] Kfield K r N where
  toFun x := ⟨σ x, coherentField_galois p K q r N hN hr σ x.property⟩
  invFun x := ⟨σ.symm x, coherentField_galois p K q r N hN hr σ.symm x.property⟩
  left_inv x := Subtype.ext (σ.left_inv x.val)
  right_inv x := Subtype.ext (σ.right_inv x.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)
  commutes' k := Subtype.ext (σ.commutes k)

@[simp] theorem fieldAction_val (σ : GK p K) (x : Kfield K r N) :
    (fieldAction p K q r N hN hr σ x : PadicAlgCl p) = σ x := rfl

/-- The EXISTING coherent period root as an element of its source field. -/
def period : Kfield K r N := ⟨r N, root_mem_Kfield r N⟩

include hr in
theorem period_pow : period p K r N ^ N = algebraMap K (Kfield K r N) (q : K) :=
  Subtype.ext hr

include hN hr in
theorem period_ne_zero : period p K r N ≠ 0 := by
  intro hz
  have hq : (q : K) ≠ 0 := Units.ne_zero q
  apply hq
  apply (algebraMap K (Kfield K r N)).injective
  rw [map_zero, ← period_pow p K q r N hr, hz, zero_pow (Nat.ne_of_gt hN)]

/-- Forced phase of the actual prescribed period under original GK. -/
def phase (σ : GK p K) : (Kfield K r N)ˣ :=
  Units.mk0 (fieldAction p K q r N hN hr σ (period p K r N) / period p K r N)
    (div_ne_zero ((map_ne_zero (fieldAction p K q r N hN hr σ)).mpr
      (period_ne_zero p K q r N hN hr)) (period_ne_zero p K q r N hN hr))

@[simp] theorem phase_val (σ : GK p K) :
    (phase p K q r N hN hr σ : Kfield K r N) =
      fieldAction p K q r N hN hr σ (period p K r N) / period p K r N := rfl

/-- It is an Nth root of unity because GK fixes the ORIGINAL Tate parameter. -/
theorem phase_pow (σ : GK p K) : phase p K q r N hN hr σ ^ N = 1 := by
  apply Units.ext
  change (fieldAction p K q r N hN hr σ (period p K r N) / period p K r N) ^ N = 1
  rw [div_pow, ← map_pow, period_pow p K q r N hr,
    (fieldAction p K q r N hN hr σ).commutes, div_self]
  exact (map_ne_zero (algebraMap K (Kfield K r N))).mpr (Units.ne_zero q)

/-- Exact scaling of the original period, with no cancelled lattice factor. -/
theorem phase_mul_period (σ : GK p K) :
    (phase p K q r N hN hr σ : Kfield K r N) * period p K r N =
      fieldAction p K q r N hN hr σ (period p K r N) :=
  div_mul_cancel₀ _ (period_ne_zero p K q r N hN hr)

section Integral
variable {A : Type} [CommRing A] [Algebra A K]
  [Algebra A (PadicAlgCl p)] [IsScalarTower A K (PadicAlgCl p)]

/-- The forced phase is integral over the ORIGINAL coefficient ring. -/
theorem phase_isIntegral (σ : GK p K) :
    IsIntegral A (phase p K q r N hN hr σ : Kfield K r N) := by
  apply IsIntegral.of_pow hN
  have hp := congrArg (fun u : (Kfield K r N)ˣ => (u : Kfield K r N))
    (phase_pow p K q r N hN hr σ)
  change (phase p K q r N hN hr σ : Kfield K r N) ^ N = 1 at hp
  rw [hp]
  exact isIntegral_one

theorem phase_inv_isIntegral (σ : GK p K) :
    IsIntegral A ((phase p K q r N hN hr σ)⁻¹ : Kfield K r N) := by
  apply IsIntegral.of_pow hN
  have hp := congrArg (fun u : (Kfield K r N)ˣ => (u : Kfield K r N))
    (phase_pow p K q r N hN hr σ)
  change (phase p K q r N hN hr σ : Kfield K r N) ^ N = 1 at hp
  change IsIntegral A ((phase p K q r N hN hr σ : Kfield K r N)⁻¹ ^ N)
  rw [inv_pow, hp, inv_one]
  exact isIntegral_one

/-- Its actual unit in O_KN, constructed with both integral coordinates.
    No Noetherian instance or finiteness assertion about O_J is used. -/
def integralPhase (σ : GK p K) : (integralClosure A (Kfield K r N))ˣ where
  val := ⟨phase p K q r N hN hr σ, phase_isIntegral p K q r N hN hr σ⟩
  inv := ⟨(phase p K q r N hN hr σ)⁻¹, phase_inv_isIntegral p K q r N hN hr σ⟩
  val_inv := by apply Subtype.ext; exact (phase p K q r N hN hr σ).val_inv
  inv_val := by apply Subtype.ext; exact (phase p K q r N hN hr σ).inv_val

/-- Node-i forward scaling is forced by the original coherent period. -/
def nodeXFactor (σ : GK p K) (i : ℤ) := integralPhase (A := A) p K q r N hN hr σ ^ i

/-- Node-i backward scaling uses the SAME forced phase and integer label. -/
def nodeYFactor (σ : GK p K) (i : ℤ) := integralPhase (A := A) p K q r N hN hr σ ^ (1 - i)

/-- The node relation transforms by the actual phase. -/
theorem node_factors (σ : GK p K) (i : ℤ) :
    nodeXFactor (A := A) p K q r N hN hr σ i *
      nodeYFactor (A := A) p K q r N hN hr σ i = integralPhase p K q r N hN hr σ := by
  rw [nodeXFactor, nodeYFactor, ← zpow_add, show i + (1 - i) = 1 by omega, zpow_one]

/-- Original inversion gluing is respected: x_i and y_(i+1) scale inversely. -/
theorem adjacent_factors (σ : GK p K) (i : ℤ) :
    nodeXFactor (A := A) p K q r N hN hr σ i *
      nodeYFactor (A := A) p K q r N hN hr σ (i+1) = 1 := by
  rw [nodeXFactor, nodeYFactor, ← zpow_add, show i + (1 - (i+1)) = 0 by omega, zpow_zero]

end Integral
end Iut.SourceFaithful.GateACanonicalActionConstants
#print axioms Iut.SourceFaithful.GateACanonicalActionConstants.fieldAction
#print axioms Iut.SourceFaithful.GateACanonicalActionConstants.phase_pow
#print axioms Iut.SourceFaithful.GateACanonicalActionConstants.integralPhase
#print axioms Iut.SourceFaithful.GateACanonicalActionConstants.node_factors
#print axioms Iut.SourceFaithful.GateACanonicalActionConstants.adjacent_factors
