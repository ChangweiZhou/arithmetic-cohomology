import ActualThetaRadicalFields

/-!
The doubled constants of EtTh §1, immediately before Lemma 1.2:
`J̈_N = K_{2N}(a^(1/N) : a ∈ K_{2N}ˣ)` inside the ORIGINAL p-adic closure.
The radical exponent is N, not 2N. This constructs the actual constants
inclusion needed to base change the Proposition 1.1 action to the doubled
space. It does not construct that action, theta trivializations, or eta.
-/
noncomputable section
namespace Iut.SourceFaithful.GateASourceEtaConstants
open ActualGaloisUnits ActualThetaRadicalFields IntermediateField
variable (p : ℕ) [Fact p.Prime]
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (q : Kˣ) (N : ℕ)

/-- Literal doubled radical set: exponent N over K_{2N}. -/
def doubleUnitRoots : Set (PadicAlgCl p) :=
  {x | x ≠ 0 ∧ x ^ N ∈ tateField p K q (2 * N)}

/-- Literal J̈_N, retaining every radical and its original Galois action. -/
def doubleRadicalField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  tateField p K q (2 * N) ⊔ IntermediateField.adjoin ℚ_[p] (doubleUnitRoots p K q N)

/-- The source base normalization J̈_1 = K_2, with no added radicals. -/
theorem doubleRadicalField_one : doubleRadicalField p K q 1 = tateField p K q 2 := by
  apply le_antisymm
  · refine sup_le (by simp) (IntermediateField.adjoin_le_iff.mpr ?_)
    intro x hx
    have h := hx.2
    change x ∈ (tateField p K q 2).carrier
    exact IntermediateField.mem_carrier.mpr (by simpa only [pow_one, mul_one] using h)
  · change tateField p K q (2 * 1) ≤ doubleRadicalField p K q 1
    exact le_sup_left

/-- K_N embeds into K_{2N} without selecting or discarding a root branch. -/
theorem tate_le_double : tateField p K q N ≤ tateField p K q (2 * N) := by
  refine sup_le (ground_le_tate p K q (2 * N)) (IntermediateField.adjoin_le_iff.mpr ?_)
  intro x hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have hyroot : y ∈ roots p K q (2 * N) := by
    change y ^ (2 * N) = ((q : K) : PadicAlgCl p) ∨ y ^ (2 * N) = 1
    rw [pow_mul, hy]
    exact hx
  have hymem := root_mem_tate p K q (2 * N) hyroot
  rw [← hy]
  change y ^ 2 ∈ (tateField p K q (2 * N)).carrier
  exact IntermediateField.mem_carrier.mpr (by
    simpa only [pow_two] using (tateField p K q (2 * N)).mul_mem hymem hymem)

theorem unitRoot_mem_double {x : PadicAlgCl p} (hx : x ∈ doubleUnitRoots p K q N) :
    x ∈ doubleRadicalField p K q N :=
  (show IntermediateField.adjoin ℚ_[p] (doubleUnitRoots p K q N) ≤
    doubleRadicalField p K q N from le_sup_right)
    (IntermediateField.subset_adjoin ℚ_[p] _ hx)

/-- Canonical J_N ⊆ J̈_N: the constants inclusion in the source cartesian diagram. -/
theorem radical_le_double : radicalField p K q N ≤ doubleRadicalField p K q N := by
  refine sup_le (le_trans (tate_le_double p K q N) le_sup_left)
    (IntermediateField.adjoin_le_iff.mpr ?_)
  intro x hx
  exact unitRoot_mem_double p K q N ⟨hx.1, tate_le_double p K q N hx.2⟩

/-- The full original GK preserves the doubled radical set. -/
theorem doubleUnitRoots_galois (σ : GK p K) {x : PadicAlgCl p}
    (hx : x ∈ doubleUnitRoots p K q N) : σ x ∈ doubleUnitRoots p K q N := by
  refine ⟨(map_ne_zero σ).mpr hx.1, ?_⟩
  rw [← map_pow]
  exact tateField_galois p K q (2 * N) σ hx.2

/-- Full GK stability of the SAME doubled constants, without an assumed action. -/
theorem doubleRadicalField_galois (σ : GK p K) {x : PadicAlgCl p}
    (hx : x ∈ doubleRadicalField p K q N) : σ x ∈ doubleRadicalField p K q N := by
  have hle : doubleRadicalField p K q N ≤
      (doubleRadicalField p K q N).comap (σ.restrictScalars ℚ_[p]).toAlgHom := by
    refine sup_le ?_ (IntermediateField.adjoin_le_iff.mpr ?_)
    · intro a ha
      exact (show tateField p K q (2 * N) ≤ doubleRadicalField p K q N from le_sup_left)
        (tateField_galois p K q (2 * N) σ ha)
    · intro a ha
      exact unitRoot_mem_double p K q N (doubleUnitRoots_galois p K q N σ ha)
  exact hle hx
/-- The actual semilinear arithmetic action on the doubled constants. -/
def doubleGalois (σ : GK p K) :
    doubleRadicalField p K q N ≃+* doubleRadicalField p K q N where
  toFun x := ⟨σ x, doubleRadicalField_galois p K q N σ x.property⟩
  invFun x := ⟨σ.symm x, doubleRadicalField_galois p K q N σ.symm x.property⟩
  left_inv x := Subtype.ext (σ.left_inv x.val)
  right_inv x := Subtype.ext (σ.right_inv x.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)

@[simp] theorem doubleGalois_val (σ : GK p K) (x : doubleRadicalField p K q N) :
    (doubleGalois p K q N σ x : PadicAlgCl p) = σ x := rfl

/-- The constants automorphisms form the actual original Galois action. -/
theorem doubleGalois_mul (σ τ : GK p K) :
    doubleGalois p K q N (σ * τ) = doubleGalois p K q N σ * doubleGalois p K q N τ := by
  ext x
  rfl

theorem doubleGalois_one : doubleGalois p K q N 1 = 1 := by
  ext x
  rfl

/-- The canonical source constants map for the cartesian doubled-line diagram. -/
def constantsInclusion : radicalField p K q N →ₐ[ℚ_[p]] doubleRadicalField p K q N :=
  IntermediateField.inclusion (radical_le_double p K q N)

@[simp] theorem constantsInclusion_val (x : radicalField p K q N) :
    (constantsInclusion p K q N x : PadicAlgCl p) = x :=
  IntermediateField.coe_inclusion (radical_le_double p K q N) x

/-- The existing source J_N has its original restricted GK action. -/
def sourceGalois (σ : GK p K) : radicalField p K q N ≃+* radicalField p K q N where
  toFun x := ⟨σ x, radicalField_galois p K q N σ x.property⟩
  invFun x := ⟨σ.symm x, radicalField_galois p K q N σ.symm x.property⟩
  left_inv x := Subtype.ext (σ.left_inv x.val)
  right_inv x := Subtype.ext (σ.right_inv x.val)
  map_mul' x y := Subtype.ext (map_mul σ x.val y.val)
  map_add' x y := Subtype.ext (map_add σ x.val y.val)

/-- Exact arithmetic square on the two original fields, before any geometry. -/
theorem constantsInclusion_equivariant (σ : GK p K) (x : radicalField p K q N) :
    doubleGalois p K q N σ (constantsInclusion p K q N x) =
      constantsInclusion p K q N (sourceGalois p K q N σ x) := by
  apply Subtype.ext
  rw [doubleGalois_val, constantsInclusion_val, constantsInclusion_val]
  rfl

/-- Arithmetic compatibility of that literal inclusion in the common closure. -/
theorem constantsInclusion_galois (σ : GK p K) (x : radicalField p K q N) :
    (doubleGalois p K q N σ (constantsInclusion p K q N x) : PadicAlgCl p) = σ x := by
  rw [doubleGalois_val, constantsInclusion_val]

section InitialTheta
universe u
open NumberField Iut.LocalConstruct ActualLocalFieldRealization
variable (D : Iut.InitialThetaData.{u}) (htwo : Iut.TwoTorsionRational D)
variable (prime : Nat.Primes) (w : FinitePlace D.Kt) [Fact (residueChar w = prime)]

/-- Doubled constants for the literal original initial-theta parameter. -/
def originalDoubleRadicalField (N : ℕ) :=
  doubleRadicalField prime (completionImage prime w) (originalParameter D htwo prime w) N

/-- Source constants inclusion at the original parameter, ready for base change. -/
theorem originalRadical_le_double (N : ℕ) :
    originalRadicalField D htwo prime w N ≤ originalDoubleRadicalField D htwo prime w N :=
  radical_le_double prime (completionImage prime w) (originalParameter D htwo prime w) N

/-- Original doubled constants retain the originally specified 2ell root. -/
theorem original_underlined_mem_double :
    completionEmbedding prime w (Iut.qrootOf D w) ∈
      originalDoubleRadicalField D htwo prime w D.ℓ :=
  (show originalTateField D htwo prime w (2 * D.ℓ) ≤
      originalDoubleRadicalField D htwo prime w D.ℓ from le_sup_left)
    (original_underlined_mem D htwo prime w)
end InitialTheta

end Iut.SourceFaithful.GateASourceEtaConstants

#print axioms Iut.SourceFaithful.GateASourceEtaConstants.tate_le_double
#print axioms Iut.SourceFaithful.GateASourceEtaConstants.radical_le_double
#print axioms Iut.SourceFaithful.GateASourceEtaConstants.doubleRadicalField_galois

#print axioms Iut.SourceFaithful.GateASourceEtaConstants.originalRadical_le_double
#print axioms Iut.SourceFaithful.GateASourceEtaConstants.original_underlined_mem_double

#print axioms Iut.SourceFaithful.GateASourceEtaConstants.doubleGalois
#print axioms Iut.SourceFaithful.GateASourceEtaConstants.constantsInclusion_galois

#print axioms Iut.SourceFaithful.GateASourceEtaConstants.doubleRadicalField_one

#print axioms Iut.SourceFaithful.GateASourceEtaConstants.doubleGalois_mul
#print axioms Iut.SourceFaithful.GateASourceEtaConstants.doubleGalois_one

#print axioms Iut.SourceFaithful.GateASourceEtaConstants.constantsInclusion_equivariant
