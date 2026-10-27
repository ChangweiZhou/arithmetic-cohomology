import GateANativeThetaSourceCoefficientMap
import GateACanonicalActionSourceClosureEquiv
import GateASourceEtaConstants

/-! SOURCE ONLY. Literal full doubled radical constants, pulled back through the
SAME retained closure embedding. Integrality gives their coefficient map into
native Cp integers. No finiteness, Noetherian, adic-completeness, line/cover or
marked-fibre assertion about the full radical integer ring is used or inferred. -/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap
open NumberField Iut.LocalConstruct
open ActualLocalFieldRealization ActualThetaRadicalFields ActualNativeTateBase
open GateASourceConstTower.Actual GateASourceEtaConstants GateASourceConstants
open GateANativeThetaCompletedIntegers GateANativeThetaSourceIntegerMap
open GateANativeThetaSourceClosureMap GateANativeThetaSourceCoefficientMap
open GateACanonicalActionSourceClosureEquiv
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]
  (htwo : Iut.TwoTorsionRational D)

local instance completionPadicAlgebra : Algebra ℚ_[prime] (Kw D w) :=
  padicAlgebra (Fact.out : residueChar w = (prime : ℕ))

local instance nativeAlgebra : Algebra (Kw D w) (PadicAlgCl prime) :=
  (completionEmbedding prime w).toRingHom.toAlgebra

/-- Exact full Jdouble_N in the original retained closure, with no constants discarded. -/
def fullDoubleSourceField (N : ℕ) : IntermediateField (Kw D w) (Ωw D w) :=
  ((originalDoubleRadicalField D htwo prime w N).toSubfield.comap
    (originalClosureEmbedding D w prime).toRingHom).toIntermediateField (by
      intro a
      change originalClosureEmbedding D w prime (algebraMap (Kw D w) (Ωw D w) a) ∈
        originalDoubleRadicalField D htwo prime w N
      have hb : originalClosureEmbedding D w prime (algebraMap (Kw D w) (Ωw D w) a) =
          completionEmbedding prime w a := (originalClosureEmbedding D w prime).commutes a
      rw [hb]
      exact (le_trans (ground_le_tate prime (completionImage prime w)
        (originalParameter D htwo prime w) (2*N))
        (show originalTateField D htwo prime w (2*N) ≤
          originalDoubleRadicalField D htwo prime w N from le_sup_left))
        ((completionImageEquiv prime w a).property))

/-- This is a literal inverse image, not an independent replacement field. -/
theorem fullDoubleSourceField_mem (N : ℕ) (a : Ωw D w) :
    a ∈ fullDoubleSourceField D w prime htwo N ↔
      originalClosureEmbedding D w prime a ∈ originalDoubleRadicalField D htwo prime w N :=
  Iff.rfl

/-- Surjectivity of the retained equivalence ensures EVERY original doubled constant is retained. -/
theorem fullDoubleSourceField_native_surjective (N : ℕ)
    (a : originalDoubleRadicalField D htwo prime w N) :
    ∃ x : fullDoubleSourceField D w prime htwo N,
      originalClosureEmbedding D w prime (x : Ωw D w) = (a : PadicAlgCl prime) := by
  obtain ⟨x, hx⟩ := (retained_bijective D w prime).surjective (a : PadicAlgCl prime)
  refine ⟨⟨x, ?_⟩, hx⟩
  change originalClosureEmbedding D w prime x ∈ originalDoubleRadicalField D htwo prime w N
  rw [hx]
  exact a.property

abbrev FullDoubleIntegers (N : ℕ) :=
  integralClosure (Integers D w) (fullDoubleSourceField D w prime htwo N)

/-- Restrict the SAME closure map to the genuine full radical integral closure. -/
def fullCoefficientHom (N : ℕ) : FullDoubleIntegers D w prime htwo N →+* ℂ_[prime] where
  toFun x := originalClosureCompleted D w prime (val x)
  map_zero' := by simp only [val, ZeroMemClass.coe_zero, map_zero]
  map_one' := by simp only [val_one, map_one]
  map_add' x y := by simp only [val, AddMemClass.coe_add, map_add]
  map_mul' x y := by simp only [val_mul, map_mul]

/-- Integrality, not a manufactured complete/Noetherian instance, gives the bound. -/
theorem fullCoefficientHom_mem (N : ℕ) (x : FullDoubleIntegers D w prime htwo N) :
    fullCoefficientHom D w prime htwo N x ∈ (NormedField.valuation (K := ℂ_[prime])).integer := by
  have hx : IsIntegral (Integers D w) (val x : Ωw D w) :=
    x.property.map ((fullDoubleSourceField D w prime htwo N).val.restrictScalars (Integers D w))
  have ht : IsIntegral (CompletedIntegers prime) (originalClosureCompleted D w prime (val x)) :=
    IsIntegral.map_of_comp_eq (originalIntegerMap D w prime)
      (originalClosureCompleted D w prime) (coefficient_base_square D w prime) hx
  exact ((Valuation.integer.integers (NormedField.valuation (K := ℂ_[prime]))).isIntegral_iff_v_le_one).mp ht

/-- Honest full-radical coefficient map; no formal completion of its source is asserted. -/
def fullCoefficientMap (N : ℕ) : FullDoubleIntegers D w prime htwo N →+* CompletedIntegers prime :=
  (fullCoefficientHom D w prime htwo N).codRestrict
    (NormedField.valuation (K := ℂ_[prime])).integer (fullCoefficientHom_mem D w prime htwo N)

theorem fullCoefficientMap_val (N : ℕ) (x : FullDoubleIntegers D w prime htwo N) :
    (fullCoefficientMap D w prime htwo N x : ℂ_[prime]) =
      originalClosureCompleted D w prime (val x) := rfl

/-- The full-radical coefficient map extends the SAME original integer map. -/
theorem fullCoefficientMap_base (N : ℕ) (a : Integers D w) :
    fullCoefficientMap D w prime htwo N (algebraMap (Integers D w) _ a) =
      originalIntegerMap D w prime a := by
  apply Subtype.ext
  change originalClosureCompleted D w prime (algebraMap (Integers D w) (Ωw D w) a) =
    (originalIntegerMap D w prime a : ℂ_[prime])
  exact (RingHom.congr_fun (coefficient_base_square D w prime) a).symm

variable (hb : Iut.IsBadK D w)

/-- The SAME transported coherent source root has the literal original native Tate power. -/
theorem transportedRoot_native_power {N : ℕ} (hN : 0 < N) :
    transportedRoot D w prime htwo hb N ^ N =
      (((originalParameter D htwo prime w : (completionImage prime w)ˣ) : completionImage prime w) :
        PadicAlgCl prime) := by
  rw [transportedRoot_pow D w prime htwo hb hN, map_pow]
  have hp : originalClosureEmbedding D w prime
      (algebraMap (Integers D w) (Ωw D w) (parameter D w htwo hb)) =
      completionEmbedding prime w (Iut.qrootOf D w) := by
    change originalClosureEmbedding D w prime
      (algebraMap (Kw D w) (Ωw D w) (Iut.qrootOf D w)) = _
    exact (originalClosureEmbedding D w prime).commutes (Iut.qrootOf D w)
  rw [hp, ← map_pow]
  rfl

/-- Actual finite source K_(2N) embeds in the FULL original doubled constants.
Both coherent root and every mu_(2N) element are retained; no field equality is assumed. -/
theorem finiteField_le_full (N : ℕ+) :
    SourceField D w htwo hb ⟨2 * (N : ℕ), Nat.mul_pos two_pos N.pos⟩ ≤
      fullDoubleSourceField D w prime htwo (N : ℕ) := by
  change Kfield (Kw D w) (rts (parameter D w htwo hb) (2*D.ℓ) (Ωw D w)) (2*(N:ℕ)) ≤ _
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rcases hx with rfl | hx
  · change transportedRoot D w prime htwo hb (2*(N:ℕ)) ∈
      originalDoubleRadicalField D htwo prime w (N:ℕ)
    apply (show originalTateField D htwo prime w (2*(N:ℕ)) ≤
      originalDoubleRadicalField D htwo prime w (N:ℕ) from le_sup_left)
    exact root_mem_tate prime (completionImage prime w) (originalParameter D htwo prime w)
      (2*(N:ℕ)) (Or.inl (transportedRoot_native_power D w prime htwo hb
        (Nat.mul_pos two_pos N.pos)))
  · change originalClosureEmbedding D w prime x ∈ originalDoubleRadicalField D htwo prime w (N:ℕ)
    apply (show originalTateField D htwo prime w (2*(N:ℕ)) ≤
      originalDoubleRadicalField D htwo prime w (N:ℕ) from le_sup_left)
    apply root_mem_tate prime (completionImage prime w) (originalParameter D htwo prime w) (2*(N:ℕ))
    right
    rw [← map_pow, hx, map_one]

/-- Literal integral inclusion; no full-radical finiteness/completeness is needed. -/
def finiteIntegerMap (N : ℕ+) :
    SourceIntegers D w htwo hb ⟨2 * (N : ℕ), Nat.mul_pos two_pos N.pos⟩ →+*
      FullDoubleIntegers D w prime htwo (N : ℕ) :=
  GateASourceConstants.incl (finiteField_le_full D w prime htwo hb N)

/-- The finite source and full radical coefficient maps agree in the SAME Cp integers. -/
theorem finiteIntegerMap_coefficient (N : ℕ+)
    (a : SourceIntegers D w htwo hb ⟨2 * (N : ℕ), Nat.mul_pos two_pos N.pos⟩) :
    fullCoefficientMap D w prime htwo (N : ℕ) (finiteIntegerMap D w prime htwo hb N a) =
      coefficientMap D w prime htwo hb ⟨2 * (N : ℕ), Nat.mul_pos two_pos N.pos⟩ a := by
  apply Subtype.ext
  rw [fullCoefficientMap_val, coefficientMap_val]
  exact congrArg (originalClosureCompleted D w prime)
    (val_incl (finiteField_le_full D w prime htwo hb N) a)

end Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.fullDoubleSourceField
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.fullDoubleSourceField_mem
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.fullDoubleSourceField_native_surjective
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.fullCoefficientHom
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.fullCoefficientHom_mem
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.fullCoefficientMap
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.fullCoefficientMap_val
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.fullCoefficientMap_base
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.transportedRoot_native_power
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.finiteField_le_full
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.finiteIntegerMap
#print axioms Iut.SourceFaithful.GateANativeThetaOriginalRadicalCoefficientMap.finiteIntegerMap_coefficient
