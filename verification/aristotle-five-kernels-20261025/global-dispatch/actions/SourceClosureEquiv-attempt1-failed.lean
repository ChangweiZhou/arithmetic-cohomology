import GateANativeThetaSourceClosureMap

/-! SOURCE-ONLY DRAFT. Upgrade the ONE retained original closure embedding
by proving it bijective; no new lift or root is chosen. This is the bridge
needed for honest original/native Galois conjugation, not an assumed
Galois-equivariance of the chosen embedding. -/
noncomputable section
namespace Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualLocalFieldRealization
open GateANativeThetaSourceClosureMap GateASourceConstTower.Actual
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]

local instance completionPadicAlgebra : Algebra ℚ_[prime] (Kw D w) :=
  padicAlgebra (Fact.out : residueChar w = (prime : ℕ))
local instance nativeKwAlgebra : Algebra (Kw D w) (PadicAlgCl prime) :=
  (completionEmbedding prime w).toRingHom.toAlgebra
local instance nativeBaseTower : IsScalarTower ℚ_[prime] (Kw D w) (PadicAlgCl prime) :=
  IsScalarTower.of_algebraMap_eq fun x => ((completionEmbedding prime w).commutes x).symm

/-- Native algebraicity is over the retained original completion map. -/
theorem native_algebraic : Algebra.IsAlgebraic (Kw D w) (PadicAlgCl prime) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[prime]) (Kw D w)

local instance nativeOriginalClosureAlgebra : Algebra (Ωw D w) (PadicAlgCl prime) :=
  (originalClosureEmbedding D w prime).toRingHom.toAlgebra
local instance originalClosureTower : IsScalarTower (Kw D w) (Ωw D w) (PadicAlgCl prime) :=
  IsScalarTower.of_algebraMap_eq fun x => ((originalClosureEmbedding D w prime).commutes x).symm

/-- The SAME retained lift is onto, because the target remains algebraic
and the source is the actual algebraically closed original source. -/
theorem retained_bijective : Function.Bijective (originalClosureEmbedding D w prime) := by
  letI : Algebra.IsAlgebraic (Kw D w) (PadicAlgCl prime) := native_algebraic D w prime
  letI : Algebra.IsAlgebraic (Ωw D w) (PadicAlgCl prime) :=
    Algebra.IsAlgebraic.tower_top (K := Kw D w) (Ωw D w)
  apply IsAlgClosed.ringHom_bijective_of_isIntegral (originalClosureEmbedding D w prime).toRingHom
  change (algebraMap (Ωw D w) (PadicAlgCl prime)).IsIntegral
  rw [RingHom.algebraMap_isIntegral_iff]
  infer_instance

/-- Upgrade the retained map; this does not select a second embedding. -/
def retainedEquiv : Ωw D w ≃ₐ[Kw D w] PadicAlgCl prime :=
  AlgEquiv.ofBijective (originalClosureEmbedding D w prime) (retained_bijective D w prime)

@[simp] theorem retainedEquiv_apply (x : Ωw D w) :
    retainedEquiv D w prime x = originalClosureEmbedding D w prime x := rfl

/-- Honest conjugated source action, as opposed to declaring the lift
Galois-equivariant. The later fieldRange identification is still explicit. -/
def conjugated (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) :
    PadicAlgCl prime ≃ₐ[Kw D w] PadicAlgCl prime :=
  (retainedEquiv D w prime).autCongr σ

theorem conjugated_on_image (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (x : Ωw D w) :
    conjugated D w prime σ (originalClosureEmbedding D w prime x) =
      originalClosureEmbedding D w prime (σ x) := by
  change retainedEquiv D w prime (σ ((retainedEquiv D w prime).symm (retainedEquiv D w prime x))) =
    retainedEquiv D w prime (σ x)
  rw [AlgEquiv.symm_apply_apply]

/-- The source action transports the literal existing all-N root system. -/
theorem conjugated_root (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)
    (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) (N : ℕ) :
    conjugated D w prime σ (transportedRoot D w prime htwo hw N) =
      originalClosureEmbedding D w prime
        (σ (GateASourceConstants.rts (parameter D w htwo hw) (2*D.ℓ) (Ωw D w) N)) :=
  conjugated_on_image D w prime σ _

/-- The conjugated source automorphism fixes the actual retained native
completionImage, so it is an element of the existing native GK. -/
def conjugatedNative (σ : Ωw D w ≃ₐ[Kw D w] Ωw D w) :
    PadicAlgCl prime ≃ₐ[completionImage prime w] PadicAlgCl prime := by
  refine AlgEquiv.ofRingEquiv (f := (conjugated D w prime σ).toRingEquiv) ?_
  intro x
  let y := (completionImageEquiv prime w).symm x
  have hy : completionEmbedding prime w y = (x : PadicAlgCl prime) := by
    exact congrArg (fun z : completionImage prime w => (z : PadicAlgCl prime))
      ((completionImageEquiv prime w).apply_symm_apply x)
  change conjugated D w prime σ (x : PadicAlgCl prime) = (x : PadicAlgCl prime)
  rw [← hy]
  exact (conjugated D w prime σ).commutes y

/-- The actual conjugation preserves group multiplication, with no
claimed equality of independently selected closure actions. -/
theorem conjugatedNative_mul (σ τ : Ωw D w ≃ₐ[Kw D w] Ωw D w) :
    conjugatedNative D w prime (σ*τ) =
      conjugatedNative D w prime σ * conjugatedNative D w prime τ := by
  apply AlgEquiv.ext
  intro x
  exact congrArg (fun f : PadicAlgCl prime ≃ₐ[Kw D w] PadicAlgCl prime => f x)
    ((retainedEquiv D w prime).autCongr.map_mul σ τ)

end Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv
#print axioms Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv.native_algebraic
#print axioms Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv.retained_bijective
#print axioms Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv.retainedEquiv_apply
#print axioms Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv.conjugated_on_image
#print axioms Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv.conjugated_root

#print axioms Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv.conjugatedNative
#print axioms Iut.SourceFaithful.GateACanonicalActionSourceClosureEquiv.conjugatedNative_mul
