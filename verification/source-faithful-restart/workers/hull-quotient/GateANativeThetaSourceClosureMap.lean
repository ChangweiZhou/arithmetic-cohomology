import GateANativeThetaSourceIntegerMap
import GateASourceConstTower

/-!
UNVERIFIED DRAFT. Extend the retained ORIGINAL completion embedding ONCE
across the actual source algebraic closure, then transport the entire existing
coherent source root system. No roots are chosen independently at new levels.
-/
noncomputable section
namespace Iut.SourceFaithful.GateANativeThetaSourceClosureMap
open NumberField Iut.LocalConstruct ActualNativeTateBase ActualLocalFieldRealization
open GateANativeThetaSourceIntegerMap GateASourceConstants
open GateASourceConstTower.Actual
universe u
variable (D : Iut.InitialThetaData.{u}) (w : FinitePlace D.Kt)
  (prime : Nat.Primes) [Fact (residueChar w = prime)]

local instance completionPadicAlgebra : Algebra ℚ_[prime] (Iut.completionAt D.Kt w) :=
  padicAlgebra (Fact.out : residueChar w = (prime : ℕ))

local instance nativeAlgebra : Algebra (Kw D w) (PadicAlgCl prime) :=
  (completionEmbedding prime w).toRingHom.toAlgebra

/-- One actual extension, fixed for every source level and mark. -/
def originalClosureEmbedding : Ωw D w →ₐ[Kw D w] PadicAlgCl prime :=
  IsAlgClosed.lift

/-- Complete the SAME retained closure embedding. -/
def originalClosureCompleted : Ωw D w →+* ℂ_[prime] :=
  (algebraMap (PadicAlgCl prime) ℂ_[prime]).comp
    (originalClosureEmbedding D w prime).toRingHom

/-- The extension agrees with the retained original completion map. -/
theorem originalClosureCompleted_base (x : Kw D w) :
    originalClosureCompleted D w prime (algebraMap (Kw D w) (Ωw D w) x) =
      (completionEmbedding prime w x : ℂ_[prime]) := by
  exact congrArg (algebraMap (PadicAlgCl prime) ℂ_[prime])
    ((originalClosureEmbedding D w prime).commutes x)

variable (htwo : Iut.TwoTorsionRational D) (hw : Iut.IsBadK D w)

/-- Transport the literal root system already defining actualTower. -/
def transportedRoot (N : ℕ) : PadicAlgCl prime :=
  originalClosureEmbedding D w prime
    (rts (parameter D w htwo hw) (2 * D.ℓ) (Ωw D w) N)

theorem transportedRoot_pow {N : ℕ} (hN : 0 < N) :
    transportedRoot D w prime htwo hw N ^ N =
      originalClosureEmbedding D w prime
        ((algebraMap (Integers D w) (Ωw D w) (parameter D w htwo hw)) ^ (2 * D.ℓ)) := by
  rw [transportedRoot, ← map_pow, rts, qroot_pow _ _ hN]

theorem transportedRoot_compat {N M : ℕ} (hN : 0 < N) (h : N ∣ M) (hM : 0 < M) :
    transportedRoot D w prime htwo hw M ^ (M / N) =
      transportedRoot D w prime htwo hw N := by
  unfold transportedRoot
  rw [← map_pow, rts, qroot_compat _ _ hN h hM]

/-- At the original marked level the prescribed root is retained. -/
theorem transportedRoot_original :
    transportedRoot D w prime htwo hw (2 * D.ℓ) =
      originalClosureEmbedding D w prime
        (algebraMap (Integers D w) (Ωw D w) (parameter D w htwo hw)) := by
  unfold transportedRoot rts
  rw [qroot_at _ (twoEll_pos D)]

end Iut.SourceFaithful.GateANativeThetaSourceClosureMap
#print axioms Iut.SourceFaithful.GateANativeThetaSourceClosureMap.originalClosureEmbedding
#print axioms Iut.SourceFaithful.GateANativeThetaSourceClosureMap.originalClosureCompleted
#print axioms Iut.SourceFaithful.GateANativeThetaSourceClosureMap.originalClosureCompleted_base
#print axioms Iut.SourceFaithful.GateANativeThetaSourceClosureMap.transportedRoot
#print axioms Iut.SourceFaithful.GateANativeThetaSourceClosureMap.transportedRoot_pow
#print axioms Iut.SourceFaithful.GateANativeThetaSourceClosureMap.transportedRoot_compat
#print axioms Iut.SourceFaithful.GateANativeThetaSourceClosureMap.transportedRoot_original
