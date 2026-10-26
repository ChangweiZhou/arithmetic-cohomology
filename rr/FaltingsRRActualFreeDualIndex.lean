import FaltingsRRActualDualBoundaryIndex
import FaltingsRRVerticalFreeDualNaturality
import Mathlib.GroupTheory.OrderOfElement

/- The already proved actual O_K boundary index
identity is applied to an injective cohomology map itself. Its finite cokernel
makes its saturation all of the target. No new norm or transpose theorem. -/
noncomputable section
set_option autoImplicit false
open NumberField ArithCoh.Faltings.ActualRR
open scoped nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction

section FiniteTorsion
variable {R T : Type*} [CommRing R] [IsDomain R] [CharZero R]
  [AddCommGroup T] [Module R T] [Finite T]

/-- A finite actual O_K-module is torsion; the annihilator is its own group order. -/
theorem actualFiniteModule_isTorsion : Module.IsTorsion R T := by
  intro x
  have hn : Nat.card T ≠ 0 := Nat.card_pos.ne'
  refine ⟨⟨(Nat.card T : R), mem_nonZeroDivisors_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr hn)⟩, ?_⟩
  change (Nat.card T : R) • x = 0
  simpa only [Nat.cast_smul_eq_nsmul] using (card_nsmul_eq_zero' (x := x))
end FiniteTorsion

variable {K M N : Type} [Field K] [NumberField K]
  [AddCommGroup M] [Module (𝓞 K) M] [AddCommGroup N] [Module (𝓞 K) N]
  [Module.Finite (𝓞 K) N] [Module.Projective (𝓞 K) N]
  (f : M →ₗ[𝓞 K] N) (hf : Function.Injective f)
  (hT : Module.IsTorsion (𝓞 K) (N ⧸ LinearMap.range f))

private def actualInjectiveRangeEquiv : M ≃ₗ[𝓞 K] LinearMap.range f :=
  LinearEquiv.ofBijective f.rangeRestrict ⟨
    fun x y h => hf (congrArg Subtype.val h), by
      rintro ⟨y, x, hxy⟩
      exact ⟨x, Subtype.ext hxy⟩⟩

private def actualFiniteSaturationEquiv
    (hT : Module.IsTorsion (𝓞 K) (N ⧸ LinearMap.range f)) :
    saturatedBoundaries f ≃ₗ[𝓞 K] N :=
  LinearEquiv.ofBijective (saturatedBoundaries f).subtype
    ⟨Subtype.val_injective, by
      intro y
      refine ⟨⟨y, ?_⟩, rfl⟩
      change (LinearMap.range f).mkQ y ∈
        Submodule.torsion (𝓞 K) (N ⧸ LinearMap.range f)
      exact (Submodule.mem_torsion_iff _).mpr
        (hT (x := (LinearMap.range f).mkQ y))⟩

private theorem actualFullBoundary_range :
    LinearMap.range (actualBoundaryInclusion f) = boundariesInsideSaturation f := by
  ext x
  constructor
  · rintro ⟨b, rfl⟩
    exact b.property
  · intro hx
    exact ⟨⟨x.val, hx⟩, Subtype.ext rfl⟩

include hf hT in
/-- Actual finite-index equality for an injective map, with no supplied basis
or determinant. It is precisely the proved B→Bsat result with Bsat=N. -/
theorem actualInjectiveTorsionCokernel_dual_card :
    Nat.card (Module.Dual (𝓞 K) M ⧸ LinearMap.range f.dualMap) =
      Nat.card (N ⧸ LinearMap.range f) := by
  let eB := actualInjectiveRangeEquiv f hf
  let eS := actualFiniteSaturationEquiv f hT
  let c := actualCokernelEquivOfSquare f (actualBoundaryInclusion f)
    eB eS.symm (by
      intro x
      apply eS.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl)
  let cD := actualCokernelEquivOfSquare (actualBoundaryInclusion f).dualMap f.dualMap
    eS.dualMap.symm eB.dualMap (by
      intro φ
      apply LinearMap.ext
      intro x
      change φ (actualBoundaryInclusion f (eB x)) = φ (eS.symm (f x))
      congr 1
      apply eS.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl)
  calc
    _ = Nat.card (Module.Dual (𝓞 K) (LinearMap.range f) ⧸
        LinearMap.range (actualBoundaryInclusion f).dualMap) :=
      (Nat.card_congr cD.toEquiv).symm
    _ = Nat.card (saturatedBoundaries f ⧸ boundariesInsideSaturation f) :=
      actualBoundary_dual_card_eq f
    _ = Nat.card (saturatedBoundaries f ⧸ LinearMap.range (actualBoundaryInclusion f)) := by
      rw [actualFullBoundary_range]
    _ = _ := (Nat.card_congr c.toEquiv).symm

include hf in
/-- The finite free-cohomology image-index application needed by the native
Cartier rows. The ordinary dual remains over O_K throughout. -/
theorem actualInjectiveFiniteCokernel_dual_card [Finite (N ⧸ LinearMap.range f)] :
    Nat.card (Module.Dual (𝓞 K) M ⧸ LinearMap.range f.dualMap) =
      Nat.card (N ⧸ LinearMap.range f) :=
  actualInjectiveTorsionCokernel_dual_card f hf actualFiniteModule_isTorsion

end ArithCoh.Faltings.RiemannRochConstruction

/- Exact arithmetic index theorem type and transitive axiom audits. -/
#print ArithCoh.Faltings.RiemannRochConstruction.actualInjectiveTorsionCokernel_dual_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInjectiveTorsionCokernel_dual_card
#print ArithCoh.Faltings.RiemannRochConstruction.actualInjectiveFiniteCokernel_dual_card
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualInjectiveFiniteCokernel_dual_card
