import GateBLocalRationalCoricAction

/-! Root saturation in the independent local pseudo-monoid. No assertion
that the product of arbitrary two coric roots is coric is made. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u
namespace Iut.SourceFaithful.GateBLocalCoricRoots
open Iut.Anabelian NumberField
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open ActualOriginalAllLogDiagramVerticesCoric
open LocalSourceAssemblyOriginalFunctionClosure GateBCompletedCoreNormalization
open GateBLocalCoricPredicate GateBLocalRationalCoricAction
variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (c : CoarseCoordinate h27 D S)
  (w : FinitePlace (WholeField D))
include h27
local notation "Ω" => FunctionClosure h27 D w

theorem kappa_one : LocalKappaCoric h27 D S c w 1 := by
  simpa only [map_one] using GateBLocalCoricPreservation.kappaCoric_localization
    h27 D S c w 1 (ActualOriginalAllLogDiagramVerticesCoric.kappaCoric_one h27 D S c)

/-- All cyclotomic choices in the native closure remain present. -/
theorem torsion_local {x : Ω} (hx : IsOfFinOrder x) :
    LocalInfinityCoric h27 D S c w x := by
  obtain ⟨n,hn,he⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  exact ⟨n,hn,1,kappa_one h27 D S c w,he⟩

/-- Galois action respects precisely the existing partial-product relation. -/
theorem action_product (σ : NativeRationalGalois h27 D w)
    {x y z : LocalCoricRoots h27 D S c w} (h : localCoricProduct h27 D S c w x y z) :
    localCoricProduct h27 D S c w (localCoricAction h27 D S c w σ x)
      (localCoricAction h27 D S c w σ y) (localCoricAction h27 D S c w σ z) := by
  change σ x.val * σ y.val = σ z.val
  rw [← map_mul,h]

theorem kappa_ne_zero {x : Ω} (hx : LocalKappaCoric h27 D S c w x) : x ≠ 0 := by
  obtain ⟨N,Q,hN,hQ,_,rfl,_⟩ := hx
  apply div_ne_zero
  · intro hz
    apply hN
    apply (chart h27 D S c w).symm.injective
    apply completedCoreValue_injective h27 D S w
    simpa only [map_zero] using hz
  · intro hz
    apply hQ
    apply (chart h27 D S c w).symm.injective
    apply completedCoreValue_injective h27 D S w
    simpa only [map_zero] using hz

theorem infinity_ne_zero {x : Ω} (hx : LocalInfinityCoric h27 D S c w x) : x ≠ 0 := by
  obtain ⟨n,hn,f,hf,he⟩ := hx
  intro hx
  have hf0 := kappa_ne_zero h27 D S c w hf
  apply hf0
  rw [← he,hx,zero_pow (Nat.ne_of_gt hn)]

/-- EVERY root choice is retained, with its literal power equation. -/
theorem root_saturated {x y : Ω} (hx : LocalInfinityCoric h27 D S c w x)
    {n : ℕ} (hn : 0 < n) (hy : y ^ n = x) : LocalInfinityCoric h27 D S c w y := by
  obtain ⟨m,hm,f,hf,he⟩ := hx
  refine ⟨n*m,Nat.mul_pos hn hm,f,hf,?_⟩
  rw [pow_mul,hy,he]

/-- Divisibility is derived in the actual original algebraic closure. -/
theorem exists_root (x : LocalCoricRoots h27 D S c w) {n : ℕ} (hn : 0 < n) :
    ∃ y : LocalCoricRoots h27 D S c w, y.val ^ n = x.val := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq x.val hn
  exact ⟨⟨y,root_saturated h27 D S c w x.property hn hy⟩,hy⟩

end Iut.SourceFaithful.GateBLocalCoricRoots
#print axioms Iut.SourceFaithful.GateBLocalCoricRoots.infinity_ne_zero
#print axioms Iut.SourceFaithful.GateBLocalCoricRoots.root_saturated
#print axioms Iut.SourceFaithful.GateBLocalCoricRoots.exists_root

#print axioms Iut.SourceFaithful.GateBLocalCoricRoots.torsion_local
#print axioms Iut.SourceFaithful.GateBLocalCoricRoots.action_product
