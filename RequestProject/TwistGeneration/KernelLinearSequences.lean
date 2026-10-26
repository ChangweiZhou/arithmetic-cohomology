module

public import RequestProject.TwistGeneration.KernelSequences
public import RequestProject.BaseLinear.SchemeAction
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import RequestProject.TwistGeneration.KernelLinearSequencesCore

/-! Canonical base-ring linearity of the actual kernel cohomology sequence.
The maps are Mathlib's actual `H'` and Ext connecting maps, upgraded using the
existing structure-ring action and naturality of the actual extension class. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh

local instance kernelLinearHasSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasSheafify J AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := J) (D := AddCommGrpCat.{u})
local instance kernelLinearHasWeakSheafify {C : Type u} [Category.{u} C]
    (J : GrothendieckTopology C) : HasWeakSheafify J AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint
local instance kernelLinearAbGrothendieck : IsGrothendieckAbelian.{u} AddCommGrpCat.{u} :=
  IsGrothendieckAbelian.of_equivalence
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv (ULift.ringEquiv (R := ℤ))).symm.trans
      (forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat.{u}).asEquivalence)
local instance kernelLinearHasExt (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u}) := inferInstance

namespace ArithCoh.TwistGeneration
variable {X : Scheme.{u}} {R : Type u} [CommRing R]
  (φ : R →+* Γ(X, ⊤))

@[simp] lemma cohomologyLinearMap_apply {M N : X.Modules} (g : M ⟶ N) (q : ℕ)
    (x : HR φ M q) :
    cohomologyLinearMap φ g q x = H'map ((moduleSheafToAb X).map g) q ⊤ x := rfl

variable {E F : X.Modules} (f : E ⟶ F)

@[simp] lemma kernelConnectingLinearMap_apply [Epi f] (q : ℕ) (x : HR φ F q) :
    kernelConnectingLinearMap φ f q x = kernelConnecting f q ⊤ x := rfl

/-- Faithful exact forgetting reflects exactness of the same composable arrows. -/
private theorem moduleSequence_exact_of_forget {n : ℕ}
    (S : ComposableArrows (ModuleCat.{u} R) n)
    (h : ComposableArrows.Exact (S ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})) : S.Exact := by
  let G := forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}
  have hS : S.IsComplex := by
    constructor
    intro i hi
    apply G.map_injective
    rw [G.map_comp, G.map_zero]
    exact h.toIsComplex.zero i hi
  refine ⟨hS, fun i hi => ?_⟩
  apply ((S.sc hS i).exact_map_iff_of_faithful G).mp
  exact h.exact i hi

end ArithCoh.TwistGeneration
