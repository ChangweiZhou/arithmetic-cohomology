module

public import RequestProject.TwistGeneration.KernelSequences
public import RequestProject.BaseLinear.SchemeActionCore
public import RequestProject.BaseLinear.ExtClassNaturalityCore
public import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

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

/-- Canonical base multiplication commutes with every actual module-sheaf map. -/
theorem module_baseAct_naturality {M N : X.Modules} (g : M ⟶ N) (r : R) :
    baseAct φ M r ≫ (moduleSheafToAb X).map g =
      (moduleSheafToAb X).map g ≫ baseAct φ N r := by
  apply Sheaf.hom_ext
  ext U s
  change Γ(M, U.unop) at s
  change g.app U.unop (baseSec φ U.unop r • s) =
    baseSec φ U.unop r • g.app U.unop s
  exact g.app_smul _ _

/-- The map on actual cohomology induced by a module-sheaf map is base-linear,
on every open, for the existing canonical action. -/
def cohomologyLinearMapOn {M N : X.Modules} (g : M ⟶ N) (q : ℕ) (U : X.Opens) :
    RH (baseAction φ M) q U →ₗ[R] RH (baseAction φ N) q U where
  toFun := H'map ((moduleSheafToAb X).map g) q U
  map_add' := map_add _
  map_smul' r x := by
    change H'map ((moduleSheafToAb X).map g) q U (H'map (baseAct φ M r) q U x) =
      H'map (baseAct φ N r) q U (H'map ((moduleSheafToAb X).map g) q U x)
    rw [← H'map_comp, ← H'map_comp, module_baseAct_naturality]

/-- The same induced map on the existing canonical `HR` objects. -/
abbrev cohomologyLinearMap {M N : X.Modules} (g : M ⟶ N) (q : ℕ) :
    HR φ M q →ₗ[R] HR φ N q := cohomologyLinearMapOn φ g q ⊤

@[simp] lemma cohomologyLinearMap_apply {M N : X.Modules} (g : M ⟶ N) (q : ℕ)
    (x : HR φ M q) :
    cohomologyLinearMap φ g q x = H'map ((moduleSheafToAb X).map g) q ⊤ x := rfl

variable {E F : X.Modules} (f : E ⟶ F)

/-- Multiplication by a base scalar is an actual endomorphism of the actual
abelian kernel short complex, with its three canonical component actions. -/
def abelianKernelScalar (r : R) : abelianKernelSequence f ⟶ abelianKernelSequence f where
  τ₁ := baseAct φ (kernel f) r
  τ₂ := baseAct φ E r
  τ₃ := baseAct φ F r
  comm₁₂ := module_baseAct_naturality φ (kernel.ι f) r
  comm₂₃ := module_baseAct_naturality φ f r

/-- The connecting map is linear by naturality of the actual Ext extension
class under the scalar endomorphism of the short exact sequence. -/
def kernelConnectingLinearMapOn [Epi f] (q : ℕ) (U : X.Opens) :
    RH (baseAction φ F) q U →ₗ[R] RH (baseAction φ (kernel f)) (q + 1) U where
  toFun := kernelConnecting f q U
  map_add' := map_add _
  map_smul' r x := by
    let hS := abelianKernelSequence_shortExact f
    change (x.comp (Abelian.Ext.mk₀ (baseAct φ F r)) (add_zero q)).comp hS.extClass rfl =
      (x.comp hS.extClass rfl).comp (Abelian.Ext.mk₀ (baseAct φ (kernel f) r))
        (add_zero (q + 1))
    have h := extClass_naturality hS hS (abelianKernelScalar φ f r)
    change hS.extClass.comp (Abelian.Ext.mk₀ (baseAct φ (kernel f) r)) (add_zero 1) =
      (Abelian.Ext.mk₀ (baseAct φ F r)).comp hS.extClass (zero_add 1) at h
    rw [Abelian.Ext.comp_assoc_of_second_deg_zero,
      Abelian.Ext.comp_assoc_of_third_deg_zero, h]

/-- The actual connecting map on canonical global `HR` objects. -/
abbrev kernelConnectingLinearMap [Epi f] (q : ℕ) :
    HR φ F q →ₗ[R] HR φ (kernel f) (q + 1) := kernelConnectingLinearMapOn φ f q ⊤

@[simp] lemma kernelConnectingLinearMap_apply [Epi f] (q : ℕ) (x : HR φ F q) :
    kernelConnectingLinearMap φ f q x = kernelConnecting f q ⊤ x := rfl

/-- The same five actual arrows, now with their proved canonical base-linearity. -/
def kernelCohomologyLinearSequence [Epi f] (q : ℕ) :
    ComposableArrows (ModuleCat.{u} R) 5 :=
  ComposableArrows.mk₅ (ModuleCat.ofHom (cohomologyLinearMap φ (kernel.ι f) q))
    (ModuleCat.ofHom (cohomologyLinearMap φ f q))
    (ModuleCat.ofHom (kernelConnectingLinearMap φ f q))
    (ModuleCat.ofHom (cohomologyLinearMap φ (kernel.ι f) (q + 1)))
    (ModuleCat.ofHom (cohomologyLinearMap φ f (q + 1)))

/-- Forgetting only the scalar structure recovers Mathlib's actual Ext sequence. -/
theorem kernelCohomologyLinearSequence_forget [Epi f] (q : ℕ) :
    kernelCohomologyLinearSequence φ f q ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u} =
      kernelCohomologySequence f q ⊤ := by
  apply ComposableArrows.ext (fun i => by fin_cases i <;> rfl)
  intro i hi
  interval_cases i <;> simp only [eqToHom_refl, Category.id_comp, Category.comp_id] <;> rfl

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

/-- The linear sequence is exact because its underlying arrows are exactly
Mathlib's already-proved derived-functor sequence. -/
theorem kernelCohomologyLinearSequence_exact [Epi f] (q : ℕ) :
    (kernelCohomologyLinearSequence φ f q).Exact := by
  apply moduleSequence_exact_of_forget
  rw [kernelCohomologyLinearSequence_forget]
  exact kernelCohomologySequence_exact f q ⊤

end ArithCoh.TwistGeneration
