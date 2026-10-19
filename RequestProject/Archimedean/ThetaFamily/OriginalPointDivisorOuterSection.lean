import RequestProject.Archimedean.AlgebraicFibres
import RequestProject.Archimedean.ThetaFamily.OriginalIdealComplementFrame
import RequestProject.Archimedean.ThetaFamily.OriginalTensorGlobalFrames

/-!
# The canonical outer section of the original complex-fibre divisor line

The module sheaf here lives on
`complexFibre C sigma`, not on the arithmetic scheme `C.X`.

The orientation is literally `dual(I_q) tensor I_p`, namely `O(q-p)`.
Each factor frame is constructed from the original inclusion on the
complement of the two actual point supports. The tensor section itself and
its restriction normalization are constructed below. The next owner,
OriginalPointDivisorOuterFrame, proves the tensor frame using genuine local
rank one of the two factors; no tensor-frame premise is introduced.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion.OffSupportSections
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (p q : ComplexRationalPoint C σ)

local notation "X" => complexFibre C σ

/-- The original complex-fibre module sheaf, with the `q-p` orientation. -/
def originalPointDivisorLine : Scheme.Modules X :=
  sheafTensor (Scheme.Modules.dual q.val.ker.toModules) p.val.ker.toModules

/-- The actual scheme open outside the two original point-ideal supports. -/
def originalPointDivisorOuterOpen : (X).Opens :=
  complementOpen q.val.ker.subschemeι ⊓ complementOpen p.val.ker.subschemeι

/-- This is exactly the complement of the two actual point images. Closedness
of each point follows from its original section property. -/
theorem originalPointDivisorOuterOpen_mem_iff (x : X) :
    x ∈ originalPointDivisorOuterOpen C σ p q ↔
      x ∉ Set.range q.val ∧ x ∉ Set.range p.val := by
  letI : IsClosedImmersion p.val :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id (complexFibreMap C σ) p.val p.property
  letI : IsClosedImmersion q.val :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id (complexFibreMap C σ) q.val q.property
  change (x ∉ Set.range q.val.ker.subschemeι ∧ x ∉ Set.range p.val.ker.subschemeι) ↔ _
  rw [q.val.ker.range_subschemeι, p.val.ker.range_subschemeι,
    Scheme.Hom.support_ker, Scheme.Hom.support_ker,
    q.val.isClosedEmbedding.isClosed_range.closure_eq,
    p.val.isClosedEmbedding.isClosed_range.closure_eq]

/-- The fixed ideal factor is the inverse image of one under its literal
inclusion. There is no supplied fixed-point frame. -/
def originalPointDivisorOuterFixed :
    Γ(p.val.ker.toModules, originalPointDivisorOuterOpen C σ p q) :=
  originalIdealComplementSection p.val.ker
    (originalPointDivisorOuterOpen C σ p q) inf_le_right

theorem originalPointDivisorOuterFixed_inclusion :
    p.val.ker.toModulesι.app (originalPointDivisorOuterOpen C σ p q)
      (originalPointDivisorOuterFixed C σ p q) =
        (1 : Γ(X, originalPointDivisorOuterOpen C σ p q)) :=
  originalIdealComplementSection_inclusion p.val.ker
    (originalPointDivisorOuterOpen C σ p q) inf_le_right

theorem originalPointDivisorOuterFixed_isFrame :
    Scheme.Modules.IsFrameOn (originalPointDivisorOuterFixed C σ p q)
      (originalPointDivisorOuterOpen C σ p q) :=
  originalIdealComplementSection_isFrame p.val.ker
    (originalPointDivisorOuterOpen C σ p q) inf_le_right

/-- The moving dual factor is the literal original ideal inclusion viewed
as a local-Hom section. There is no supplied moving-point frame. -/
def originalPointDivisorOuterMovingDual :
    Γ(Scheme.Modules.dual q.val.ker.toModules, originalPointDivisorOuterOpen C σ p q) :=
  originalModuleHomSection q.val.ker.toModulesι (originalPointDivisorOuterOpen C σ p q)

theorem originalPointDivisorOuterMovingDual_isFrame :
    Scheme.Modules.IsFrameOn (originalPointDivisorOuterMovingDual C σ p q)
      (originalPointDivisorOuterOpen C σ p q) := by
  change Scheme.Modules.IsFrameOn
    (originalModuleHomSection q.val.ker.toModulesι (originalPointDivisorOuterOpen C σ p q)) _
  rw [originalIdealComplementDualSection q.val.ker
    (originalPointDivisorOuterOpen C σ p q) inf_le_left]
  exact Scheme.Modules.isFrameOn_dualFrame _
    (originalIdealComplementSection_isFrame q.val.ker
      (originalPointDivisorOuterOpen C σ p q) inf_le_left)

/-- The moving inclusion-dual pairs to one with the canonically constructed
moving ideal frame. -/
theorem originalPointDivisorOuterMovingDual_eval :
    Scheme.Modules.localHomEval (originalPointDivisorOuterMovingDual C σ p q)
      (originalIdealComplementSection q.val.ker
        (originalPointDivisorOuterOpen C σ p q) inf_le_left) =
          (1 : Γ(X, originalPointDivisorOuterOpen C σ p q)) :=
  originalIdealComplementSection_inclusion q.val.ker
    (originalPointDivisorOuterOpen C σ p q) inf_le_left

/-- The canonical outer section of the original `O(q-p)` module sheaf. -/
def originalPointDivisorOuterSection :
    Γ(originalPointDivisorLine C σ p q, originalPointDivisorOuterOpen C σ p q) :=
  sheafTensorSection _ _ (originalPointDivisorOuterOpen C σ p q)
    (originalPointDivisorOuterMovingDual C σ p q ⊗ₜ[Γ(X, originalPointDivisorOuterOpen C σ p q)]
      originalPointDivisorOuterFixed C σ p q)

/-- Restriction preserves the canonical fixed-factor inclusion normalization,
so it recovers the canonical complement section on every smaller open. -/
theorem originalPointDivisorOuterFixed_restrict (V : (X).Opens)
    (hV : V ≤ originalPointDivisorOuterOpen C σ p q) :
    p.val.ker.toModules.presheaf.map (homOfLE hV).op
      (originalPointDivisorOuterFixed C σ p q) =
        originalIdealComplementSection p.val.ker V (hV.trans inf_le_right) := by
  letI := originalIdealInclusion_isIso_offSupport p.val.ker V (hV.trans inf_le_right)
  apply (ConcreteCategory.bijective_of_isIso (p.val.ker.toModulesι.app V)).1
  rw [originalIdealComplementSection_inclusion]
  exact originalIdealComplementSection_restrict_inclusion p.val.ker
    (originalPointDivisorOuterOpen C σ p q) V inf_le_right hV

/-- Every restriction retains the same original inclusion-dual and canonical
fixed factor; the actual sheafification-unit tensor is unchanged. -/
theorem originalPointDivisorOuterSection_restrict (V : (X).Opens)
    (hV : V ≤ originalPointDivisorOuterOpen C σ p q) :
    (originalPointDivisorLine C σ p q).presheaf.map (homOfLE hV).op
      (originalPointDivisorOuterSection C σ p q) =
        sheafTensorSection (Scheme.Modules.dual q.val.ker.toModules) p.val.ker.toModules V
          (originalModuleHomSection q.val.ker.toModulesι V ⊗ₜ[Γ(X, V)]
            originalIdealComplementSection p.val.ker V (hV.trans inf_le_right)) := by
  change (sheafTensor (Scheme.Modules.dual q.val.ker.toModules) p.val.ker.toModules).presheaf.map
    (homOfLE hV).op
      (sheafTensorSection _ _ (originalPointDivisorOuterOpen C σ p q)
        (originalPointDivisorOuterMovingDual C σ p q ⊗ₜ[Γ(X, originalPointDivisorOuterOpen C σ p q)]
          originalPointDivisorOuterFixed C σ p q)) = _
  rw [originalTensorSection_restrict, originalPointDivisorOuterFixed_restrict]
  change sheafTensorSection _ _ V
    (((Scheme.Modules.localHom q.val.ker.toModules (SheafOfModules.unit (X).ringCatSheaf)).presheaf.map
      (homOfLE hV).op (originalModuleHomSection q.val.ker.toModulesι
        (originalPointDivisorOuterOpen C σ p q))) ⊗ₜ[Γ(X, V)] _) = _
  rw [originalModuleHomSection_restrict]
  rfl


end ArithCoh.Archimedean.ThetaFamily
