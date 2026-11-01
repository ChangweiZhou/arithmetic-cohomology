import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalIteratedInsertion
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleFinite
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Pushforward of the ACTUAL original ordered universal double-point sheaves

The genuine relative ordered curve π:T→B has two tautological
sections s1,s2:B→T.  The actual original double subscheme
i:D→T is finite over B under d=i≫π, with true lifted
sections j1,j2:B→D.

To build the desired base extension
  0→s2^*I1→d_*O_D→O_B→0,
one must identify the pushforward of BOTH actual geometric
supported quotient terms with their honest base sheaves.
The identity π∘s_i=id_B is a SCHEME MORPHISM equality, not
a formal scalar identity.  Pinned Mathlib gives the canonical
pushforward-composition, congruence, and identity isomorphisms.

This file constructs:

* π_*(s1_*F) ≅ F and π_*(s2_*F) ≅ F, for every real B-module F;
* the receiving term of each actual second-stage insertion,
  pushed to B, is exactly its intrinsic pullback line
  s2^*I1 (respectively s1^*I2), by a CANONICAL isomorphism;
* π_*(i_*O_D) ≅ d_*O_D from the true original double
  immersion and the actual relative finite morphism.

These are genuine isomorphisms of SHEAF MODULES ON B, not just
finite-dimensional vector-space equalities.

They do NOT imply that π_* preserves the particular short exact
row, because π:T→B is proper, not generally affine. The key
missing work is identification of its supported kernel with
I1I2 and then proving the resulting supported quotient row
pushes forward exactly, using the actual finite map d.

No Lean/Lake compilation or workflow. Existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Pushing a genuine B-module first along the FIRST actual
tautological section and then along π recovers that SAME
B-module, via the real section equation s1≫π=id. -/
noncomputable def complexFibreOriginalOrderedFirstSection_pushforwardCancel
    (F : (complexFibreOriginalOrderedPairBase C σ).Modules) :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleProjection C σ)).obj
      ((Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj F) ≅ F :=
  (Scheme.Modules.pushforwardComp
      (complexFibreOriginalOrderedDoubleSectionFirst C σ)
      (complexFibreOriginalOrderedDoubleProjection C σ)).app F ≪≫
    (Scheme.Modules.pushforwardCongr
      (complexFibreOriginalOrderedDoubleSectionFirst_isSection C σ)).app F ≪≫
    (Scheme.Modules.pushforwardId (complexFibreOriginalOrderedPairBase C σ)).app F

/-- The SECOND actual original section obeys the same genuine
pushforward cancellation, including when the two sections
coincide on the diagonal of the ordered parameter base. -/
noncomputable def complexFibreOriginalOrderedSecondSection_pushforwardCancel
    (F : (complexFibreOriginalOrderedPairBase C σ).Modules) :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleProjection C σ)).obj
      ((Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj F) ≅ F :=
  (Scheme.Modules.pushforwardComp
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)
      (complexFibreOriginalOrderedDoubleProjection C σ)).app F ≪≫
    (Scheme.Modules.pushforwardCongr
      (complexFibreOriginalOrderedDoubleSectionSecond_isSection C σ)).app F ≪≫
    (Scheme.Modules.pushforwardId (complexFibreOriginalOrderedPairBase C σ)).app F

/-- The ACTUAL original second-stage insertion quotient, pushed
to the original ordered parameter B, IS the line s2^*I1.
No nongeometric quotient data or flatness is assumed. -/
noncomputable def complexFibreOriginalOrderedFirstThenSecond_quotientBaseIso :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleProjection C σ)).obj
      (complexFibreOriginalOrderedFirstThenSecondInsertion C σ).X₃ ≅
    ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
        (complexFibreOriginalOrderedFirstIdealModule C σ)) := by
  change (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleProjection C σ)).obj
        ((Scheme.Modules.pushforward
          (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
            ((Scheme.Modules.pullback
              (complexFibreOriginalOrderedDoubleSectionSecond C σ)).obj
                (complexFibreOriginalOrderedFirstIdealModule C σ))) ≅ _
  exact complexFibreOriginalOrderedSecondSection_pushforwardCancel C σ _

/-- The reverse original quotient is the actual intrinsic
line s1^*I2 after base pushforward. -/
noncomputable def complexFibreOriginalOrderedSecondThenFirst_quotientBaseIso :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleProjection C σ)).obj
      (complexFibreOriginalOrderedSecondThenFirstInsertion C σ).X₃ ≅
    ((Scheme.Modules.pullback
      (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
        (complexFibreOriginalOrderedSecondIdealModule C σ)) := by
  change (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleProjection C σ)).obj
        ((Scheme.Modules.pushforward
          (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
            ((Scheme.Modules.pullback
              (complexFibreOriginalOrderedDoubleSectionFirst C σ)).obj
                (complexFibreOriginalOrderedSecondIdealModule C σ))) ≅ _
  exact complexFibreOriginalOrderedFirstSection_pushforwardCancel C σ _

/-- The pushforward of the TRUE closed double-point structure
sheaf along π after its original immersion into T coincides
with the pushforward under the ACTUAL d:D→B. -/
noncomputable def complexFibreOriginalOrderedDoubleStructure_pushforwardComp :
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleProjection C σ)).obj
      ((Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleImmersion C σ)).obj
          (SheafOfModules.unit
            (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)) ≅
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleToParameters C σ)).obj
        (SheafOfModules.unit
          (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf) := by
  change (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleProjection C σ)).obj
      ((Scheme.Modules.pushforward
        (complexFibreOriginalOrderedDoubleImmersion C σ)).obj
          (SheafOfModules.unit
            (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)) ≅
    (Scheme.Modules.pushforward
      (complexFibreOriginalOrderedDoubleImmersion C σ ≫
        complexFibreOriginalOrderedDoubleProjection C σ)).obj
        (SheafOfModules.unit
          (complexFibreOriginalOrderedDoubleScheme C σ).ringCatSheaf)
  exact (Scheme.Modules.pushforwardComp
    (complexFibreOriginalOrderedDoubleImmersion C σ)
    (complexFibreOriginalOrderedDoubleProjection C σ)).app _

end ArithCoh.Archimedean
