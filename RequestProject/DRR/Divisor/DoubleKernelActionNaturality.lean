module

public import RequestProject.DRR.Divisor.OriginalKernelTensorMultiplication
public import RequestProject.DRR.Divisor.DoubleInsertionCechNaturality
public import RequestProject.RelativeCanonical.SheafTensor

/-!
# ORIGINAL double Cartier kernel inclusion from natural sheafified ideal action

The previous DRR round normalized the actual original kernel embedding
I_E ⊗ N ≅ N(-E) → N as the original sheafified ideal action.

This module proves that this map is NATURAL IN THE ORIGINAL COEFFICIENT
SHEAF, using the actual functoriality of sheafTensor on module maps,
and then applies that result to the second Cartier inclusion
N(-F) → N.

Consequently, the original two-stage kernel-insertion morphism
N(-F)(-E) → N is exactly two iterations of the original sheafified
multiplication. Precomposing with BOTH original tensor-kernel
isomorphisms identifies the entire ordered double inclusion with the
original nested coefficient actions

     I_E ⊗ (I_F ⊗ N) → N.

No arbitrary CUBE hypothesis, chosen determinant line scalar, or
global choice of a free coefficient generator enters the construction.
The sheafification-adjunction and the true original kernel inclusions
remain unchanged.

This does NOT prove equality of E,F versus F,E: it still requires
comparing the ORIGINAL iterated tensor associator with the
sheafification of the raw triple tensor and its canonical symmetry.
That is the immediate remaining sheaf-inclusion square. The original
S6 supported quotient and graded determinant coherence are separate.

Source-only Lean candidates; NO compilation / axiom audit executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {X D : Scheme.{0}} (ι : D ⟶ X)

/-- Naturality of the original Cartier ideal ACTION, not just
the associated line bundle class. For an ACTUAL coefficient sheaf
map f, both sides are the SAME O_X-module sheaf morphism. -/
theorem originalIdealActionSheaf_naturality
    {N M : X.Modules} (f : N ⟶ M) :
    sheafTensorMap
        (𝟙 (twistDown ι (SheafOfModules.unit X.ringCatSheaf))) f ≫
      originalIdealActionSheaf ι M =
    originalIdealActionSheaf ι N ≫ f := by
  apply sheafTensorSection_hom_ext
  intro W a n
  change
    (originalIdealActionSheaf ι M).app W
      ((sheafTensorMap
        (𝟙 (twistDown ι (SheafOfModules.unit X.ringCatSheaf))) f).app W
          (sheafTensorSection
            (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W
              (a ⊗ₜ[Γ(X, W)] n))) =
    f.app W
      ((originalIdealActionSheaf ι N).app W
        (sheafTensorSection
          (twistDown ι (SheafOfModules.unit X.ringCatSheaf)) N W
            (a ⊗ₜ[Γ(X, W)] n)))
  rw [sheafTensorSection_map, originalIdealActionSheaf_tmul,
    originalIdealActionSheaf_tmul]
  exact (Scheme.Modules.Hom.app_smul f
    (U := W)
    ((kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
      (SheafOfModules.unit X.ringCatSheaf))).app W a) n).symm

end ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The original ordered double Cartier kernel inclusion, conjugated
by precisely the ORIGINAL single kernel/tensor isomorphism for E,
agrees with original ideal multiplication on the true coefficient
sheaf N(-F), followed by the true F inclusion. -/
theorem originalOrderedSheafInjection_firstTensorFactor
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (twistDownTensorIso E.ι (twistDown F.ι N)
       (locallyRankOne_twistDown F.ι N F.cartier hN)).hom ≫
      originalOrderedSheafInjection C E F N =
    originalIdealActionSheaf E.ι (twistDown F.ι N) ≫
      (insertionSequence F.ι N).f := by
  unfold originalOrderedSheafInjection
  rw [← Category.assoc,
    twistDownTensorIso_comp_originalKernelInclusion
      E.ι (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN)]

/-- The same original double kernel inclusion can be formed by
tensoring the ACTUAL F-inclusion and then multiplying by E.
This is the naturality square of the original sheafified action,
not an assumed commutativity of Cartier divisor insertion. -/
theorem originalOrderedSheafInjection_asTensorAction
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (twistDownTensorIso E.ι (twistDown F.ι N)
       (locallyRankOne_twistDown F.ι N F.cartier hN)).hom ≫
      originalOrderedSheafInjection C E F N =
    sheafTensorMap
      (𝟙 (twistDown E.ι
        (SheafOfModules.unit C.X.ringCatSheaf)))
      (insertionSequence F.ι N).f ≫
        originalIdealActionSheaf E.ι N := by
  calc
    _ = originalIdealActionSheaf E.ι (twistDown F.ι N) ≫
          (insertionSequence F.ι N).f :=
      originalOrderedSheafInjection_firstTensorFactor C E F N hN
    _ = _ :=
      (originalIdealActionSheaf_naturality E.ι
        (insertionSequence F.ι N).f).symm

/-- The ENTIRE ORIGINAL ordered two-Cartier kernel inclusion,
precomposed by the two genuine tensor-kernel comparisons, is the
composition of the ORIGINAL sheafified ideal actions for F and E.
All maps land in the unchanged original coefficient sheaf N. -/
theorem originalOrderedSheafInjection_doubleTensorAction
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (sheafTensorIso
       (Iso.refl (twistDown E.ι
         (SheafOfModules.unit C.X.ringCatSheaf)))
       (twistDownTensorIso F.ι N hN)).hom ≫
      (twistDownTensorIso E.ι (twistDown F.ι N)
        (locallyRankOne_twistDown F.ι N F.cartier hN)).hom ≫
      originalOrderedSheafInjection C E F N =
    sheafTensorMap
      (𝟙 (twistDown E.ι
        (SheafOfModules.unit C.X.ringCatSheaf)))
      (originalIdealActionSheaf F.ι N) ≫
        originalIdealActionSheaf E.ι N := by
  let IE := twistDown E.ι
    (SheafOfModules.unit C.X.ringCatSheaf)
  calc
    _ = (sheafTensorIso (Iso.refl IE)
          (twistDownTensorIso F.ι N hN)).hom ≫
          (sheafTensorMap (𝟙 IE)
            (insertionSequence F.ι N).f ≫
              originalIdealActionSheaf E.ι N) := by
      rw [originalOrderedSheafInjection_asTensorAction C E F N hN]
    _ = sheafTensorMap (𝟙 IE)
          ((twistDownTensorIso F.ι N hN).hom ≫
            (insertionSequence F.ι N).f) ≫
              originalIdealActionSheaf E.ι N := by
      change
        (sheafTensorMap (Iso.refl IE).hom
          (twistDownTensorIso F.ι N hN).hom) ≫
          (sheafTensorMap (𝟙 IE)
            (insertionSequence F.ι N).f ≫
              originalIdealActionSheaf E.ι N) = _
      rw [← Category.assoc, ← sheafTensorMap_comp]
      simp only [Iso.refl_hom, Category.id_comp]
    _ = sheafTensorMap (𝟙 IE)
          (originalIdealActionSheaf F.ι N) ≫
            originalIdealActionSheaf E.ι N := by
      rw [twistDownTensorIso_comp_originalKernelInclusion
        F.ι N hN]

end ArithCoh.DRR.Divisor
