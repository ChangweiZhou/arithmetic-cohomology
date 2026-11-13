import RequestProject.Archimedean.ThetaFamily.OriginalDivisorDualFrame
import RequestProject.Archimedean.ThetaFamily.OriginalTensorGlobalFrames

/-! The actual outer section of a dual/tensor divisor line and its original
inner-frame coordinate. The inverse factor is used only where its inclusion
is a genuine unit. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}} {M N : X.Modules}

/-- The original inclusion in the dual factor, tensored with the normalized
fixed-factor section. -/
def originalDivisorOuterSection
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (t : Γ(N, ⊤)) (V : X.Opens) (u₀ : (Γ(X, V))ˣ) :
    Γ(sheafTensor (Scheme.Modules.dual M) N, V) :=
  sheafTensorSection _ _ V
    (originalModuleHomSection j V ⊗ₜ[Γ(X, V)]
      ((↑(u₀⁻¹) : Γ(X, V)) • N.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op t))

/-- The sign and ratio follow from the original inclusion, actual dual and
actual tensor section; no transition identity is assumed. -/
theorem originalDivisorOuterSection_eq_ratio
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (s : Γ(M, ⊤)) (hs : Scheme.Modules.IsFrameOn s ⊤)
    (t : Γ(N, ⊤)) (V : X.Opens) (u₀ : (Γ(X, V))ˣ) :
    originalDivisorOuterSection j t V u₀ =
      (X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (j.app ⊤ s) *
        (↑(u₀⁻¹) : Γ(X, V))) •
      (sheafTensor (Scheme.Modules.dual M) N).presheaf.map
        (homOfLE (show V ≤ ⊤ from le_top)).op
        (sheafTensorSection _ _ ⊤
          (Scheme.Modules.dualFrame s hs ⊗ₜ[Γ(X, ⊤)] t)) := by
  rw [originalTensorSection_restrict]
  unfold originalDivisorOuterSection
  rw [originalMorphismDualSection_eq_smul_restrict j s hs le_top,
    TensorProduct.smul_tmul_smul, map_smul]

/-- The fixed factor is normalized by its literal inclusion, hence is the
canonical outer section wherever that inclusion is a unit. -/
theorem originalDivisorFixedSection_inclusion
    (j₀ : N ⟶ SheafOfModules.unit X.ringCatSheaf)
    (t : Γ(N, ⊤)) (V : X.Opens) (u₀ : (Γ(X, V))ˣ)
    (hu₀ : X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
      (j₀.app ⊤ t) = (u₀ : Γ(X, V))) :
    j₀.app V ((↑(u₀⁻¹) : Γ(X, V)) •
      N.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op t) =
        (1 : Γ(X, V)) := by
  rw [Scheme.Modules.Hom.app_smul]
  have hn := ConcreteCategory.congr_hom
    (j₀.mapPresheaf.naturality (homOfLE (show V ≤ ⊤ from le_top)).op) t
  change j₀.app V (N.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op t) =
    X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (j₀.app ⊤ t) at hn
  rw [hn, hu₀]
  change (↑(u₀⁻¹) : Γ(X, V)) * ↑u₀ = 1
  exact Units.inv_mul u₀

end ArithCoh.Archimedean.ThetaFamily
