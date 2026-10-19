import RequestProject.Archimedean.ThetaFamily.OriginalDivisorTensorRatio

/-! The canonical outer section is a genuine frame on the complement of both
divisors, and its actual transition has the original h/h0 orientation. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Archimedean.ThetaFamily
variable {X : Scheme.{0}} {M N : X.Modules}

theorem originalDivisorOuterSection_isFrame
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (s : Γ(M, ⊤)) (hs : Scheme.Modules.IsFrameOn s ⊤)
    (t : Γ(N, ⊤)) (ht : Scheme.Modules.IsFrameOn t ⊤)
    (V : X.Opens) (u u₀ : (Γ(X, V))ˣ)
    (hu : X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
      (j.app ⊤ s) = (u : Γ(X, V))) :
    Scheme.Modules.IsFrameOn (originalDivisorOuterSection j t V u₀) V := by
  rw [originalDivisorOuterSection_eq_ratio j s hs t V u₀, hu]
  have hf := ((originalTensorFrame_isFrame (Scheme.Modules.dualFrame s hs) t
    (Scheme.Modules.isFrameOn_dualFrame s hs) ht).map
      (homOfLE (show V ≤ ⊤ from le_top))).mono (show V ≤ ⊤ from le_top)
  exact originalSectionFrame_smul_unit _ hf (u * u₀⁻¹)

/-- `lineTransition` is the inner coordinate of the outer frame. -/
theorem originalDivisorLineTransition
    (j : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (s : Γ(M, ⊤)) (hs : Scheme.Modules.IsFrameOn s ⊤)
    (t : Γ(N, ⊤)) (ht : Scheme.Modules.IsFrameOn t ⊤)
    (V : X.Opens) (u u₀ : (Γ(X, V))ˣ)
    (hu : X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op
      (j.app ⊤ s) = (u : Γ(X, V))) :
    lineTransition
      (originalSectionCoordinates
        (sheafTensorSection _ _ ⊤ (Scheme.Modules.dualFrame s hs ⊗ₜ[Γ(X, ⊤)] t))
        (originalTensorFrame_isFrame _ _ (Scheme.Modules.isFrameOn_dualFrame s hs) ht))
      (originalSectionCoordinates (originalDivisorOuterSection j t V u₀)
        (originalDivisorOuterSection_isFrame j s hs t ht V u u₀ hu)) V le_top le_rfl =
      (u : Γ(X, V)) * (↑(u₀⁻¹) : Γ(X, V)) := by
  let A := originalSectionCoordinates
    (sheafTensorSection _ _ ⊤ (Scheme.Modules.dualFrame s hs ⊗ₜ[Γ(X, ⊤)] t))
    (originalTensorFrame_isFrame _ _ (Scheme.Modules.isFrameOn_dualFrame s hs) ht)
  let o := originalDivisorOuterSection j t V u₀
  let ho := originalDivisorOuterSection_isFrame j s hs t ht V u u₀ hu
  let B := originalSectionCoordinates o ho
  have hr : (sheafTensor (Scheme.Modules.dual M) N).presheaf.map
      (homOfLE (le_refl V)).op o = o := by
    change (sheafTensor (Scheme.Modules.dual M) N).presheaf.map (𝟙 (op V)) o = o
    exact ConcreteCategory.congr_hom
      ((sheafTensor (Scheme.Modules.dual M) N).presheaf.map_id (op V)) o
  have hb : B.e V le_rfl o = 1 := by
    have h := originalSectionCoordinates_frame o ho V le_rfl
    rw [hr] at h
    exact h
  have hi : (B.e V le_rfl).symm (1 : Γ(X, V)) = o := by
    apply (B.e V le_rfl).injective
    exact ((B.e V le_rfl).apply_symm_apply 1).trans hb.symm
  change A.e V le_top ((B.e V le_rfl).symm (1 : Γ(X, V))) = _
  rw [hi]
  change A.e V le_top (originalDivisorOuterSection j t V u₀) = _
  dsimp only [A]
  rw [originalDivisorOuterSection_eq_ratio j s hs t V u₀, hu, map_smul,
    originalSectionCoordinates_frame, smul_eq_mul, mul_one]

end ArithCoh.Archimedean.ThetaFamily
