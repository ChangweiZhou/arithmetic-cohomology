import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorOuterFrame

/-!
# The actual inner coordinate of the original point-divisor outer section

All sections remain in the original global module sheaves on
`complexFibre C sigma`. The inner section is literally the dual of a moving
ideal frame tensored with a fixed ideal frame. On its overlap with the actual
outer open, the inner coordinate of the actual canonical outer section has
the original `h / h0` orientation, expressed without division as `k * h0 = h`.

This is the limited receiver for genuine original ideal frames `s` and `t`.
Producing those frames uniformly is a separate attachment step; no supplied
transition, unit coefficient, tensor comparison, or ratio identity is used.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual inner section of the original `O(q-p)` module sheaf on any
common scheme open carrying genuine moving and fixed ideal frames. -/
def originalPointDivisorInnerSection (p q : ComplexRationalPoint C σ)
    {U : (complexFibre C σ).Opens}
    (s : Γ(q.val.ker.toModules, U)) (t : Γ(p.val.ker.toModules, U))
    (hs : Scheme.Modules.IsFrameOn s U) :
    Γ(originalPointDivisorLine C σ p q, U) :=
  sheafTensorSection (Scheme.Modules.dual q.val.ker.toModules) p.val.ker.toModules U
    (Scheme.Modules.dualFrame s hs ⊗ₜ[Γ(complexFibre C σ, U)] t)

/-- Genuine original ideal frames give a genuine frame of the actual global
divisor line. Both global rank-one facts come from the original smooth curve. -/
theorem originalPointDivisorInnerSection_isFrame
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) {U : (complexFibre C σ).Opens}
    (s : Γ(q.val.ker.toModules, U)) (t : Γ(p.val.ker.toModules, U))
    (hs : Scheme.Modules.IsFrameOn s U) (ht : Scheme.Modules.IsFrameOn t U) :
    Scheme.Modules.IsFrameOn (originalPointDivisorInnerSection C σ p q s t hs) U :=
  originalTensorFrame_isFrameOn
    (originalComplexPointIdealDual_locallyRankOne C σ hSmooth q)
    (originalComplexPointIdeal_locallyRankOne C σ hSmooth p)
    (Scheme.Modules.dualFrame s hs) t (Scheme.Modules.isFrameOn_dualFrame s hs) ht

/-- The inner coordinate is extracted from the restriction of the actual
canonical outer section, rather than supplied as transition data. -/
def originalPointDivisorInnerCoordinate
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) {U : (complexFibre C σ).Opens}
    (s : Γ(q.val.ker.toModules, U)) (t : Γ(p.val.ker.toModules, U))
    (hs : Scheme.Modules.IsFrameOn s U) (ht : Scheme.Modules.IsFrameOn t U) :
    Γ(complexFibre C σ, U ⊓ originalPointDivisorOuterOpen C σ p q) :=
  (originalSectionCoordinates (originalPointDivisorInnerSection C σ p q s t hs)
    (originalPointDivisorInnerSection_isFrame C σ hSmooth p q s t hs ht)).e
      (U ⊓ originalPointDivisorOuterOpen C σ p q) inf_le_left
      ((originalPointDivisorLine C σ p q).presheaf.map
        (homOfLE (show U ⊓ originalPointDivisorOuterOpen C σ p q ≤
          originalPointDivisorOuterOpen C σ p q from inf_le_right)).op
        (originalPointDivisorOuterSection C σ p q))

/-- The actual coordinate satisfies the original moving-over-fixed divisor
ratio. The equations are the literal original ideal inclusions of `s` and `t`,
restricted to the actual inner/outer overlap. -/
theorem originalPointDivisorInnerCoordinate_mul_fixedEquation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) {U : (complexFibre C σ).Opens}
    (s : Γ(q.val.ker.toModules, U)) (t : Γ(p.val.ker.toModules, U))
    (hs : Scheme.Modules.IsFrameOn s U) (ht : Scheme.Modules.IsFrameOn t U) :
    originalPointDivisorInnerCoordinate C σ hSmooth p q s t hs ht *
      (complexFibre C σ).presheaf.map
        (homOfLE (show U ⊓ originalPointDivisorOuterOpen C σ p q ≤ U
          from inf_le_left)).op (p.val.ker.toModulesι.app U t) =
      (complexFibre C σ).presheaf.map
        (homOfLE (show U ⊓ originalPointDivisorOuterOpen C σ p q ≤ U
          from inf_le_left)).op (q.val.ker.toModulesι.app U s) := by
  let V : (complexFibre C σ).Opens := U ⊓ originalPointDivisorOuterOpen C σ p q
  have hVU : V ≤ U := inf_le_left
  have hVO : V ≤ originalPointDivisorOuterOpen C σ p q := inf_le_right
  let f : Γ(p.val.ker.toModules, V) :=
    originalIdealComplementSection p.val.ker V (hVO.trans inf_le_right)
  let c : Γ(complexFibre C σ, V) := (originalSectionCoordinates t ht).e V hVU f
  have hf : f = c • p.val.ker.toModules.presheaf.map (homOfLE hVU).op t := by
    exact ((Scheme.Modules.frameSectionsEquiv t ht
      (Over.mk (homOfLE hVU))).apply_symm_apply f).symm
  have hn := ConcreteCategory.congr_hom
    (p.val.ker.toModulesι.mapPresheaf.naturality (homOfLE hVU).op) t
  change p.val.ker.toModulesι.app V
      (p.val.ker.toModules.presheaf.map (homOfLE hVU).op t) =
    (complexFibre C σ).presheaf.map (homOfLE hVU).op
      (p.val.ker.toModulesι.app U t) at hn
  have hc : c * ((complexFibre C σ).presheaf.map (homOfLE hVU).op
      (p.val.ker.toModulesι.app U t)) = (1 : Γ(complexFibre C σ, V)) := by
    have hi := originalIdealComplementSection_inclusion p.val.ker V
      (hVO.trans inf_le_right)
    change p.val.ker.toModulesι.app V f = (1 : Γ(complexFibre C σ, V)) at hi
    rw [hf, Scheme.Modules.Hom.app_smul, hn] at hi
    exact hi
  have ho : (originalPointDivisorLine C σ p q).presheaf.map (homOfLE hVO).op
      (originalPointDivisorOuterSection C σ p q) =
      ((complexFibre C σ).presheaf.map (homOfLE hVU).op
        (q.val.ker.toModulesι.app U s) * c) •
      (originalPointDivisorLine C σ p q).presheaf.map (homOfLE hVU).op
        (originalPointDivisorInnerSection C σ p q s t hs) := by
    rw [originalPointDivisorOuterSection_restrict]
    change sheafTensorSection (Scheme.Modules.dual q.val.ker.toModules)
        p.val.ker.toModules V
        (originalModuleHomSection q.val.ker.toModulesι V ⊗ₜ[Γ(complexFibre C σ, V)] f) =
      _ • (sheafTensor (Scheme.Modules.dual q.val.ker.toModules) p.val.ker.toModules).presheaf.map
        (homOfLE hVU).op
        (sheafTensorSection (Scheme.Modules.dual q.val.ker.toModules) p.val.ker.toModules U
          (Scheme.Modules.dualFrame s hs ⊗ₜ[Γ(complexFibre C σ, U)] t))
    rw [originalTensorSection_restrict,
      originalMorphismDualSection_eq_smul_restrict q.val.ker.toModulesι s hs hVU,
      hf, TensorProduct.smul_tmul_smul, map_smul]
  have hk : originalPointDivisorInnerCoordinate C σ hSmooth p q s t hs ht =
      (complexFibre C σ).presheaf.map (homOfLE hVU).op
        (q.val.ker.toModulesι.app U s) * c := by
    change (originalSectionCoordinates (originalPointDivisorInnerSection C σ p q s t hs)
      (originalPointDivisorInnerSection_isFrame C σ hSmooth p q s t hs ht)).e V hVU
        ((originalPointDivisorLine C σ p q).presheaf.map (homOfLE hVO).op
          (originalPointDivisorOuterSection C σ p q)) = _
    rw [ho, map_smul, originalSectionCoordinates_frame, smul_eq_mul, mul_one]
  change originalPointDivisorInnerCoordinate C σ hSmooth p q s t hs ht *
      (complexFibre C σ).presheaf.map (homOfLE hVU).op
        (p.val.ker.toModulesι.app U t) =
    (complexFibre C σ).presheaf.map (homOfLE hVU).op (q.val.ker.toModulesι.app U s)
  rw [hk, mul_assoc, hc, mul_one]

end ArithCoh.Archimedean.ThetaFamily
