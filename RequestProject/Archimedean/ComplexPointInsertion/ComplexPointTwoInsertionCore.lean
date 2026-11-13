module

public import RequestProject.Archimedean.ComplexPointInsertion.ExteriorFiltration
public import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion
public import RequestProject.Arith.ProjectiveRangeLiftingCore
public import RequestProject.DRR.Divisor.DoubleInsertionCokernel

/-!
# Actual fixed-pair complex-point determinant transitivity

UNCOMPILED SOURCE-ONLY PREPARATION. The final PointPair endpoints retain the
original supported quotient maps and Ext connecting classes. The total quotient
is the literal cokernel of the composite of the two literal kernel inclusions.

The proof first constructs the actual finite image filtrations and a corrected
section, then derives the exterior crossing sign. It finally instantiates those
results on the original complex-point sequences. No determinant compatibility,
unknown scalar, or desired insertion map is an input to the actual endpoint.
-/ 

@[expose] public section
noncomputable section
open scoped TensorProduct
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.Archimedean.ComplexPointInsertion

section CorrectSection
variable {U T V H J : Type*}
  [AddCommGroup U] [Module ℂ U] [AddCommGroup T] [Module ℂ T]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup H] [Module ℂ H]
  [AddCommGroup J] [Module ℂ J]

/-- Correct a genuine quotient section using the full original connecting class. -/
theorem exists_connecting_compatible_section
    (E : ExactRow ℂ U T V) (δ₁ : U →ₗ[ℂ] H) (δT : T →ₗ[ℂ] H)
    (δ₂ : V →ₗ[ℂ] J) (a : H →ₗ[ℂ] J)
    (h₁ : δT ∘ₗ E.i = δ₁) (h₂ : a ∘ₗ δT = δ₂ ∘ₗ E.q)
    (hex : Function.Exact δ₁ a)
    (sH : J →ₗ[ℂ] H) (hsH : a ∘ₗ sH = LinearMap.id)
    (s : E.Section) :
    ∃ (u : V →ₗ[ℂ] U) (t : E.Section),
      t.1 = s.1 - E.i ∘ₗ u ∧
      δT ∘ₗ t.1 = sH ∘ₗ δ₂ ∧
      E.split t = (upperShear (-u)).trans (E.split s) := by
  have hr (v : V) :
      (δT ∘ₗ s.1 - sH ∘ₗ δ₂) v ∈ LinearMap.range δ₁ := by
    apply (hex _).mp
    change a (δT (s.1 v) - sH (δ₂ v)) = 0
    rw [map_sub]
    have hleft := LinearMap.congr_fun h₂ (s.1 v)
    have hs := LinearMap.congr_fun s.2 v
    have hright := LinearMap.congr_fun hsH (δ₂ v)
    change a (δT (s.1 v)) = δ₂ (E.q (s.1 v)) at hleft
    change E.q (s.1 v) = v at hs
    change a (sH (δ₂ v)) = δ₂ v at hright
    rw [hleft, hs, hright, sub_self]
  obtain ⟨u, hu⟩ := ArithCoh.exists_lift_range δ₁
    (δT ∘ₗ s.1 - sH ∘ₗ δ₂) hr
  let t : E.Section := ⟨s.1 - E.i ∘ₗ u, by
    apply LinearMap.ext
    intro v
    change E.q (s.1 v - E.i (u v)) = v
    rw [map_sub, E.exact.apply_apply_eq_zero, sub_zero]
    exact LinearMap.congr_fun s.2 v⟩
  refine ⟨u, t, rfl, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    change δT (s.1 v - E.i (u v)) = sH (δ₂ v)
    rw [map_sub]
    have hfirst := LinearMap.congr_fun h₁ (u v)
    have hcorrection := LinearMap.congr_fun hu v
    change δT (E.i (u v)) = δ₁ (u v) at hfirst
    change δ₁ (u v) = δT (s.1 v) - sH (δ₂ v) at hcorrection
    rw [hfirst, hcorrection, sub_sub_cancel]
  · apply LinearEquiv.ext
    rintro ⟨x,v⟩
    change E.i x + (s.1 v - E.i (u v)) =
      E.i (x + (-u) v) + s.1 v
    simp only [LinearMap.neg_apply, map_add, map_neg]
    abel

/-- The corrected section gives an actual block differential, including nonzero δ₁ and δ₂. -/
theorem connecting_split_apply
    (E : ExactRow ℂ U T V) (δ₁ : U →ₗ[ℂ] H) (δT : T →ₗ[ℂ] H)
    (δ₂ : V →ₗ[ℂ] J) (sH : J →ₗ[ℂ] H) (t : E.Section)
    (h₁ : δT ∘ₗ E.i = δ₁) (ht : δT ∘ₗ t.1 = sH ∘ₗ δ₂)
    (u : U) (v : V) :
    δT (E.split t (u,v)) = δ₁ u + sH (δ₂ v) := by
  rw [E.split_apply, map_add]
  exact congrArg₂ (fun x y : H => x+y)
    (LinearMap.congr_fun h₁ u) (LinearMap.congr_fun ht v)

end CorrectSection

section ImageFiltration
variable {B₀ N₀ Q₁ Q₂ QT A₁ B₁ : Type*}
  [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup N₀] [Module ℂ N₀]
  [AddCommGroup Q₁] [Module ℂ Q₁] [AddCommGroup Q₂] [Module ℂ Q₂]
  [AddCommGroup QT] [Module ℂ QT] [AddCommGroup A₁] [Module ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁]

/-- Restrict the original first quotient injection to actual evaluation images. -/
def evaluationImageInjection
    (E : ExactRow ℂ Q₁ QT Q₂) (i : B₀ →ₗ[ℂ] N₀)
    (q₁ : B₀ →ₗ[ℂ] Q₁) (qT : N₀ →ₗ[ℂ] QT)
    (hs : qT ∘ₗ i = E.i ∘ₗ q₁) :
    LinearMap.range q₁ →ₗ[ℂ] LinearMap.range qT :=
  (E.i ∘ₗ (LinearMap.range q₁).subtype).codRestrict _ (by
    rintro ⟨x, ⟨b,hb⟩⟩
    refine ⟨i b, ?_⟩
    change qT (i b) = E.i x
    exact (LinearMap.congr_fun hs b).trans (congrArg E.i hb))

/-- Restrict the original second quotient projection to actual evaluation images. -/
def evaluationImageProjection
    (E : ExactRow ℂ Q₁ QT Q₂) (q₂ : N₀ →ₗ[ℂ] Q₂)
    (qT : N₀ →ₗ[ℂ] QT) (hs : E.q ∘ₗ qT = q₂) :
    LinearMap.range qT →ₗ[ℂ] LinearMap.range q₂ :=
  (E.q ∘ₗ (LinearMap.range qT).subtype).codRestrict _ (by
    rintro ⟨x, ⟨n,hn⟩⟩
    refine ⟨n, ?_⟩
    change q₂ n = E.q x
    exact (LinearMap.congr_fun hs n).symm.trans (congrArg E.q hn))

/-- The kernel/image filtration on H0 is derived from the actual two Ext squares. -/
def evaluationImageRow
    (E : ExactRow ℂ Q₁ QT Q₂) (i : B₀ →ₗ[ℂ] N₀)
    (q₁ : B₀ →ₗ[ℂ] Q₁) (q₂ : N₀ →ₗ[ℂ] Q₂) (qT : N₀ →ₗ[ℂ] QT)
    (δ₁ : Q₁ →ₗ[ℂ] A₁) (δT : QT →ₗ[ℂ] A₁)
    (hmid : qT ∘ₗ i = E.i ∘ₗ q₁) (hquot : E.q ∘ₗ qT = q₂)
    (hδ : δT ∘ₗ E.i = δ₁)
    (hex₁ : Function.Exact q₁ δ₁) (hexT : Function.Exact qT δT) :
    ExactRow ℂ (LinearMap.range q₁) (LinearMap.range qT) (LinearMap.range q₂) where
  i := evaluationImageInjection E i q₁ qT hmid
  q := evaluationImageProjection E q₂ qT hquot
  injective := by
    intro x y h
    apply Subtype.ext
    apply E.injective
    exact congrArg Subtype.val h
  surjective := by
    rintro ⟨y,⟨n,hn⟩⟩
    refine ⟨⟨qT n,⟨n,rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change E.q (qT n) = y
    exact (LinearMap.congr_fun hquot n).trans hn
  exact := by
    intro t
    constructor
    · intro ht
      have ht₀ : E.q t.val = 0 := congrArg Subtype.val ht
      obtain ⟨u,hu⟩ := (E.exact t.val).mp ht₀
      have hu₀ : δ₁ u = 0 := by
        rw [← LinearMap.congr_fun hδ u]
        change δT (E.i u) = 0
        rw [hu]
        exact (hexT t.val).mpr t.property
      refine ⟨⟨u,(hex₁ u).mp hu₀⟩, ?_⟩
      exact Subtype.ext hu
    · rintro ⟨u,rfl⟩
      apply Subtype.ext
      exact E.exact.apply_apply_eq_zero u.val

/-- Inclusion of the first actual connecting image into the total connecting image. -/
def connectingImageInjection
    (E : ExactRow ℂ Q₁ QT Q₂) (δ₁ : Q₁ →ₗ[ℂ] A₁)
    (δT : QT →ₗ[ℂ] A₁) (hδ : δT ∘ₗ E.i = δ₁) :
    LinearMap.range δ₁ →ₗ[ℂ] LinearMap.range δT :=
  (LinearMap.range δ₁).subtype.codRestrict _ (by
    rintro ⟨x,⟨u,hu⟩⟩
    exact ⟨E.i u,(LinearMap.congr_fun hδ u).trans hu⟩)

/-- The original H1 inclusion restricts to the second actual connecting image. -/
def connectingImageProjection
    (E : ExactRow ℂ Q₁ QT Q₂) (δ₂ : Q₂ →ₗ[ℂ] B₁)
    (δT : QT →ₗ[ℂ] A₁) (h : A₁ →ₗ[ℂ] B₁)
    (hs : h ∘ₗ δT = δ₂ ∘ₗ E.q) :
    LinearMap.range δT →ₗ[ℂ] LinearMap.range δ₂ :=
  (h ∘ₗ (LinearMap.range δT).subtype).codRestrict _ (by
    rintro ⟨x,⟨t,ht⟩⟩
    refine ⟨E.q t, ?_⟩
    change δ₂ (E.q t) = h x
    exact (LinearMap.congr_fun hs t).symm.trans (congrArg h ht))

/-- The connecting-image filtration is proved from original exactness and naturality. -/
def connectingImageRow
    (E : ExactRow ℂ Q₁ QT Q₂)
    (δ₁ : Q₁ →ₗ[ℂ] A₁) (δ₂ : Q₂ →ₗ[ℂ] B₁) (δT : QT →ₗ[ℂ] A₁)
    (h : A₁ →ₗ[ℂ] B₁)
    (hfirst : δT ∘ₗ E.i = δ₁) (hsecond : h ∘ₗ δT = δ₂ ∘ₗ E.q)
    (hex : Function.Exact δ₁ h) :
    ExactRow ℂ (LinearMap.range δ₁) (LinearMap.range δT) (LinearMap.range δ₂) where
  i := connectingImageInjection E δ₁ δT hfirst
  q := connectingImageProjection E δ₂ δT h hsecond
  injective := by
    intro x y hxy
    apply Subtype.ext
    exact congrArg (fun z : LinearMap.range δT => (z : A₁)) hxy
  surjective := by
    rintro ⟨y,⟨v,hv⟩⟩
    obtain ⟨t,ht⟩ := E.surjective v
    refine ⟨⟨δT t,⟨t,rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change h (δT t) = y
    exact (LinearMap.congr_fun hsecond t).trans ((congrArg δ₂ ht).trans hv)
  exact := by
    intro r
    constructor
    · intro hr
      have hr₀ : h r.val = 0 := congrArg Subtype.val hr
      exact ⟨⟨r.val,(hex r.val).mp hr₀⟩,rfl⟩
    · rintro ⟨r,rfl⟩
      apply Subtype.ext
      exact (hex r.val).mpr r.property

end ImageFiltration

end ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Archimedean.ComplexPointInsertion

section FiveTermFiltration
variable {A₀ B₀ N₀ A₁ B₁ N₁ K₁ R₁ K₂ R₂ KT RT Q₁ Q₂ QT : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
  [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
  [AddCommGroup N₀] [Module ℂ N₀] [FiniteDimensional ℂ N₀]
  [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]
  [AddCommGroup N₁] [Module ℂ N₁] [FiniteDimensional ℂ N₁]
  [AddCommGroup K₁] [Module ℂ K₁] [FiniteDimensional ℂ K₁]
  [AddCommGroup R₁] [Module ℂ R₁] [FiniteDimensional ℂ R₁]
  [AddCommGroup K₂] [Module ℂ K₂] [FiniteDimensional ℂ K₂]
  [AddCommGroup R₂] [Module ℂ R₂] [FiniteDimensional ℂ R₂]
  [AddCommGroup KT] [Module ℂ KT] [FiniteDimensional ℂ KT]
  [AddCommGroup RT] [Module ℂ RT] [FiniteDimensional ℂ RT]
  [AddCommGroup Q₁] [Module ℂ Q₁] [FiniteDimensional ℂ Q₁]
  [AddCommGroup Q₂] [Module ℂ Q₂] [FiniteDimensional ℂ Q₂]
  [AddCommGroup QT] [Module ℂ QT] [FiniteDimensional ℂ QT]
  (F₁ : ExactRow ℂ A₀ B₀ K₁) (M₁ : ExactRow ℂ K₁ Q₁ R₁)
  (L₁ : ExactRow ℂ R₁ A₁ B₁)
  (F₂ : ExactRow ℂ B₀ N₀ K₂) (M₂ : ExactRow ℂ K₂ Q₂ R₂)
  (L₂ : ExactRow ℂ R₂ B₁ N₁)
  (FT : ExactRow ℂ A₀ N₀ KT) (MT : ExactRow ℂ KT QT RT)
  (LT : ExactRow ℂ RT A₁ N₁)
  (E : ExactRow ℂ Q₁ QT Q₂) (K : ExactRow ℂ K₁ KT K₂)
  (R : ExactRow ℂ R₁ RT R₂)
  (H₀ : FiltrationSquare F₁ F₂ K FT)
  (H₁ : FiltrationSquare R LT L₂ L₁)
  (sE : E.Section) (s₁ : M₁.Section) (s₂ : M₂.Section)
  (sK : K.Section) (sR : R.Section) (sT : MT.Section)
  (hSquare :
    ((M₁.split s₁).prodCongr (M₂.split s₂)).trans (E.split sE) =
      (LinearEquiv.prodProdProdComm ℂ K₁ R₁ K₂ R₂).trans
        (((K.split sK).prodCongr (R.split sR)).trans (MT.split sT)))

include H₀ H₁ sE s₁ s₂ sK sR sT hSquare

/-- Five-term transitivity on decomposed quotient generators. Every determinant
identity used here follows from an original linear splitting square. -/
theorem fiveTermExterior_transitivity_generators
    (a : TopExterior A₀) (φ : Module.Dual ℂ (TopExterior A₁))
    (k₁ : TopExterior K₁) (r₁ : TopExterior R₁)
    (k₂ : TopExterior K₂) (r₂ : TopExterior R₂) :
    fiveTermExteriorMap (rowExterior FT) (rowExterior MT) (rowExterior LT)
      ((a ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] rowExterior E
        (rowExterior M₁ (k₁ ⊗ₜ[ℂ] r₁) ⊗ₜ[ℂ]
          rowExterior M₂ (k₂ ⊗ₜ[ℂ] r₂))) =
      (-1 : ℂ) ^ (Module.finrank ℂ R₁ * Module.finrank ℂ K₂) •
        fiveTermExteriorMap (rowExterior F₂) (rowExterior M₂) (rowExterior L₂)
          (fiveTermExteriorMap (rowExterior F₁) (rowExterior M₁) (rowExterior L₁)
            ((a ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] rowExterior M₁ (k₁ ⊗ₜ[ℂ] r₁)) ⊗ₜ[ℂ]
              rowExterior M₂ (k₂ ⊗ₜ[ℂ] r₂)) := by
  let ε : ℂ := (-1 : ℂ) ^ (Module.finrank ℂ R₁ * Module.finrank ℂ K₂)
  have hε : ε * ε = 1 := by
    dsimp [ε]
    rw [← mul_pow]
    simp
  have hm := rowExterior_middle_square E M₁ M₂ K R MT
    sE s₁ s₂ sK sR sT hSquare k₁ r₁ k₂ r₂
  have hq :
      rowExterior E (rowExterior M₁ (k₁ ⊗ₜ[ℂ] r₁) ⊗ₜ[ℂ]
        rowExterior M₂ (k₂ ⊗ₜ[ℂ] r₂)) =
      ε • rowExterior MT (rowExterior K (k₁ ⊗ₜ[ℂ] k₂) ⊗ₜ[ℂ]
        rowExterior R (r₁ ⊗ₜ[ℂ] r₂)) := by
    rw [hm, smul_smul]
    change _ = (ε * ε) • _
    rw [hε, one_smul]
  have hzero := LinearEquiv.congr_fun (rowExterior_filtration H₀)
    ((a ⊗ₜ[ℂ] k₁) ⊗ₜ[ℂ] k₂)
  change rowExterior F₂ (rowExterior F₁ (a ⊗ₜ[ℂ] k₁) ⊗ₜ[ℂ] k₂) =
    rowExterior FT (a ⊗ₜ[ℂ] rowExterior K (k₁ ⊗ₜ[ℂ] k₂)) at hzero
  have hdual :
      φ.comp ((rowExterior LT).toLinearMap.comp
        (TensorProduct.mk ℂ (TopExterior RT) (TopExterior N₁)
          (rowExterior R (r₁ ⊗ₜ[ℂ] r₂)))) =
      (φ.comp ((rowExterior L₁).toLinearMap.comp
        (TensorProduct.mk ℂ (TopExterior R₁) (TopExterior B₁) r₁))).comp
          ((rowExterior L₂).toLinearMap.comp
            (TensorProduct.mk ℂ (TopExterior R₂) (TopExterior N₁) r₂)) := by
    apply LinearMap.ext
    intro d
    have hone := LinearEquiv.congr_fun (rowExterior_filtration H₁)
      ((r₁ ⊗ₜ[ℂ] r₂) ⊗ₜ[ℂ] d)
    change rowExterior LT (rowExterior R (r₁ ⊗ₜ[ℂ] r₂) ⊗ₜ[ℂ] d) =
      rowExterior L₁ (r₁ ⊗ₜ[ℂ] rowExterior L₂ (r₂ ⊗ₜ[ℂ] d)) at hone
    exact congrArg φ hone
  rw [hq, TensorProduct.tmul_smul, LinearEquiv.map_smul,
    fiveTermExteriorMap_tmul, fiveTermExteriorMap_tmul,
    fiveTermExteriorMap_tmul, hzero, hdual]

/-- Full actual-line transitivity in the ordinary exterior convention.
The displayed coefficient is the one middle-block crossing; no unspecified
unit or desired determinant compatibility is supplied. -/
theorem fiveTermExterior_transitivity
    (z : CohomologyLine A₀ A₁) (u : TopExterior Q₁) (v : TopExterior Q₂) :
    fiveTermExteriorMap (rowExterior FT) (rowExterior MT) (rowExterior LT)
      (z ⊗ₜ[ℂ] rowExterior E (u ⊗ₜ[ℂ] v)) =
      (-1 : ℂ) ^ (Module.finrank ℂ R₁ * Module.finrank ℂ K₂) •
        fiveTermExteriorMap (rowExterior F₂) (rowExterior M₂) (rowExterior L₂)
          (fiveTermExteriorMap (rowExterior F₁) (rowExterior M₁) (rowExterior L₁)
            (z ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [TensorProduct.zero_tmul, LinearEquiv.map_zero, smul_zero]
  | add x y hx hy =>
      simpa only [TensorProduct.add_tmul, LinearEquiv.map_add, smul_add] using congrArg₂ (· + ·) hx hy
  | tmul a φ =>
      obtain ⟨w, rfl⟩ := (rowExterior M₁).surjective u
      induction w using TensorProduct.induction_on with
      | zero => simp only [LinearEquiv.map_zero, TensorProduct.zero_tmul,
          TensorProduct.tmul_zero, smul_zero]
      | add x y hx hy =>
          simpa only [LinearEquiv.map_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
            smul_add] using congrArg₂ (· + ·) hx hy
      | tmul k₁ r₁ =>
          obtain ⟨w, rfl⟩ := (rowExterior M₂).surjective v
          induction w using TensorProduct.induction_on with
          | zero => simp only [LinearEquiv.map_zero, TensorProduct.tmul_zero, smul_zero]
          | add x y hx hy =>
              simpa only [LinearEquiv.map_add, TensorProduct.tmul_add, smul_add] using
                congrArg₂ (· + ·) hx hy
          | tmul k₂ r₂ =>
              exact fiveTermExterior_transitivity_generators
                F₁ M₁ L₁ F₂ M₂ L₂ FT MT LT E K R H₀ H₁
                sE s₁ s₂ sK sR sT hSquare a φ k₁ r₁ k₂ r₂

end FiveTermFiltration

end ArithCoh.Archimedean.ComplexPointInsertion


namespace ArithCoh.Archimedean.ComplexPointInsertion

section CompatibleImageSections
variable {B₀ N₀ Q₁ Q₂ QT A₁ B₁ : Type*}
  [AddCommGroup B₀] [Module ℂ B₀] [AddCommGroup N₀] [Module ℂ N₀]
  [AddCommGroup Q₁] [Module ℂ Q₁] [AddCommGroup Q₂] [Module ℂ Q₂]
  [AddCommGroup QT] [Module ℂ QT] [AddCommGroup A₁] [Module ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁]
  (E : ExactRow ℂ Q₁ QT Q₂) (i : B₀ →ₗ[ℂ] N₀)
  (q₁ : B₀ →ₗ[ℂ] Q₁) (q₂ : N₀ →ₗ[ℂ] Q₂) (qT : N₀ →ₗ[ℂ] QT)
  (δ₁ : Q₁ →ₗ[ℂ] A₁) (δ₂ : Q₂ →ₗ[ℂ] B₁) (δT : QT →ₗ[ℂ] A₁)
  (h : A₁ →ₗ[ℂ] B₁)
  (hmid : qT ∘ₗ i = E.i ∘ₗ q₁) (hquot : E.q ∘ₗ qT = q₂)
  (hfirst : δT ∘ₗ E.i = δ₁) (hsecond : h ∘ₗ δT = δ₂ ∘ₗ E.q)
  (hex₁ : Function.Exact q₁ δ₁) (hex₂ : Function.Exact q₂ δ₂)
  (hexT : Function.Exact qT δT) (hexH : Function.Exact δ₁ h)
  (sH : B₁ →ₗ[ℂ] A₁) (hsH : h ∘ₗ sH = LinearMap.id)
  (t : E.Section) (ht : δT ∘ₗ t.1 = sH ∘ₗ δ₂)

/-- Restrict the corrected actual quotient section to the actual kernel image. -/
def evaluationImageSection :
    (evaluationImageRow E i q₁ q₂ qT δ₁ δT
      hmid hquot hfirst hex₁ hexT).Section :=
  ⟨(t.1 ∘ₗ (LinearMap.range q₂).subtype).codRestrict _ (by
    intro x
    apply (hexT _).mp
    change δT (t.1 x.val) = 0
    have hx : δ₂ x.val = 0 := (hex₂ x.val).mpr x.property
    have he := LinearMap.congr_fun ht x.val
    change δT (t.1 x.val) = sH (δ₂ x.val) at he
    rw [he, hx, map_zero]), by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change E.q (t.1 x.val) = x.val
    exact LinearMap.congr_fun t.2 x.val⟩

/-- Restrict the actual H1 section to the second connecting image.
Its values lie in the TOTAL connecting image because ht retains δT. -/
def connectingImageSection :
    (connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hexH).Section :=
  ⟨(sH ∘ₗ (LinearMap.range δ₂).subtype).codRestrict _ (by
    rintro ⟨y,⟨v,hv⟩⟩
    refine ⟨t.1 v, ?_⟩
    change δT (t.1 v) = sH y
    exact (LinearMap.congr_fun ht v).trans (congrArg sH hv)), by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    change h (sH y.val) = y.val
    exact LinearMap.congr_fun hsH y.val⟩

variable
  (u : (middleImageRow q₁ δ₁ hex₁).Section)
  (v : (middleImageRow q₂ δ₂ hex₂).Section)

/-- Lift the two actual image blocks through their original quotient rows. -/
def totalMiddleImageSection :
    (middleImageRow qT δT hexT).Section := by
  let sr := connectingImageSection E δ₁ δ₂ δT h hfirst hsecond hexH
    sH hsH t ht
  let R := connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hexH
  let l : LinearMap.range δT →ₗ[ℂ] QT :=
    (E.split t).toLinearMap ∘ₗ (u.1.prodMap v.1) ∘ₗ (R.split sr).symm.toLinearMap
  refine ⟨l, ?_⟩
  apply LinearMap.ext
  intro r
  apply Subtype.ext
  let z := (R.split sr).symm r
  change δT (E.split t (u.1 z.1, v.1 z.2)) = r.val
  rw [connecting_split_apply E δ₁ δT δ₂ sH t hfirst ht]
  have hu : δ₁ (u.1 z.1) = z.1.val := by
    exact congrArg Subtype.val (LinearMap.congr_fun u.2 z.1)
  have hv : δ₂ (v.1 z.2) = z.2.val := by
    exact congrArg Subtype.val (LinearMap.congr_fun v.2 z.2)
  rw [hu, hv]
  exact congrArg Subtype.val ((R.split sr).apply_symm_apply r)

/-- The chosen total lift sends the two connecting-image blocks to the original lifts. -/
theorem totalMiddleImageSection_split
    (r₁ : LinearMap.range δ₁) (r₂ : LinearMap.range δ₂) :
    (totalMiddleImageSection E q₁ q₂ qT δ₁ δ₂ δT h
      hfirst hsecond hex₁ hex₂ hexT hexH sH hsH t ht u v).1
      ((connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hexH).split
        (connectingImageSection E δ₁ δ₂ δT h hfirst hsecond hexH
          sH hsH t ht) (r₁,r₂)) =
      E.split t (u.1 r₁, v.1 r₂) := by
  change E.split t
    ((u.1.prodMap v.1)
      (((connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hexH).split
        (connectingImageSection E δ₁ δ₂ δT h hfirst hsecond hexH
          sH hsH t ht)).symm
        (((connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hexH).split
          (connectingImageSection E δ₁ δ₂ δT h hfirst hsecond hexH
            sH hsH t ht)) (r₁,r₂)))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- THE actual two-by-two splitting identity. Its sole permutation crosses
the first connecting image with the second evaluation image. -/
theorem middleImage_split_square :
    (((middleImageRow q₁ δ₁ hex₁).split u).prodCongr
        ((middleImageRow q₂ δ₂ hex₂).split v)).trans (E.split t) =
      (LinearEquiv.prodProdProdComm ℂ
        (LinearMap.range q₁) (LinearMap.range δ₁)
        (LinearMap.range q₂) (LinearMap.range δ₂)).trans
        ((((evaluationImageRow E i q₁ q₂ qT δ₁ δT
            hmid hquot hfirst hex₁ hexT).split
          (evaluationImageSection E i q₁ q₂ qT δ₁ δ₂ δT
            hmid hquot hfirst hex₁ hex₂ hexT sH t ht)).prodCongr
          ((connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hexH).split
            (connectingImageSection E δ₁ δ₂ δT h hfirst hsecond hexH
              sH hsH t ht))).trans
          ((middleImageRow qT δT hexT).split
            (totalMiddleImageSection E q₁ q₂ qT δ₁ δ₂ δT h
              hfirst hsecond hex₁ hex₂ hexT hexH sH hsH t ht u v))) := by
  apply LinearEquiv.ext
  rintro ⟨⟨k₁,r₁⟩,⟨k₂,r₂⟩⟩
  change E.split t
      ((middleImageRow q₁ δ₁ hex₁).split u (k₁,r₁),
        (middleImageRow q₂ δ₂ hex₂).split v (k₂,r₂)) =
    (middleImageRow qT δT hexT).split
      (totalMiddleImageSection E q₁ q₂ qT δ₁ δ₂ δT h
        hfirst hsecond hex₁ hex₂ hexT hexH sH hsH t ht u v)
      (((evaluationImageRow E i q₁ q₂ qT δ₁ δT
          hmid hquot hfirst hex₁ hexT).split
        (evaluationImageSection E i q₁ q₂ qT δ₁ δ₂ δT
          hmid hquot hfirst hex₁ hex₂ hexT sH t ht) (k₁,k₂)),
        ((connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hexH).split
          (connectingImageSection E δ₁ δ₂ δT h hfirst hsecond hexH
            sH hsH t ht) (r₁,r₂)))
  rw [(middleImageRow qT δT hexT).split_apply,
    totalMiddleImageSection_split E q₁ q₂ qT δ₁ δ₂ δT h
      hfirst hsecond hex₁ hex₂ hexT hexH sH hsH t ht u v]
  change E.i (k₁.val + u.1 r₁) + t.1 (k₂.val + v.1 r₂) =
    (E.i k₁.val + t.1 k₂.val) + (E.i (u.1 r₁) + t.1 (v.1 r₂))
  rw [map_add, map_add]
  abel

end CompatibleImageSections

end ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Archimedean.ComplexPointInsertion

section ActualFiltrationSquares
variable {A₀ B₀ N₀ Q₁ Q₂ QT A₁ B₁ N₁ : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [AddCommGroup B₀] [Module ℂ B₀]
  [AddCommGroup N₀] [Module ℂ N₀] [AddCommGroup Q₁] [Module ℂ Q₁]
  [AddCommGroup Q₂] [Module ℂ Q₂] [AddCommGroup QT] [Module ℂ QT]
  [AddCommGroup A₁] [Module ℂ A₁] [AddCommGroup B₁] [Module ℂ B₁]
  [AddCommGroup N₁] [Module ℂ N₁]

/-- The actual H0 image rows form a filtration square, with no determinant premise. -/
theorem evaluationImage_filtration
    (E : ExactRow ℂ Q₁ QT Q₂) (f : A₀ →ₗ[ℂ] B₀) (i : B₀ →ₗ[ℂ] N₀)
    (q₁ : B₀ →ₗ[ℂ] Q₁) (q₂ : N₀ →ₗ[ℂ] Q₂) (qT : N₀ →ₗ[ℂ] QT)
    (δ₁ : Q₁ →ₗ[ℂ] A₁) (δT : QT →ₗ[ℂ] A₁)
    (hf : Function.Injective f) (hi : Function.Injective i)
    (hfq₁ : Function.Exact f q₁) (hiq₂ : Function.Exact i q₂)
    (hfiqT : Function.Exact (i ∘ₗ f) qT)
    (hmid : qT ∘ₗ i = E.i ∘ₗ q₁) (hquot : E.q ∘ₗ qT = q₂)
    (hfirst : δT ∘ₗ E.i = δ₁)
    (hex₁ : Function.Exact q₁ δ₁) (hexT : Function.Exact qT δT) :
    FiltrationSquare
      (firstImageRow f q₁ hf hfq₁)
      (firstImageRow i q₂ hi hiq₂)
      (evaluationImageRow E i q₁ q₂ qT δ₁ δT hmid hquot hfirst hex₁ hexT)
      (firstImageRow (i ∘ₗ f) qT (hi.comp hf) hfiqT) where
  injection := rfl
  middle := by
    apply LinearMap.ext
    intro b
    apply Subtype.ext
    exact LinearMap.congr_fun hmid b
  quotient := by
    apply LinearMap.ext
    intro n
    apply Subtype.ext
    exact LinearMap.congr_fun hquot n

/-- The actual H1 image rows form the second filtration square. -/
theorem connectingImage_filtration
    (E : ExactRow ℂ Q₁ QT Q₂)
    (δ₁ : Q₁ →ₗ[ℂ] A₁) (δ₂ : Q₂ →ₗ[ℂ] B₁) (δT : QT →ₗ[ℂ] A₁)
    (h : A₁ →ₗ[ℂ] B₁) (g : B₁ →ₗ[ℂ] N₁)
    (hfirst : δT ∘ₗ E.i = δ₁) (hsecond : h ∘ₗ δT = δ₂ ∘ₗ E.q)
    (hex₁ : Function.Exact δ₁ h) (hex₂ : Function.Exact δ₂ g)
    (hexT : Function.Exact δT (g ∘ₗ h))
    (hh : Function.Surjective h) (hg : Function.Surjective g) :
    FiltrationSquare
      (connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hex₁)
      (lastImageRow δT (g ∘ₗ h) hexT (hg.comp hh))
      (lastImageRow δ₂ g hex₂ hg)
      (lastImageRow δ₁ h hex₁ hh) where
  injection := rfl
  middle := rfl
  quotient := rfl

end ActualFiltrationSquares

/-- Identify the accepted evaluation map with the ORIGINAL acyclic contraction,
after the actual tensor flip. No scalar or determinant frame is inserted. -/
theorem topExteriorEvaluation_eq_acyclic
    (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    (topExteriorEvaluationEquiv V).toLinearMap =
      (ArithCoh.FiniteHermitian.acyclicContraction
        (n := Module.finrank ℂ V) (LinearEquiv.refl ℂ V)).comp
        (TensorProduct.comm ℂ (Module.Dual ℂ (TopExterior V))
          (TopExterior V)).toLinearMap := by
  apply TensorProduct.ext'
  intro φ v
  change φ v = φ (exteriorPower.map (Module.finrank ℂ V)
    (LinearMap.id : V →ₗ[ℂ] V) v)
  rw [exteriorPower.map_id, LinearMap.id_apply]

end ArithCoh.Archimedean.ComplexPointInsertion

namespace ArithCoh.Archimedean.ComplexPointInsertion

section ActualImageInsertion
variable {A₀ B₀ Q A₁ B₁ : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
  [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
  [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]

/-- The accepted five-term construction applied to the original four arrows.
The image subspaces and all three row maps are constructed here. -/
def imageFiveTermInsertion
    (f : A₀ →ₗ[ℂ] B₀) (q : B₀ →ₗ[ℂ] Q)
    (δ : Q →ₗ[ℂ] A₁) (h : A₁ →ₗ[ℂ] B₁)
    (hf : Function.Injective f) (h₀ : Function.Exact f q)
    (hQ : Function.Exact q δ) (h₁ : Function.Exact δ h)
    (hh : Function.Surjective h) :
    (CohomologyLine A₀ A₁ ⊗[ℂ] TopExterior Q) ≃ₗ[ℂ] CohomologyLine B₀ B₁ :=
  fiveTermExteriorMap (rowExterior (firstImageRow f q hf h₀))
    (rowExterior (middleImageRow q δ hQ)) (rowExterior (lastImageRow δ h h₁ hh))

end ActualImageInsertion

section FiniteImageTransitivity
variable {A₀ B₀ N₀ Q₁ Q₂ QT A₁ B₁ N₁ : Type*}
  [AddCommGroup A₀] [Module ℂ A₀] [FiniteDimensional ℂ A₀]
  [AddCommGroup B₀] [Module ℂ B₀] [FiniteDimensional ℂ B₀]
  [AddCommGroup N₀] [Module ℂ N₀] [FiniteDimensional ℂ N₀]
  [AddCommGroup Q₁] [Module ℂ Q₁] [FiniteDimensional ℂ Q₁]
  [AddCommGroup Q₂] [Module ℂ Q₂] [FiniteDimensional ℂ Q₂]
  [AddCommGroup QT] [Module ℂ QT] [FiniteDimensional ℂ QT]
  [AddCommGroup A₁] [Module ℂ A₁] [FiniteDimensional ℂ A₁]
  [AddCommGroup B₁] [Module ℂ B₁] [FiniteDimensional ℂ B₁]
  [AddCommGroup N₁] [Module ℂ N₁] [FiniteDimensional ℂ N₁]

/-- Determinant transitivity from the ACTUAL finite cohomology arrows.
The quotient row, exactness, and original naturality squares are linear data;
there is no determinant compatibility premise and δ may be nonzero. -/
theorem finiteImageInsertion_transitivity
    (E : ExactRow ℂ Q₁ QT Q₂) (f : A₀ →ₗ[ℂ] B₀) (i : B₀ →ₗ[ℂ] N₀)
    (q₁ : B₀ →ₗ[ℂ] Q₁) (q₂ : N₀ →ₗ[ℂ] Q₂) (qT : N₀ →ₗ[ℂ] QT)
    (δ₁ : Q₁ →ₗ[ℂ] A₁) (δ₂ : Q₂ →ₗ[ℂ] B₁) (δT : QT →ₗ[ℂ] A₁)
    (h : A₁ →ₗ[ℂ] B₁) (g : B₁ →ₗ[ℂ] N₁)
    (hf : Function.Injective f) (hi : Function.Injective i)
    (hfq₁ : Function.Exact f q₁) (hiq₂ : Function.Exact i q₂)
    (hfiqT : Function.Exact (i ∘ₗ f) qT)
    (hex₁ : Function.Exact q₁ δ₁) (hex₂ : Function.Exact q₂ δ₂)
    (hexT : Function.Exact qT δT)
    (hexH : Function.Exact δ₁ h) (hexG : Function.Exact δ₂ g)
    (hexHT : Function.Exact δT (g ∘ₗ h))
    (hh : Function.Surjective h) (hg : Function.Surjective g)
    (hmid : qT ∘ₗ i = E.i ∘ₗ q₁) (hquot : E.q ∘ₗ qT = q₂)
    (hfirst : δT ∘ₗ E.i = δ₁) (hsecond : h ∘ₗ δT = δ₂ ∘ₗ E.q)
    (z : CohomologyLine A₀ A₁) (u : TopExterior Q₁) (v : TopExterior Q₂) :
    imageFiveTermInsertion (i ∘ₗ f) qT δT (g ∘ₗ h)
      (hi.comp hf) hfiqT hexT hexHT (hg.comp hh)
      (z ⊗ₜ[ℂ] rowExterior E (u ⊗ₜ[ℂ] v)) =
      (-1 : ℂ) ^ (Module.finrank ℂ (LinearMap.range δ₁) *
        Module.finrank ℂ (LinearMap.range q₂)) •
        imageFiveTermInsertion i q₂ δ₂ g hi hiq₂ hex₂ hexG hg
          (imageFiveTermInsertion f q₁ δ₁ h hf hfq₁ hex₁ hexH hh
            (z ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) := by
  let F₁ := firstImageRow f q₁ hf hfq₁
  let M₁ := middleImageRow q₁ δ₁ hex₁
  let L₁ := lastImageRow δ₁ h hexH hh
  let F₂ := firstImageRow i q₂ hi hiq₂
  let M₂ := middleImageRow q₂ δ₂ hex₂
  let L₂ := lastImageRow δ₂ g hexG hg
  let FT := firstImageRow (i ∘ₗ f) qT (hi.comp hf) hfiqT
  let MT := middleImageRow qT δT hexT
  let LT := lastImageRow δT (g ∘ₗ h) hexHT (hg.comp hh)
  let K := evaluationImageRow E i q₁ q₂ qT δ₁ δT hmid hquot hfirst hex₁ hexT
  let R := connectingImageRow E δ₁ δ₂ δT h hfirst hsecond hexH
  let sH := L₁.chooseSection
  obtain ⟨c,t,hc,ht,hshear⟩ := exists_connecting_compatible_section
    E δ₁ δT δ₂ h hfirst hsecond hexH sH.1 sH.2 E.chooseSection
  let s₁ := M₁.chooseSection
  let s₂ := M₂.chooseSection
  let sK := evaluationImageSection E i q₁ q₂ qT δ₁ δ₂ δT
    hmid hquot hfirst hex₁ hex₂ hexT sH.1 t ht
  let sR := connectingImageSection E δ₁ δ₂ δT h hfirst hsecond hexH
    sH.1 sH.2 t ht
  let sT := totalMiddleImageSection E q₁ q₂ qT δ₁ δ₂ δT h
    hfirst hsecond hex₁ hex₂ hexT hexH sH.1 sH.2 t ht s₁ s₂
  have H₀ : FiltrationSquare F₁ F₂ K FT :=
    evaluationImage_filtration E f i q₁ q₂ qT δ₁ δT hf hi
      hfq₁ hiq₂ hfiqT hmid hquot hfirst hex₁ hexT
  have H₁ : FiltrationSquare R LT L₂ L₁ :=
    connectingImage_filtration E δ₁ δ₂ δT h g hfirst hsecond
      hexH hexG hexHT hh hg
  have hSquare :
      ((M₁.split s₁).prodCongr (M₂.split s₂)).trans (E.split t) =
        (LinearEquiv.prodProdProdComm ℂ
          (LinearMap.range q₁) (LinearMap.range δ₁)
          (LinearMap.range q₂) (LinearMap.range δ₂)).trans
          (((K.split sK).prodCongr (R.split sR)).trans (MT.split sT)) :=
    middleImage_split_square E i q₁ q₂ qT δ₁ δ₂ δT h
      hmid hquot hfirst hsecond hex₁ hex₂ hexT hexH
      sH.1 sH.2 t ht s₁ s₂
  exact fiveTermExterior_transitivity
    F₁ M₁ L₁ F₂ M₂ L₂ FT MT LT E K R H₀ H₁
    t s₁ s₂ sK sR sT hSquare z u v

/-- Exactness identifies the exponent's second image with the original
connecting kernel; the displayed dimension is not an ad hoc rank. -/
theorem evaluationImage_finrank_eq_connectingKernel
    (q : N₀ →ₗ[ℂ] Q₂) (δ : Q₂ →ₗ[ℂ] B₁) (he : Function.Exact q δ) :
    Module.finrank ℂ (LinearMap.range q) = Module.finrank ℂ (LinearMap.ker δ) := by
  rw [← LinearMap.exact_iff.mp he]

end FiniteImageTransitivity

end ArithCoh.Archimedean.ComplexPointInsertion


universe w v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The literal cokernel sequence of a monomorphism is short exact. -/
theorem cokernelSequence_shortExact {A M : C} (f : A ⟶ M) [Mono f] :
    (ShortComplex.cokernelSequence f).ShortExact where
  exact := ShortComplex.cokernelSequence_exact f
  mono_f := inferInstanceAs (Mono f)


section Composable

variable {A M N : C} (f : A ⟶ M) (g : M ⟶ N)

/-- The actual cokernel filtration of the two original morphisms. -/
abbrev filtration := ArithCoh.DRR.Divisor.cokernelFiltration f g

/-- The actual short exact quotient filtration, using only monicity of g. -/
theorem filtration_shortExact [Mono g] : (filtration f g).ShortExact :=
  ArithCoh.DRR.Divisor.cokernelFiltration_shortExact f g


end Composable

section Ext

variable [HasExt.{w} C]

/-- Naturality of the actual connecting map, expressed as Yoneda composition. -/
theorem extConnecting_natural {S S' : ShortComplex C}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S')
    {T : C} {q : ℕ} (x : Ext T S.X₃ q) :
    (x.comp hS.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (q + 1)) =
      (x.comp (Ext.mk₀ φ.τ₃) (add_zero q)).comp hS'.extClass rfl := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    ArithCoh.SheafCoh.extClass_naturality hS hS' φ]


end Ext

section OriginalQuotient

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- Canonical identification with the original quotient, determined by projection. -/
def cokernelIsoOriginal : cokernel S.f ≅ S.X₃ :=
  (cokernelIsCokernel S.f).coconePointUniqueUpToIso hS.gIsCokernel

@[reassoc (attr := simp)]
theorem cokernelIsoOriginal_π :
    cokernel.π S.f ≫ (cokernelIsoOriginal hS).hom = S.g := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel S.f) hS.gIsCokernel WalkingParallelPair.one

@[reassoc (attr := simp)]
theorem cokernelIsoOriginal_inv_π :
    S.g ≫ (cokernelIsoOriginal hS).inv = cokernel.π S.f := by
  exact IsColimit.comp_coconePointUniqueUpToIso_inv
    (cokernelIsCokernel S.f) hS.gIsCokernel WalkingParallelPair.one


end OriginalQuotient

section ExactImage

variable {D : Type u'} [Category.{v'} D] [Abelian D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

variable [HasExt.{w} D]

/-- Naturality after applying an actual exact functor to the original rows. -/
theorem mapped_extConnecting_natural {S S' : ShortComplex C}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (φ : S ⟶ S')
    {T : D} {q : ℕ} (x : Ext T (F.obj S.X₃) q) :
    (x.comp (hS.map_of_exact F).extClass rfl).comp
        (Ext.mk₀ (F.map φ.τ₁)) (add_zero (q + 1)) =
      (x.comp (Ext.mk₀ (F.map φ.τ₃)) (add_zero q)).comp
        (hS'.map_of_exact F).extClass rfl :=
  extConnecting_natural (hS.map_of_exact F) (hS'.map_of_exact F)
    ((F.mapShortComplex).map φ) x


end ExactImage

section SupportedEndpoints

variable {A M N Q₁ Q₂ : C} {f : A ⟶ M} {g : M ⟶ N}
  {q₁ : M ⟶ Q₁} {q₂ : N ⟶ Q₂}
  {w₁ : f ≫ q₁ = 0} {w₂ : g ≫ q₂ = 0}
  (h₁ : (ShortComplex.mk f q₁ w₁).ShortExact)
  (h₂ : (ShortComplex.mk g q₂ w₂).ShortExact)

/-- The original supported endpoints and the actual composite cokernel.
The endpoint identifications are projection-normalized canonical cokernel isos. -/
def supportedFiltration : ShortComplex C :=
  ShortComplex.mk
    ((cokernelIsoOriginal h₁).inv ≫ (filtration f g).f)
    ((filtration f g).g ≫ (cokernelIsoOriginal h₂).hom) (by
      calc
        ((cokernelIsoOriginal h₁).inv ≫ (filtration f g).f) ≫
            ((filtration f g).g ≫ (cokernelIsoOriginal h₂).hom) =
          (cokernelIsoOriginal h₁).inv ≫
            (((filtration f g).f ≫ (filtration f g).g) ≫
              (cokernelIsoOriginal h₂).hom) := by
                simp only [Category.assoc]
        _ = 0 := by
          rw [(filtration f g).zero, zero_comp, comp_zero])

/-- The actual cokernel filtration and supported-endpoint filtration differ
only by the canonical endpoint identifications. -/
def supportedFiltrationIso :
    filtration f g ≅ supportedFiltration h₁ h₂ :=
  ShortComplex.isoMk (cokernelIsoOriginal h₁) (Iso.refl _)
    (cokernelIsoOriginal h₂)
    (by
      change (cokernelIsoOriginal h₁).hom ≫
          ((cokernelIsoOriginal h₁).inv ≫ (filtration f g).f) =
        (filtration f g).f ≫ 𝟙 _
      simp)
    (by
      change 𝟙 _ ≫
          ((filtration f g).g ≫ (cokernelIsoOriginal h₂).hom) =
        (filtration f g).g ≫ (cokernelIsoOriginal h₂).hom
      simp)

theorem supportedFiltration_shortExact :
    (supportedFiltration h₁ h₂).ShortExact := by
  letI : Mono g := h₂.mono_f
  exact ShortComplex.shortExact_of_iso (supportedFiltrationIso h₁ h₂)
    (filtration_shortExact f g)

include h₁ h₂ in
theorem supportedTotal_shortExact :
    (ShortComplex.cokernelSequence (f ≫ g)).ShortExact := by
  letI : Mono f := h₁.mono_f
  letI : Mono g := h₂.mono_f
  exact cokernelSequence_shortExact (f ≫ g)

/-- Original first supported row to the actual composite cokernel row. -/
def firstOriginalToTotal :
    ShortComplex.mk f q₁ w₁ ⟶
      ShortComplex.cokernelSequence (f ≫ g) where
  τ₁ := 𝟙 A
  τ₂ := g
  τ₃ := (supportedFiltration h₁ h₂).f
  comm₁₂ := by
    change 𝟙 A ≫ (f ≫ g) = f ≫ g
    simp
  comm₂₃ := by
    change g ≫ cokernel.π (f ≫ g) =
      q₁ ≫ ((cokernelIsoOriginal h₁).inv ≫ (filtration f g).f)
    rw [← Category.assoc, cokernelIsoOriginal_inv_π h₁]
    exact (ArithCoh.DRR.Divisor.cokernelFiltration_first_π f g).symm

/-- Actual composite cokernel row to the original second supported row. -/
def totalToSecondOriginal :
    ShortComplex.cokernelSequence (f ≫ g) ⟶
      ShortComplex.mk g q₂ w₂ where
  τ₁ := f
  τ₂ := 𝟙 N
  τ₃ := (supportedFiltration h₁ h₂).g
  comm₁₂ := by
    change f ≫ g = (f ≫ g) ≫ 𝟙 N
    simp
  comm₂₃ := by
    change 𝟙 N ≫ q₂ = cokernel.π (f ≫ g) ≫
      ((filtration f g).g ≫ (cokernelIsoOriginal h₂).hom)
    rw [Category.id_comp, ← Category.assoc,
      ArithCoh.DRR.Divisor.cokernelFiltration_second_π f g,
      cokernelIsoOriginal_π h₂]

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w} D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The first connecting square has the original supported connecting map. -/
theorem supported_first_connecting_square {T : D} {n : ℕ}
    (x : Ext T (F.obj Q₁) n) :
    (x.comp (Ext.mk₀ (F.map (supportedFiltration h₁ h₂).f))
      (add_zero n)).comp
        ((supportedTotal_shortExact h₁ h₂).map_of_exact F).extClass rfl =
      x.comp (h₁.map_of_exact F).extClass rfl := by
  have hh := mapped_extConnecting_natural F h₁
    (supportedTotal_shortExact h₁ h₂) (firstOriginalToTotal h₁ h₂) x
  change (x.comp (h₁.map_of_exact F).extClass rfl).comp
      (Ext.mk₀ (F.map (𝟙 A))) (add_zero (n + 1)) =
    (x.comp (Ext.mk₀ (F.map (supportedFiltration h₁ h₂).f))
      (add_zero n)).comp
        ((supportedTotal_shortExact h₁ h₂).map_of_exact F).extClass rfl at hh
  rw [F.map_id] at hh
  exact hh.symm.trans (Ext.comp_mk₀_id
    (x.comp (h₁.map_of_exact F).extClass rfl))

/-- The second connecting square has the original supported connecting map. -/
theorem supported_second_connecting_square {T : D} {n : ℕ}
    (x : Ext T (F.obj (cokernel (f ≫ g))) n) :
    (x.comp
      ((supportedTotal_shortExact h₁ h₂).map_of_exact F).extClass rfl).comp
        (Ext.mk₀ (F.map f)) (add_zero (n + 1)) =
      (x.comp (Ext.mk₀ (F.map (supportedFiltration h₁ h₂).g))
        (add_zero n)).comp (h₂.map_of_exact F).extClass rfl :=
  mapped_extConnecting_natural F (supportedTotal_shortExact h₁ h₂) h₂
    (totalToSecondOriginal h₁ h₂) x

end SupportedEndpoints

end ArithCoh.Archimedean.ComplexPointInsertion.OriginalCokernel
