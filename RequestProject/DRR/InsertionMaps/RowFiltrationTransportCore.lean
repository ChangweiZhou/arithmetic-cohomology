module

public import RequestProject.DRR.InsertionMaps.RowFiltrationCore

/-! Existing generic original-quotient algebra, isolated from the uncompiled curve attachment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A B C D E F : Type*}
  [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]
  [AddCommGroup C] [Module R C]
  [AddCommGroup D] [Module R D]
  [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]

/-- Original short exact row with its quotient coordinate
transported by an honest integral automorphism. -/
def ExactRow.transportQuotient
    (V : ExactRow R A D F) (θ : F ≃ₗ[R] F) :
    ExactRow R A D F where
  i := V.i
  q := θ.toLinearMap ∘ₗ V.q
  injective := V.injective
  surjective := θ.surjective.comp V.surjective
  exact := by
    intro x
    change θ (V.q x) = 0 ↔ ∃ a, V.i a = x
    constructor
    · intro hx
      apply (V.exact x).mp
      apply θ.injective
      simpa only [map_zero] using hx
    · intro hx
      have h := (V.exact x).mpr hx
      rw [h, map_zero]

/-- Original short exact row with its MIDDLE term's coordinates
conjugated by the SAME integral automorphism. -/
def ExactRow.transportMiddle
    (U : ExactRow R C F E) (θ : F ≃ₗ[R] F) :
    ExactRow R C F E where
  i := θ.toLinearMap ∘ₗ U.i
  q := U.q ∘ₗ θ.symm.toLinearMap
  injective := θ.injective.comp U.injective
  surjective := by
    intro e
    obtain ⟨f,hf⟩ := U.surjective e
    refine ⟨θ f, ?_⟩
    change U.q (θ.symm (θ f)) = e
    rw [LinearEquiv.symm_apply_apply]
    exact hf
  exact := by
    intro f
    change U.q (θ.symm f) = 0 ↔ ∃ c, θ (U.i c) = f
    constructor
    · intro hf
      obtain ⟨c,hc⟩ := (U.exact (θ.symm f)).mp hf
      refine ⟨c, ?_⟩
      have hh := congrArg θ hc
      exact hh.trans (θ.apply_symm_apply f)
    · rintro ⟨c,hc⟩
      apply (U.exact (θ.symm f)).mpr
      refine ⟨c, ?_⟩
      rw [← hc, θ.symm_apply_apply]

/-- The FOUR genuine exact rows still form a filtration square
after transporting the total QUOTIENT and the supported
MIDDLE via the SAME integral automorphism.

All three squares are proved from the EXISTING map equalities,
not from any determinant-line assumption. -/
theorem FiltrationSquare.transportTotalQuotient
    {P : ExactRow R A B C} {Q : ExactRow R B D E}
    {U : ExactRow R C F E} {V : ExactRow R A D F}
    (H : FiltrationSquare P Q U V) (θ : F ≃ₗ[R] F) :
    FiltrationSquare P Q
      (U.transportMiddle θ) (V.transportQuotient θ) where
  injection := H.injection
  middle := by
    apply LinearMap.ext
    intro b
    change θ (V.q (Q.i b)) = θ (U.i (P.q b))
    exact congrArg θ (LinearMap.congr_fun H.middle b)
  quotient := by
    apply LinearMap.ext
    intro d
    change U.q (θ.symm (θ (V.q d))) = Q.q d
    rw [θ.symm_apply_apply]
    exact LinearMap.congr_fun H.quotient d

end ArithCoh.DRR.InsertionMaps
