module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The actual affine pullback section kernel, obtained from the ring-pushout
universal property. No desired kernel equality is supplied. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace ArithCoh.Faltings.Calculus

/-- In a ring pushout, base changing a surjection extends its actual kernel. -/
theorem ringPushout_kernel_of_surjective
    {A B C D : CommRingCat} (f : A ⟶ B) (g : A ⟶ C)
    (i : B ⟶ D) (j : C ⟶ D) (H : IsPushout f g i j)
    (hg : Function.Surjective g.hom) :
    RingHom.ker i.hom = (RingHom.ker g.hom).map f.hom := by
  let J := (RingHom.ker g.hom).map f.hom
  let q : B →+* B ⧸ J := Ideal.Quotient.mk J
  have hk : RingHom.ker g.hom ≤ RingHom.ker (q.comp f.hom) := by
    intro a ha
    change q (f.hom a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.hom ha)
  let k : C →+* B ⧸ J := g.hom.liftOfSurjective hg ⟨q.comp f.hom, hk⟩
  have hw : f ≫ CommRingCat.ofHom q = g ≫ CommRingCat.ofHom k := by
    ext a
    exact (g.hom.liftOfSurjective_comp_apply hg ⟨q.comp f.hom, hk⟩ a).symm
  let d : D ⟶ CommRingCat.of (B ⧸ J) :=
    H.desc (CommRingCat.ofHom q) (CommRingCat.ofHom k) hw
  apply le_antisymm
  · intro b hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hq : d.hom (i.hom b) = q b :=
      ConcreteCategory.congr_hom (H.inl_desc (CommRingCat.ofHom q)
        (CommRingCat.ofHom k) hw) b
    change i.hom b = 0 at hb
    rw [hb, map_zero] at hq
    exact hq.symm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change i.hom (f.hom a) = 0
    have h := ConcreteCategory.congr_hom H.w a
    change g.hom a = 0 at ha
    change i.hom (f.hom a) = j.hom (g.hom a) at h
    rw [h, ha, map_zero]

/-- The genuine global-section square of an affine scheme pullback is a
ring pushout, with its original maps. -/
theorem affinePullback_appTop_isPushout
    {X Y S T : Scheme} [IsAffine X] [IsAffine S] [IsAffine T]
    {f : T ⟶ S} {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) :
    IsPushout iX.appTop f.appTop g.appTop iY.appTop := by
  have hT : (⊤ : T.Opens) ≤ f ⁻¹ᵁ (⊤ : S.Opens) := by simp
  have hX : (⊤ : X.Opens) ≤ iX ⁻¹ᵁ (⊤ : S.Opens) := by simp
  have hY : (⊤ : Y.Opens) = g ⁻¹ᵁ (⊤ : X.Opens) ⊓ iY ⁻¹ᵁ (⊤ : T.Opens) := by simp
  haveI := isIso_pushoutSection_of_isAffineOpen H hT hX hY
    (isAffineOpen_top S) (isAffineOpen_top T) (isAffineOpen_top X)
  simpa [Scheme.Hom.appLE, Scheme.Hom.appTop] using
    (isIso_pushoutSection_iff H hT hX hY).mp inferInstance

/-- Exact kernel on the original affine section maps for a closed pullback. -/
theorem affineClosedPullback_appTop_kernel
    {X Y S T : Scheme} [IsAffine X] [IsAffine S] [IsAffine T]
    {f : T ⟶ S} [IsClosedImmersion f]
    {g : Y ⟶ X} {iX : X ⟶ S} {iY : Y ⟶ T}
    (H : IsPullback g iY iX f) :
    RingHom.ker g.appTop.hom = (RingHom.ker f.appTop.hom).map iX.appTop.hom :=
  ringPushout_kernel_of_surjective iX.appTop f.appTop g.appTop iY.appTop
    (affinePullback_appTop_isPushout H) (f.app_surjective ⊤ (isAffineOpen_top S))

end ArithCoh.Faltings.Calculus

