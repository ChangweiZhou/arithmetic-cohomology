module

public import RequestProject.ProjectiveTwists.CoordinateFrame
public import RequestProject.ProjectiveTwists.LocalizationRestriction

/-!
# Frames after further localization

A coordinate remains a genuine unit on intersections. Its integer-power frame
commutes with the actual further-localization maps, over the existing maps of
degree-zero homogeneous rings.
-/

@[expose] public section
noncomputable section
open HomogeneousLocalization SetLike
namespace ArithCoh.ProjectiveTwists

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (S : Submonoid A)

/-- Multiplication by an actual homogeneous unit, with explicit inverse degree. -/
def unitDegreeFrameMap (n : ℤ) (u : (Localization S)ˣ)
    (hu : IsLocalizedDegree 𝒜 S n u) :
    HomogeneousLocalization 𝒜 S →ₗ[HomogeneousLocalization 𝒜 S] localizedDegree 𝒜 S n where
  toFun r := ⟨(u : Localization S) * r.val, by
    simpa only [add_zero] using isLocalizedDegree_mul 𝒜 S hu
      (val_isLocalizedDegree_zero 𝒜 S r)⟩
  map_add' r s := Subtype.ext (by
    change _ * (r + s).val = _ * r.val + _ * s.val
    rw [HomogeneousLocalization.val_add, mul_add])
  map_smul' r s := Subtype.ext (by
    change _ * (r * s).val = r.val * (_ * s.val)
    rw [HomogeneousLocalization.val_mul, mul_left_comm])

theorem unitDegreeFrameMap_bijective (n : ℤ) (u : (Localization S)ˣ)
    (hu : IsLocalizedDegree 𝒜 S n u) (hv : IsLocalizedDegree 𝒜 S (-n) (u⁻¹ : (Localization S)ˣ)) :
    Function.Bijective (unitDegreeFrameMap 𝒜 S n u hu) := by
  constructor
  · intro r s h
    apply HomogeneousLocalization.val_injective S
    exact (Units.mul_right_inj u).1 (congrArg Subtype.val h)
  · intro x
    let y : localizedDegree 𝒜 S 0 :=
      ⟨(u⁻¹ : (Localization S)ˣ) * x.val, by
        simpa only [neg_add_cancel] using isLocalizedDegree_mul 𝒜 S hv x.property⟩
    refine ⟨(degreeZeroEquiv 𝒜 S).symm y, Subtype.ext ?_⟩
    have hy := congrArg Subtype.val ((degreeZeroEquiv 𝒜 S).apply_symm_apply y)
    change ((degreeZeroEquiv 𝒜 S).symm y).val = y.val at hy
    change (u : Localization S) * _ = x.val
    rw [hy]
    exact Units.mul_inv_cancel_left _ _

/-- An actual homogeneous unit yields a proved free frame. -/
def unitDegreeFrame (n : ℤ) (u : (Localization S)ˣ)
    (hu : IsLocalizedDegree 𝒜 S n u) (hv : IsLocalizedDegree 𝒜 S (-n) (u⁻¹ : (Localization S)ˣ)) :
    HomogeneousLocalization 𝒜 S ≃ₗ[HomogeneousLocalization 𝒜 S] localizedDegree 𝒜 S n :=
  LinearEquiv.ofBijective (unitDegreeFrameMap 𝒜 S n u hu)
    (unitDegreeFrameMap_bijective 𝒜 S n u hu hv)

variable {S}

/-- The coordinate power remains an actual unit after inverting a product. -/
def coordinatePowerAtProduct {f g x : A} (hx : x = f * g) (n : ℤ) : (Localization.Away x)ˣ :=
  Units.map (awayLocalizationMap (show f ∣ x from ⟨g, hx⟩)).toMonoidHom (coordinateUnit f ^ n)

theorem coordinatePowerAtProduct_degree {f g x : A} {e : ℕ} (hf : f ∈ 𝒜 1)
    (hg : g ∈ 𝒜 e) (hx : x = f * g) (n : ℤ) :
    IsLocalizedDegree 𝒜 (Submonoid.powers x) n (coordinatePowerAtProduct hx n) :=
  awayLocalizationMap_degree 𝒜 hg hx (coordinateUnit_zpow_degree 𝒜 f hf n)

theorem coordinatePowerAtProduct_inv_degree {f g x : A} {e : ℕ} (hf : f ∈ 𝒜 1)
    (hg : g ∈ 𝒜 e) (hx : x = f * g) (n : ℤ) :
    IsLocalizedDegree 𝒜 (Submonoid.powers x) (-n)
      ((coordinatePowerAtProduct hx n)⁻¹ : (Localization.Away x)ˣ) := by
  simpa only [coordinatePowerAtProduct, zpow_neg, map_inv] using
    coordinatePowerAtProduct_degree 𝒜 hf hg hx (-n)

/-- The actual Xi^n frame on every further homogeneous product-localization. -/
def coordinateFrameAtProduct {f g x : A} {e : ℕ} (hf : f ∈ 𝒜 1)
    (hg : g ∈ 𝒜 e) (hx : x = f * g) (n : ℤ) :
    Away 𝒜 x ≃ₗ[Away 𝒜 x] localizedDegree 𝒜 (Submonoid.powers x) n :=
  unitDegreeFrame 𝒜 (Submonoid.powers x) n (coordinatePowerAtProduct hx n)
    (coordinatePowerAtProduct_degree 𝒜 hf hg hx n)
    (coordinatePowerAtProduct_inv_degree 𝒜 hf hg hx n)

/-- The local free-frame diagram commutes with genuine localization restrictions. -/
theorem coordinateFrame_restriction {f g x : A} {e : ℕ} (hf : f ∈ 𝒜 1)
    (hg : g ∈ 𝒜 e) (hx : x = f * g) (n : ℤ) (r : Away 𝒜 f) :
    localizedDegreeRestriction 𝒜 hg hx n (coordinateFrame 𝒜 f hf n r) =
      coordinateFrameAtProduct 𝒜 hf hg hx n (HomogeneousLocalization.awayMap 𝒜 hg hx r) := by
  apply Subtype.ext
  change awayLocalizationMap (show f ∣ x from ⟨g, hx⟩)
      ((coordinateUnit f ^ n : (Localization.Away f)ˣ) * r.val) =
    awayLocalizationMap (show f ∣ x from ⟨g, hx⟩)
      (coordinateUnit f ^ n : (Localization.Away f)ˣ) *
        (HomogeneousLocalization.awayMap 𝒜 hg hx r).val
  rw [map_mul, awayLocalizationMap_val 𝒜 hg hx]

end ArithCoh.ProjectiveTwists
