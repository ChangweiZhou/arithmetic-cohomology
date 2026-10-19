module

public import RequestProject.ProjectiveTwists.LocalizedDegree

/-!
# Genuine integer-power local frames

If f is homogeneous of degree one, its actual image in A[f⁻¹] is a unit.
Multiplication by its integer power identifies the degree-zero homogeneous
localization with the actual degree-n fraction module, including negative n.
-/

@[expose] public section

noncomputable section

open HomogeneousLocalization SetLike

namespace ArithCoh.ProjectiveTwists

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A)

/-- The actual localized coordinate, with its actual localized inverse. -/
def coordinateUnit : (Localization.Away f)ˣ where
  val := algebraMap A (Localization.Away f) f
  inv := IsLocalization.Away.invSelf f
  val_inv := IsLocalization.Away.mul_invSelf f
  inv_val := by rw [mul_comm, IsLocalization.Away.mul_invSelf]

/-- A degree-one coordinate has degree one after localization. -/
theorem coordinateUnit_degree (hf : f ∈ 𝒜 1) :
    IsLocalizedDegree 𝒜 (Submonoid.powers f) 1 (coordinateUnit f : Localization.Away f) := by
  refine Or.inr ⟨f, 1, 1, 0, hf, ?_, by omega, ?_⟩
  · exact SetLike.one_mem_graded 𝒜
  · exact (Localization.mk_one_eq_algebraMap f).symm

/-- Its inverse is the genuine fraction 1/f, of degree minus one. -/
theorem coordinateUnit_inv_degree (hf : f ∈ 𝒜 1) :
    IsLocalizedDegree 𝒜 (Submonoid.powers f) (-1)
      ((coordinateUnit f)⁻¹ : (Localization.Away f)ˣ) := by
  refine Or.inr ⟨1, ⟨f, Submonoid.mem_powers f⟩, 0, 1,
    SetLike.one_mem_graded 𝒜, hf, by omega, ?_⟩
  exact (Localization.mk_eq_mk'_apply 1 _).symm

/-- Every integer power has its actual integer degree. -/
theorem coordinateUnit_zpow_degree (hf : f ∈ 𝒜 1) (n : ℤ) :
    IsLocalizedDegree 𝒜 (Submonoid.powers f) n
      ((coordinateUnit f) ^ n : (Localization.Away f)ˣ) := by
  induction n using Int.induction_on with
  | zero =>
    simpa only [zpow_zero, Units.val_one, HomogeneousLocalization.val_one] using
      val_isLocalizedDegree_zero 𝒜 (Submonoid.powers f) 1
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul]
    exact isLocalizedDegree_mul 𝒜 _ ih (coordinateUnit_degree 𝒜 f hf)
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul]
    simpa only [sub_eq_add_neg] using
      isLocalizedDegree_mul 𝒜 _ ih (coordinateUnit_inv_degree 𝒜 f hf)

/-- Multiplication by f^n, linear over the existing degree-zero ring. -/
def coordinateFrameMap (hf : f ∈ 𝒜 1) (n : ℤ) :
    Away 𝒜 f →ₗ[Away 𝒜 f] localizedDegree 𝒜 (Submonoid.powers f) n where
  toFun r := ⟨(coordinateUnit f ^ n : (Localization.Away f)ˣ) * r.val, by
    simpa only [add_zero] using isLocalizedDegree_mul 𝒜 _
      (coordinateUnit_zpow_degree 𝒜 f hf n) (val_isLocalizedDegree_zero 𝒜 _ r)⟩
  map_add' r s := Subtype.ext (by
    change _ * (r + s).val = _ * r.val + _ * s.val
    rw [HomogeneousLocalization.val_add, mul_add])
  map_smul' r s := Subtype.ext (by
    change _ * (r * s).val = r.val * (_ * s.val)
    rw [HomogeneousLocalization.val_mul, mul_left_comm])

/-- The frame has inverse multiplication by f^(-n), followed by the
canonical identification of the degree-zero piece. -/
theorem coordinateFrameMap_bijective (hf : f ∈ 𝒜 1) (n : ℤ) :
    Function.Bijective (coordinateFrameMap 𝒜 f hf n) := by
  constructor
  · intro r s h
    apply HomogeneousLocalization.val_injective (Submonoid.powers f)
    exact (Units.mul_right_inj (coordinateUnit f ^ n)).1 (congrArg Subtype.val h)
  · intro x
    let y : localizedDegree 𝒜 (Submonoid.powers f) 0 :=
      ⟨(coordinateUnit f ^ (-n) : (Localization.Away f)ˣ) * x.val, by
        simpa only [neg_add_cancel] using isLocalizedDegree_mul 𝒜 _
          (coordinateUnit_zpow_degree 𝒜 f hf (-n)) x.property⟩
    refine ⟨(degreeZeroEquiv 𝒜 (Submonoid.powers f)).symm y, Subtype.ext ?_⟩
    have hy := congrArg Subtype.val
      ((degreeZeroEquiv 𝒜 (Submonoid.powers f)).apply_symm_apply y)
    change ((degreeZeroEquiv 𝒜 (Submonoid.powers f)).symm y).val = y.val at hy
    change (coordinateUnit f ^ n : (Localization.Away f)ˣ) * _ = x.val
    rw [hy]
    change (coordinateUnit f ^ n : (Localization.Away f)ˣ) *
      ((coordinateUnit f ^ (-n) : (Localization.Away f)ˣ) * x.val) = x.val
    rw [zpow_neg]
    exact Units.mul_inv_cancel_left _ _

/-- A genuine rank-one free local frame for every integer twist degree. -/
def coordinateFrame (hf : f ∈ 𝒜 1) (n : ℤ) :
    Away 𝒜 f ≃ₗ[Away 𝒜 f] localizedDegree 𝒜 (Submonoid.powers f) n :=
  LinearEquiv.ofBijective (coordinateFrameMap 𝒜 f hf n)
    (coordinateFrameMap_bijective 𝒜 f hf n)

end ArithCoh.ProjectiveTwists
