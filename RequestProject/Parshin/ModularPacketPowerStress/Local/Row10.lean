import RequestProject.Parshin.IntrinsicDescent.LocalCriterion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.ModularPacketPowerStress.Local.Row10
open ArithCoh.Parshin.IntrinsicDescent Certificate Model
abbrev p : ℕ := 281
def i : GP p := ⟨53,0⟩
def root : GP p := ⟨113,0⟩
theorem prime : Nat.Prime p := by norm_num [p]
theorem imaginary : i^2= -1 := by decide +kernel
def conjugates : Fin 12 → GP p := ![⟨113,0⟩,⟨23,0⟩,⟨71,0⟩,⟨181,0⟩,⟨150,0⟩,⟨55,0⟩,⟨4,0⟩,⟨242,0⟩,⟨190,0⟩,⟨88,0⟩,⟨41,0⟩,⟨63,0⟩]
theorem actual_images : ∀ j, image i root j=conjugates j := by decide +kernel
theorem images_distinct : Function.Injective conjugates := by
  have hh : ∀ j k, conjugates j=conjugates k → j=k := by decide +kernel
  exact hh
theorem mobius_denominators : ∀ j, imageDenominator i root j*inverse (imageDenominator i root j)=1 := by decide +kernel
theorem parameter_denominators : ∀ j, denominatorTests i (conjugates j) := by
  change ∀ j, ∀ k, _; decide +kernel
theorem contact_jet : contactTests i (conjugates 0) := by decide +kernel
theorem other_plane_tests : ∀ j : Fin 12, j ≠ 0 → planeTests i (conjugates j) := by
  change ∀ j : Fin 12, j ≠ 0 → _ ∧ _; decide +kernel
theorem actual_source : (horner (Deck.Ncoeff.map (coefficient i)) root)^2=(⟨153,0⟩*inverse (⟨123,0⟩:GP p))^2*(horner (Deck.Dcoeff.map (coefficient i)) root) := by decide +kernel
theorem contact_factor : horner (Deck.Vcoeff.map (coefficient i)) root=0 := by decide +kernel
theorem unit_parameter : (193108904627769:ℕ)%p ≠ 0 ∧ (880386221717809:ℕ)%p ≠ 0 ∧ ((880386221717809:ℤ)^4-432*(193108904627769:ℤ)^4)%p ≠ 0 := by decide +kernel
def U_0_branch_derivative : Polynomial (GP p) := poly [⟨76,0⟩,⟨271,0⟩,⟨103,0⟩]
def W_0_branch_derivative : Polynomial (GP p) := poly [⟨67,0⟩,⟨65,0⟩,⟨97,0⟩,⟨185,0⟩]
theorem bezout_0_branch_derivative : U_0_branch_derivative*(poly (branchList i (conjugates 0)))+W_0_branch_derivative*((poly (branchList i (conjugates 0))).derivative)=1 := by
  unfold U_0_branch_derivative W_0_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_derivative : IsCoprime (poly (branchList i (conjugates 0))) ((poly (branchList i (conjugates 0))).derivative) := ⟨U_0_branch_derivative,W_0_branch_derivative,bezout_0_branch_derivative⟩
def U_0_branch_projection : Polynomial (GP p) := poly [⟨138,0⟩,⟨245,0⟩]
def W_0_branch_projection : Polynomial (GP p) := poly [⟨175,0⟩,⟨231,0⟩,⟨102,0⟩,⟨87,0⟩]
theorem bezout_0_branch_projection : U_0_branch_projection*(poly (branchList i (conjugates 0)))+W_0_branch_projection*(poly (h2List i (conjugates 0)))=1 := by
  unfold U_0_branch_projection W_0_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_projection : IsCoprime (poly (branchList i (conjugates 0))) (poly (h2List i (conjugates 0))) := ⟨U_0_branch_projection,W_0_branch_projection,bezout_0_branch_projection⟩
def U_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨266,0⟩,⟨139,0⟩,⟨208,0⟩]
def W_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨39,0⟩,⟨87,0⟩,⟨141,0⟩,⟨229,0⟩]
theorem bezout_0_reverse_branch_derivative : U_0_reverse_branch_derivative*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_derivative*((poly (branchList i (conjugates 0)).reverse).derivative)=1 := by
  unfold U_0_reverse_branch_derivative W_0_reverse_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_derivative : IsCoprime (poly (branchList i (conjugates 0)).reverse) ((poly (branchList i (conjugates 0)).reverse).derivative) := ⟨U_0_reverse_branch_derivative,W_0_reverse_branch_derivative,bezout_0_reverse_branch_derivative⟩
def U_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨250,0⟩,⟨33,0⟩]
def W_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨272,0⟩,⟨212,0⟩,⟨122,0⟩,⟨29,0⟩]
theorem bezout_0_reverse_branch_projection : U_0_reverse_branch_projection*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_projection*(poly (h2List i (conjugates 0)).reverse)=1 := by
  unfold U_0_reverse_branch_projection W_0_reverse_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_projection : IsCoprime (poly (branchList i (conjugates 0)).reverse) (poly (h2List i (conjugates 0)).reverse) := ⟨U_0_reverse_branch_projection,W_0_reverse_branch_projection,bezout_0_reverse_branch_projection⟩
def U_1_h4 : Polynomial (GP p) := poly [⟨14,0⟩,⟨226,0⟩,⟨29,0⟩]
def W_1_h4 : Polynomial (GP p) := poly [⟨69,0⟩,⟨65,0⟩,⟨24,0⟩,⟨63,0⟩]
theorem bezout_1_h4 : U_1_h4*(poly (h4List i (conjugates 1)))+W_1_h4*((poly (h4List i (conjugates 1))).derivative)=1 := by
  unfold U_1_h4 W_1_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_h4 : IsCoprime (poly (h4List i (conjugates 1))) ((poly (h4List i (conjugates 1))).derivative) := ⟨U_1_h4,W_1_h4,bezout_1_h4⟩
def U_1_reverse_h4 : Polynomial (GP p) := poly [⟨84,0⟩,⟨11,0⟩,⟨244,0⟩]
def W_1_reverse_h4 : Polynomial (GP p) := poly [⟨241,0⟩,⟨239,0⟩,⟨171,0⟩,⟨220,0⟩]
theorem bezout_1_reverse_h4 : U_1_reverse_h4*(poly (h4List i (conjugates 1)).reverse)+W_1_reverse_h4*((poly (h4List i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_h4 W_1_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_h4 : IsCoprime (poly (h4List i (conjugates 1)).reverse) ((poly (h4List i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_h4,W_1_reverse_h4,bezout_1_reverse_h4⟩
def U_1_gap : Polynomial (GP p) := poly [⟨105,0⟩,⟨51,0⟩,⟨44,0⟩]
def W_1_gap : Polynomial (GP p) := poly [⟨17,0⟩,⟨234,0⟩,⟨264,0⟩,⟨270,0⟩]
theorem bezout_1_gap : U_1_gap*(poly (gapList i (conjugates 1)))+W_1_gap*((poly (gapList i (conjugates 1))).derivative)=1 := by
  unfold U_1_gap W_1_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_gap : IsCoprime (poly (gapList i (conjugates 1))) ((poly (gapList i (conjugates 1))).derivative) := ⟨U_1_gap,W_1_gap,bezout_1_gap⟩
def U_1_reverse_gap : Polynomial (GP p) := poly [⟨166,0⟩,⟨144,0⟩,⟨12,0⟩]
def W_1_reverse_gap : Polynomial (GP p) := poly [⟨115,0⟩,⟨105,0⟩,⟨233,0⟩,⟨278,0⟩]
theorem bezout_1_reverse_gap : U_1_reverse_gap*(poly (gapList i (conjugates 1)).reverse)+W_1_reverse_gap*((poly (gapList i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_gap W_1_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_gap : IsCoprime (poly (gapList i (conjugates 1)).reverse) ((poly (gapList i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_gap,W_1_reverse_gap,bezout_1_reverse_gap⟩
def U_2_h4 : Polynomial (GP p) := poly [⟨140,0⟩,⟨88,0⟩,⟨236,0⟩]
def W_2_h4 : Polynomial (GP p) := poly [⟨122,0⟩,⟨43,0⟩,⟨212,0⟩,⟨222,0⟩]
theorem bezout_2_h4 : U_2_h4*(poly (h4List i (conjugates 2)))+W_2_h4*((poly (h4List i (conjugates 2))).derivative)=1 := by
  unfold U_2_h4 W_2_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_h4 : IsCoprime (poly (h4List i (conjugates 2))) ((poly (h4List i (conjugates 2))).derivative) := ⟨U_2_h4,W_2_h4,bezout_2_h4⟩
def U_2_reverse_h4 : Polynomial (GP p) := poly [⟨23,0⟩,⟨180,0⟩,⟨167,0⟩]
def W_2_reverse_h4 : Polynomial (GP p) := poly [⟨191,0⟩,⟨266,0⟩,⟨76,0⟩,⟨169,0⟩]
theorem bezout_2_reverse_h4 : U_2_reverse_h4*(poly (h4List i (conjugates 2)).reverse)+W_2_reverse_h4*((poly (h4List i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_h4 W_2_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_h4 : IsCoprime (poly (h4List i (conjugates 2)).reverse) ((poly (h4List i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_h4,W_2_reverse_h4,bezout_2_reverse_h4⟩
def U_2_gap : Polynomial (GP p) := poly [⟨105,0⟩,⟨45,0⟩,⟨78,0⟩]
def W_2_gap : Polynomial (GP p) := poly [⟨203,0⟩,⟨234,0⟩,⟨266,0⟩,⟨121,0⟩]
theorem bezout_2_gap : U_2_gap*(poly (gapList i (conjugates 2)))+W_2_gap*((poly (gapList i (conjugates 2))).derivative)=1 := by
  unfold U_2_gap W_2_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_gap : IsCoprime (poly (gapList i (conjugates 2))) ((poly (gapList i (conjugates 2))).derivative) := ⟨U_2_gap,W_2_gap,bezout_2_gap⟩
def U_2_reverse_gap : Polynomial (GP p) := poly [⟨150,0⟩,⟨100,0⟩,⟨228,0⟩]
def W_2_reverse_gap : Polynomial (GP p) := poly [⟨66,0⟩,⟨254,0⟩,⟨154,0⟩,⟨224,0⟩]
theorem bezout_2_reverse_gap : U_2_reverse_gap*(poly (gapList i (conjugates 2)).reverse)+W_2_reverse_gap*((poly (gapList i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_gap W_2_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_gap : IsCoprime (poly (gapList i (conjugates 2)).reverse) ((poly (gapList i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_gap,W_2_reverse_gap,bezout_2_reverse_gap⟩
def U_3_h4 : Polynomial (GP p) := poly [⟨76,0⟩,⟨190,0⟩,⟨31,0⟩]
def W_3_h4 : Polynomial (GP p) := poly [⟨274,0⟩,⟨64,0⟩,⟨143,0⟩,⟨203,0⟩]
theorem bezout_3_h4 : U_3_h4*(poly (h4List i (conjugates 3)))+W_3_h4*((poly (h4List i (conjugates 3))).derivative)=1 := by
  unfold U_3_h4 W_3_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_h4 : IsCoprime (poly (h4List i (conjugates 3))) ((poly (h4List i (conjugates 3))).derivative) := ⟨U_3_h4,W_3_h4,bezout_3_h4⟩
def U_3_reverse_h4 : Polynomial (GP p) := poly [⟨157,0⟩,⟨166,0⟩,⟨242,0⟩]
def W_3_reverse_h4 : Polynomial (GP p) := poly [⟨29,0⟩,⟨4,0⟩,⟨225,0⟩,⟨80,0⟩]
theorem bezout_3_reverse_h4 : U_3_reverse_h4*(poly (h4List i (conjugates 3)).reverse)+W_3_reverse_h4*((poly (h4List i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_h4 W_3_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_h4 : IsCoprime (poly (h4List i (conjugates 3)).reverse) ((poly (h4List i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_h4,W_3_reverse_h4,bezout_3_reverse_h4⟩
def U_3_gap : Polynomial (GP p) := poly [⟨163,0⟩,⟨96,0⟩,⟨57,0⟩]
def W_3_gap : Polynomial (GP p) := poly [⟨56,0⟩,⟨10,0⟩,⟨249,0⟩,⟨56,0⟩]
theorem bezout_3_gap : U_3_gap*(poly (gapList i (conjugates 3)))+W_3_gap*((poly (gapList i (conjugates 3))).derivative)=1 := by
  unfold U_3_gap W_3_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_gap : IsCoprime (poly (gapList i (conjugates 3))) ((poly (gapList i (conjugates 3))).derivative) := ⟨U_3_gap,W_3_gap,bezout_3_gap⟩
def U_3_reverse_gap : Polynomial (GP p) := poly [⟨267,0⟩,⟨213,0⟩,⟨5,0⟩]
def W_3_reverse_gap : Polynomial (GP p) := poly [⟨134,0⟩,⟨25,0⟩,⟨210,0⟩,⟨69,0⟩]
theorem bezout_3_reverse_gap : U_3_reverse_gap*(poly (gapList i (conjugates 3)).reverse)+W_3_reverse_gap*((poly (gapList i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_gap W_3_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_gap : IsCoprime (poly (gapList i (conjugates 3)).reverse) ((poly (gapList i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_gap,W_3_reverse_gap,bezout_3_reverse_gap⟩
def U_4_h4 : Polynomial (GP p) := poly [⟨38,0⟩,⟨173,0⟩,⟨172,0⟩]
def W_4_h4 : Polynomial (GP p) := poly [⟨223,0⟩,⟨195,0⟩,⟨48,0⟩,⟨238,0⟩]
theorem bezout_4_h4 : U_4_h4*(poly (h4List i (conjugates 4)))+W_4_h4*((poly (h4List i (conjugates 4))).derivative)=1 := by
  unfold U_4_h4 W_4_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_h4 : IsCoprime (poly (h4List i (conjugates 4))) ((poly (h4List i (conjugates 4))).derivative) := ⟨U_4_h4,W_4_h4,bezout_4_h4⟩
def U_4_reverse_h4 : Polynomial (GP p) := poly [⟨104,0⟩,⟨45,0⟩,⟨206,0⟩]
def W_4_reverse_h4 : Polynomial (GP p) := poly [⟨66,0⟩,⟨130,0⟩,⟨69,0⟩,⟨89,0⟩]
theorem bezout_4_reverse_h4 : U_4_reverse_h4*(poly (h4List i (conjugates 4)).reverse)+W_4_reverse_h4*((poly (h4List i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_h4 W_4_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_h4 : IsCoprime (poly (h4List i (conjugates 4)).reverse) ((poly (h4List i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_h4,W_4_reverse_h4,bezout_4_reverse_h4⟩
def U_4_gap : Polynomial (GP p) := poly [⟨198,0⟩,⟨228,0⟩,⟨264,0⟩]
def W_4_gap : Polynomial (GP p) := poly [⟨56,0⟩,⟨88,0⟩,⟨205,0⟩,⟨215,0⟩]
theorem bezout_4_gap : U_4_gap*(poly (gapList i (conjugates 4)))+W_4_gap*((poly (gapList i (conjugates 4))).derivative)=1 := by
  unfold U_4_gap W_4_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_gap : IsCoprime (poly (gapList i (conjugates 4))) ((poly (gapList i (conjugates 4))).derivative) := ⟨U_4_gap,W_4_gap,bezout_4_gap⟩
def U_4_reverse_gap : Polynomial (GP p) := poly [⟨115,0⟩,⟨58,0⟩,⟨213,0⟩]
def W_4_reverse_gap : Polynomial (GP p) := poly [⟨86,0⟩,⟨176,0⟩,⟨168,0⟩,⟨17,0⟩]
theorem bezout_4_reverse_gap : U_4_reverse_gap*(poly (gapList i (conjugates 4)).reverse)+W_4_reverse_gap*((poly (gapList i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_gap W_4_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_gap : IsCoprime (poly (gapList i (conjugates 4)).reverse) ((poly (gapList i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_gap,W_4_reverse_gap,bezout_4_reverse_gap⟩
def U_5_h4 : Polynomial (GP p) := poly [⟨133,0⟩,⟨277,0⟩,⟨232,0⟩]
def W_5_h4 : Polynomial (GP p) := poly [⟨195,0⟩,⟨129,0⟩,⟨120,0⟩,⟨223,0⟩]
theorem bezout_5_h4 : U_5_h4*(poly (h4List i (conjugates 5)))+W_5_h4*((poly (h4List i (conjugates 5))).derivative)=1 := by
  unfold U_5_h4 W_5_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_h4 : IsCoprime (poly (h4List i (conjugates 5))) ((poly (h4List i (conjugates 5))).derivative) := ⟨U_5_h4,W_5_h4,bezout_5_h4⟩
def U_5_reverse_h4 : Polynomial (GP p) := poly [⟨252,0⟩,⟨183,0⟩,⟨56,0⟩]
def W_5_reverse_h4 : Polynomial (GP p) := poly [⟨149,0⟩,⟨258,0⟩,⟨28,0⟩,⟨267,0⟩]
theorem bezout_5_reverse_h4 : U_5_reverse_h4*(poly (h4List i (conjugates 5)).reverse)+W_5_reverse_h4*((poly (h4List i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_h4 W_5_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_h4 : IsCoprime (poly (h4List i (conjugates 5)).reverse) ((poly (h4List i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_h4,W_5_reverse_h4,bezout_5_reverse_h4⟩
def U_5_gap : Polynomial (GP p) := poly [⟨262,0⟩,⟨129,0⟩,⟨266,0⟩]
def W_5_gap : Polynomial (GP p) := poly [⟨66,0⟩,⟨54,0⟩,⟨238,0⟩,⟨74,0⟩]
theorem bezout_5_gap : U_5_gap*(poly (gapList i (conjugates 5)))+W_5_gap*((poly (gapList i (conjugates 5))).derivative)=1 := by
  unfold U_5_gap W_5_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_gap : IsCoprime (poly (gapList i (conjugates 5))) ((poly (gapList i (conjugates 5))).derivative) := ⟨U_5_gap,W_5_gap,bezout_5_gap⟩
def U_5_reverse_gap : Polynomial (GP p) := poly [⟨266,0⟩,⟨224,0⟩,⟨151,0⟩]
def W_5_reverse_gap : Polynomial (GP p) := poly [⟨214,0⟩,⟨87,0⟩,⟨19,0⟩,⟨173,0⟩]
theorem bezout_5_reverse_gap : U_5_reverse_gap*(poly (gapList i (conjugates 5)).reverse)+W_5_reverse_gap*((poly (gapList i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_gap W_5_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_gap : IsCoprime (poly (gapList i (conjugates 5)).reverse) ((poly (gapList i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_gap,W_5_reverse_gap,bezout_5_reverse_gap⟩
def U_6_h4 : Polynomial (GP p) := poly [⟨34,0⟩,⟨180,0⟩,⟨14,0⟩]
def W_6_h4 : Polynomial (GP p) := poly [⟨203,0⟩,⟨130,0⟩,⟨185,0⟩,⟨137,0⟩]
theorem bezout_6_h4 : U_6_h4*(poly (h4List i (conjugates 6)))+W_6_h4*((poly (h4List i (conjugates 6))).derivative)=1 := by
  unfold U_6_h4 W_6_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_h4 : IsCoprime (poly (h4List i (conjugates 6))) ((poly (h4List i (conjugates 6))).derivative) := ⟨U_6_h4,W_6_h4,bezout_6_h4⟩
def U_6_reverse_h4 : Polynomial (GP p) := poly [⟨119,0⟩,⟨150,0⟩,⟨157,0⟩]
def W_6_reverse_h4 : Polynomial (GP p) := poly [⟨56,0⟩,⟨56,0⟩,⟨132,0⟩,⟨31,0⟩]
theorem bezout_6_reverse_h4 : U_6_reverse_h4*(poly (h4List i (conjugates 6)).reverse)+W_6_reverse_h4*((poly (h4List i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_h4 W_6_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_h4 : IsCoprime (poly (h4List i (conjugates 6)).reverse) ((poly (h4List i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_h4,W_6_reverse_h4,bezout_6_reverse_h4⟩
def U_6_gap : Polynomial (GP p) := poly [⟨40,0⟩,⟨16,0⟩,⟨178,0⟩]
def W_6_gap : Polynomial (GP p) := poly [⟨86,0⟩,⟨49,0⟩,⟨182,0⟩,⟨96,0⟩]
theorem bezout_6_gap : U_6_gap*(poly (gapList i (conjugates 6)))+W_6_gap*((poly (gapList i (conjugates 6))).derivative)=1 := by
  unfold U_6_gap W_6_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_gap : IsCoprime (poly (gapList i (conjugates 6))) ((poly (gapList i (conjugates 6))).derivative) := ⟨U_6_gap,W_6_gap,bezout_6_gap⟩
def U_6_reverse_gap : Polynomial (GP p) := poly [⟨175,0⟩,⟨28,0⟩,⟨237,0⟩]
def W_6_reverse_gap : Polynomial (GP p) := poly [⟨203,0⟩,⟨109,0⟩,⟨178,0⟩,⟨11,0⟩]
theorem bezout_6_reverse_gap : U_6_reverse_gap*(poly (gapList i (conjugates 6)).reverse)+W_6_reverse_gap*((poly (gapList i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_gap W_6_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_gap : IsCoprime (poly (gapList i (conjugates 6)).reverse) ((poly (gapList i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_gap,W_6_reverse_gap,bezout_6_reverse_gap⟩
def U_7_h4 : Polynomial (GP p) := poly [⟨212,0⟩,⟨153,0⟩,⟨10,0⟩]
def W_7_h4 : Polynomial (GP p) := poly [⟨126,0⟩,⟨221,0⟩,⟨221,0⟩,⟨138,0⟩]
theorem bezout_7_h4 : U_7_h4*(poly (h4List i (conjugates 7)))+W_7_h4*((poly (h4List i (conjugates 7))).derivative)=1 := by
  unfold U_7_h4 W_7_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_h4 : IsCoprime (poly (h4List i (conjugates 7))) ((poly (h4List i (conjugates 7))).derivative) := ⟨U_7_h4,W_7_h4,bezout_7_h4⟩
def U_7_reverse_h4 : Polynomial (GP p) := poly [⟨91,0⟩,⟨247,0⟩,⟨144,0⟩]
def W_7_reverse_h4 : Polynomial (GP p) := poly [⟨275,0⟩,⟨259,0⟩,⟨9,0⟩,⟨245,0⟩]
theorem bezout_7_reverse_h4 : U_7_reverse_h4*(poly (h4List i (conjugates 7)).reverse)+W_7_reverse_h4*((poly (h4List i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_h4 W_7_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_h4 : IsCoprime (poly (h4List i (conjugates 7)).reverse) ((poly (h4List i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_h4,W_7_reverse_h4,bezout_7_reverse_h4⟩
def U_7_gap : Polynomial (GP p) := poly [⟨257,0⟩,⟨73,0⟩,⟨5,0⟩]
def W_7_gap : Polynomial (GP p) := poly [⟨254,0⟩,⟨83,0⟩,⟨163,0⟩,⟨69,0⟩]
theorem bezout_7_gap : U_7_gap*(poly (gapList i (conjugates 7)))+W_7_gap*((poly (gapList i (conjugates 7))).derivative)=1 := by
  unfold U_7_gap W_7_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_gap : IsCoprime (poly (gapList i (conjugates 7))) ((poly (gapList i (conjugates 7))).derivative) := ⟨U_7_gap,W_7_gap,bezout_7_gap⟩
def U_7_reverse_gap : Polynomial (GP p) := poly [⟨192,0⟩,⟨152,0⟩,⟨39,0⟩]
def W_7_reverse_gap : Polynomial (GP p) := poly [⟨161,0⟩,⟨179,0⟩,⟨43,0⟩,⟨201,0⟩]
theorem bezout_7_reverse_gap : U_7_reverse_gap*(poly (gapList i (conjugates 7)).reverse)+W_7_reverse_gap*((poly (gapList i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_gap W_7_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_gap : IsCoprime (poly (gapList i (conjugates 7)).reverse) ((poly (gapList i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_gap,W_7_reverse_gap,bezout_7_reverse_gap⟩
def U_8_h4 : Polynomial (GP p) := poly [⟨47,0⟩,⟨123,0⟩,⟨105,0⟩]
def W_8_h4 : Polynomial (GP p) := poly [⟨177,0⟩,⟨175,0⟩,⟨69,0⟩,⟨44,0⟩]
theorem bezout_8_h4 : U_8_h4*(poly (h4List i (conjugates 8)))+W_8_h4*((poly (h4List i (conjugates 8))).derivative)=1 := by
  unfold U_8_h4 W_8_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_h4 : IsCoprime (poly (h4List i (conjugates 8))) ((poly (h4List i (conjugates 8))).derivative) := ⟨U_8_h4,W_8_h4,bezout_8_h4⟩
def U_8_reverse_h4 : Polynomial (GP p) := poly [⟨206,0⟩,⟨184,0⟩,⟨13,0⟩]
def W_8_reverse_h4 : Polynomial (GP p) := poly [⟨71,0⟩,⟨177,0⟩,⟨173,0⟩,⟨67,0⟩]
theorem bezout_8_reverse_h4 : U_8_reverse_h4*(poly (h4List i (conjugates 8)).reverse)+W_8_reverse_h4*((poly (h4List i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_h4 W_8_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_h4 : IsCoprime (poly (h4List i (conjugates 8)).reverse) ((poly (h4List i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_h4,W_8_reverse_h4,bezout_8_reverse_h4⟩
def U_8_gap : Polynomial (GP p) := poly [⟨87,0⟩,⟨232,0⟩,⟨149,0⟩]
def W_8_gap : Polynomial (GP p) := poly [⟨17,0⟩,⟨226,0⟩,⟨110,0⟩,⟨33,0⟩]
theorem bezout_8_gap : U_8_gap*(poly (gapList i (conjugates 8)))+W_8_gap*((poly (gapList i (conjugates 8))).derivative)=1 := by
  unfold U_8_gap W_8_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_gap : IsCoprime (poly (gapList i (conjugates 8))) ((poly (gapList i (conjugates 8))).derivative) := ⟨U_8_gap,W_8_gap,bezout_8_gap⟩
def U_8_reverse_gap : Polynomial (GP p) := poly [⟨26,0⟩,⟨200,0⟩,⟨274,0⟩]
def W_8_reverse_gap : Polynomial (GP p) := poly [⟨276,0⟩,⟨74,0⟩,⟨27,0⟩,⟨72,0⟩]
theorem bezout_8_reverse_gap : U_8_reverse_gap*(poly (gapList i (conjugates 8)).reverse)+W_8_reverse_gap*((poly (gapList i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_gap W_8_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_gap : IsCoprime (poly (gapList i (conjugates 8)).reverse) ((poly (gapList i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_gap,W_8_reverse_gap,bezout_8_reverse_gap⟩
def U_9_h4 : Polynomial (GP p) := poly [⟨224,0⟩,⟨58,0⟩,⟨267,0⟩]
def W_9_h4 : Polynomial (GP p) := poly [⟨40,0⟩,⟨164,0⟩,⟨228,0⟩,⟨144,0⟩]
theorem bezout_9_h4 : U_9_h4*(poly (h4List i (conjugates 9)))+W_9_h4*((poly (h4List i (conjugates 9))).derivative)=1 := by
  unfold U_9_h4 W_9_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_h4 : IsCoprime (poly (h4List i (conjugates 9))) ((poly (h4List i (conjugates 9))).derivative) := ⟨U_9_h4,W_9_h4,bezout_9_h4⟩
def U_9_reverse_h4 : Polynomial (GP p) := poly [⟨216,0⟩,⟨280,0⟩,⟨245,0⟩]
def W_9_reverse_h4 : Polynomial (GP p) := poly [⟨33,0⟩,⟨205,0⟩,⟨119,0⟩,⟨9,0⟩]
theorem bezout_9_reverse_h4 : U_9_reverse_h4*(poly (h4List i (conjugates 9)).reverse)+W_9_reverse_h4*((poly (h4List i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_h4 W_9_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_h4 : IsCoprime (poly (h4List i (conjugates 9)).reverse) ((poly (h4List i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_h4,W_9_reverse_h4,bezout_9_reverse_h4⟩
def U_9_gap : Polynomial (GP p) := poly [⟨216,0⟩,⟨56,0⟩,⟨2,0⟩]
def W_9_gap : Polynomial (GP p) := poly [⟨58,0⟩,⟨96,0⟩,⟨75,0⟩,⟨140,0⟩]
theorem bezout_9_gap : U_9_gap*(poly (gapList i (conjugates 9)))+W_9_gap*((poly (gapList i (conjugates 9))).derivative)=1 := by
  unfold U_9_gap W_9_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_gap : IsCoprime (poly (gapList i (conjugates 9))) ((poly (gapList i (conjugates 9))).derivative) := ⟨U_9_gap,W_9_gap,bezout_9_gap⟩
def U_9_reverse_gap : Polynomial (GP p) := poly [⟨234,0⟩,⟨209,0⟩,⟨217,0⟩]
def W_9_reverse_gap : Polynomial (GP p) := poly [⟨101,0⟩,⟨104,0⟩,⟨24,0⟩,⟨16,0⟩]
theorem bezout_9_reverse_gap : U_9_reverse_gap*(poly (gapList i (conjugates 9)).reverse)+W_9_reverse_gap*((poly (gapList i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_gap W_9_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_gap : IsCoprime (poly (gapList i (conjugates 9)).reverse) ((poly (gapList i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_gap,W_9_reverse_gap,bezout_9_reverse_gap⟩
def U_10_h4 : Polynomial (GP p) := poly [⟨190,0⟩,⟨137,0⟩,⟨79,0⟩]
def W_10_h4 : Polynomial (GP p) := poly [⟨274,0⟩,⟨156,0⟩,⟨223,0⟩,⟨191,0⟩]
theorem bezout_10_h4 : U_10_h4*(poly (h4List i (conjugates 10)))+W_10_h4*((poly (h4List i (conjugates 10))).derivative)=1 := by
  unfold U_10_h4 W_10_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_h4 : IsCoprime (poly (h4List i (conjugates 10))) ((poly (h4List i (conjugates 10))).derivative) := ⟨U_10_h4,W_10_h4,bezout_10_h4⟩
def U_10_reverse_h4 : Polynomial (GP p) := poly [⟨65,0⟩,⟨263,0⟩,⟨245,0⟩]
def W_10_reverse_h4 : Polynomial (GP p) := poly [⟨265,0⟩,⟨187,0⟩,⟨67,0⟩,⟨9,0⟩]
theorem bezout_10_reverse_h4 : U_10_reverse_h4*(poly (h4List i (conjugates 10)).reverse)+W_10_reverse_h4*((poly (h4List i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_h4 W_10_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_h4 : IsCoprime (poly (h4List i (conjugates 10)).reverse) ((poly (h4List i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_h4,W_10_reverse_h4,bezout_10_reverse_h4⟩
def U_10_gap : Polynomial (GP p) := poly [⟨229,0⟩,⟨266,0⟩,⟨197,0⟩]
def W_10_gap : Polynomial (GP p) := poly [⟨158,0⟩,⟨133,0⟩,⟨5,0⟩,⟨21,0⟩]
theorem bezout_10_gap : U_10_gap*(poly (gapList i (conjugates 10)))+W_10_gap*((poly (gapList i (conjugates 10))).derivative)=1 := by
  unfold U_10_gap W_10_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_gap : IsCoprime (poly (gapList i (conjugates 10))) ((poly (gapList i (conjugates 10))).derivative) := ⟨U_10_gap,W_10_gap,bezout_10_gap⟩
def U_10_reverse_gap : Polynomial (GP p) := poly [⟨42,0⟩,⟨196,0⟩,⟨30,0⟩]
def W_10_reverse_gap : Polynomial (GP p) := poly [⟨127,0⟩,⟨206,0⟩,⟨122,0⟩,⟨133,0⟩]
theorem bezout_10_reverse_gap : U_10_reverse_gap*(poly (gapList i (conjugates 10)).reverse)+W_10_reverse_gap*((poly (gapList i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_gap W_10_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_gap : IsCoprime (poly (gapList i (conjugates 10)).reverse) ((poly (gapList i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_gap,W_10_reverse_gap,bezout_10_reverse_gap⟩
def U_11_h4 : Polynomial (GP p) := poly [⟨144,0⟩,⟨223,0⟩,⟨222,0⟩]
def W_11_h4 : Polynomial (GP p) := poly [⟨255,0⟩,⟨17,0⟩,⟨181,0⟩,⟨85,0⟩]
theorem bezout_11_h4 : U_11_h4*(poly (h4List i (conjugates 11)))+W_11_h4*((poly (h4List i (conjugates 11))).derivative)=1 := by
  unfold U_11_h4 W_11_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_h4 : IsCoprime (poly (h4List i (conjugates 11))) ((poly (h4List i (conjugates 11))).derivative) := ⟨U_11_h4,W_11_h4,bezout_11_h4⟩
def U_11_reverse_h4 : Polynomial (GP p) := poly [⟨260,0⟩,⟨71,0⟩,⟨254,0⟩]
def W_11_reverse_h4 : Polynomial (GP p) := poly [⟨259,0⟩,⟨233,0⟩,⟨136,0⟩,⟨77,0⟩]
theorem bezout_11_reverse_h4 : U_11_reverse_h4*(poly (h4List i (conjugates 11)).reverse)+W_11_reverse_h4*((poly (h4List i (conjugates 11)).reverse).derivative)=1 := by
  unfold U_11_reverse_h4 W_11_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_reverse_h4 : IsCoprime (poly (h4List i (conjugates 11)).reverse) ((poly (h4List i (conjugates 11)).reverse).derivative) := ⟨U_11_reverse_h4,W_11_reverse_h4,bezout_11_reverse_h4⟩
def U_11_gap : Polynomial (GP p) := poly [⟨131,0⟩,⟨109,0⟩,⟨177,0⟩]
def W_11_gap : Polynomial (GP p) := poly [⟨199,0⟩,⟨27,0⟩,⟨151,0⟩,⟨26,0⟩]
theorem bezout_11_gap : U_11_gap*(poly (gapList i (conjugates 11)))+W_11_gap*((poly (gapList i (conjugates 11))).derivative)=1 := by
  unfold U_11_gap W_11_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_gap : IsCoprime (poly (gapList i (conjugates 11))) ((poly (gapList i (conjugates 11))).derivative) := ⟨U_11_gap,W_11_gap,bezout_11_gap⟩
def U_11_reverse_gap : Polynomial (GP p) := poly [⟨239,0⟩,⟨182,0⟩,⟨44,0⟩]
def W_11_reverse_gap : Polynomial (GP p) := poly [⟨238,0⟩,⟨75,0⟩,⟨33,0⟩,⟨270,0⟩]
theorem bezout_11_reverse_gap : U_11_reverse_gap*(poly (gapList i (conjugates 11)).reverse)+W_11_reverse_gap*((poly (gapList i (conjugates 11)).reverse).derivative)=1 := by
  unfold U_11_reverse_gap W_11_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_reverse_gap : IsCoprime (poly (gapList i (conjugates 11)).reverse) ((poly (gapList i (conjugates 11)).reverse).derivative) := ⟨U_11_reverse_gap,W_11_reverse_gap,bezout_11_reverse_gap⟩
theorem contact_certificate : LocalCriterion.ContactCertificate i (conjugates 0) := ⟨contact_jet,coprime_0_branch_derivative,coprime_0_branch_projection,coprime_0_reverse_branch_derivative,coprime_0_reverse_branch_projection⟩
theorem other_certificates : ∀ j : Fin 12, j ≠ 0 → LocalCriterion.PlaneCertificate i (conjugates j) := by
  intro j hj
  fin_cases j
  · exact (hj rfl).elim
  · exact ⟨other_plane_tests 1 (by decide),coprime_1_h4,coprime_1_reverse_h4,coprime_1_gap,coprime_1_reverse_gap⟩
  · exact ⟨other_plane_tests 2 (by decide),coprime_2_h4,coprime_2_reverse_h4,coprime_2_gap,coprime_2_reverse_gap⟩
  · exact ⟨other_plane_tests 3 (by decide),coprime_3_h4,coprime_3_reverse_h4,coprime_3_gap,coprime_3_reverse_gap⟩
  · exact ⟨other_plane_tests 4 (by decide),coprime_4_h4,coprime_4_reverse_h4,coprime_4_gap,coprime_4_reverse_gap⟩
  · exact ⟨other_plane_tests 5 (by decide),coprime_5_h4,coprime_5_reverse_h4,coprime_5_gap,coprime_5_reverse_gap⟩
  · exact ⟨other_plane_tests 6 (by decide),coprime_6_h4,coprime_6_reverse_h4,coprime_6_gap,coprime_6_reverse_gap⟩
  · exact ⟨other_plane_tests 7 (by decide),coprime_7_h4,coprime_7_reverse_h4,coprime_7_gap,coprime_7_reverse_gap⟩
  · exact ⟨other_plane_tests 8 (by decide),coprime_8_h4,coprime_8_reverse_h4,coprime_8_gap,coprime_8_reverse_gap⟩
  · exact ⟨other_plane_tests 9 (by decide),coprime_9_h4,coprime_9_reverse_h4,coprime_9_gap,coprime_9_reverse_gap⟩
  · exact ⟨other_plane_tests 10 (by decide),coprime_10_h4,coprime_10_reverse_h4,coprime_10_gap,coprime_10_reverse_gap⟩
  · exact ⟨other_plane_tests 11 (by decide),coprime_11_h4,coprime_11_reverse_h4,coprime_11_gap,coprime_11_reverse_gap⟩
theorem moduli_stabilizer {X : Type*} [MulAction Deck.Element X] (x : X) (hyper : X → Prop)
    (hc : LocalCriterion.ContactCertificate i (conjugates 0) → hyper x)
    (hn : ∀ j : Fin 12, j ≠ 0 → LocalCriterion.PlaneCertificate i (conjugates j) → ¬hyper ((⟨j⟩:Deck.Element) • x)) :
    ∀ g : Deck.Element, g • x=x → g=1 := LocalCriterion.trivial_stabilizer x hyper i conjugates contact_certificate other_certificates hc hn
end ArithCoh.Parshin.ModularPacketPowerStress.Local.Row10
