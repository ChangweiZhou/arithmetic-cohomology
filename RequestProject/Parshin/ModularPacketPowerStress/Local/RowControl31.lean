import RequestProject.Parshin.IntrinsicDescent.LocalCriterion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.ModularPacketPowerStress.Local.RowControl31
open ArithCoh.Parshin.IntrinsicDescent Certificate Model
abbrev p : ℕ := 31
def i : GP p := ⟨0,1⟩
def root : GP p := ⟨8,0⟩
theorem prime : Nat.Prime p := by norm_num [p]
theorem imaginary : i^2= -1 := by decide +kernel
def conjugates : Fin 12 → GP p := ![⟨8,0⟩,⟨7,0⟩,⟨21,4⟩,⟨7,24⟩,⟨21,27⟩,⟨1,22⟩,⟨20,21⟩,⟨11,3⟩,⟨7,7⟩,⟨1,9⟩,⟨11,28⟩,⟨20,10⟩]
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
theorem actual_source : (horner (Deck.Ncoeff.map (coefficient i)) root)^2=(⟨19,0⟩*inverse (⟨30,0⟩:GP p))^2*(horner (Deck.Dcoeff.map (coefficient i)) root) := by decide +kernel
theorem contact_factor : horner (Deck.Vcoeff.map (coefficient i)) root=0 := by decide +kernel
theorem unit_parameter : (11686:ℕ)%p ≠ 0 ∧ (53277:ℕ)%p ≠ 0 ∧ ((53277:ℤ)^4-432*(11686:ℤ)^4)%p ≠ 0 := by decide +kernel
def U_0_branch_derivative : Polynomial (GP p) := poly [⟨0,0⟩,⟨0,21⟩]
def W_0_branch_derivative : Polynomial (GP p) := poly [⟨0,15⟩,⟨0,0⟩,⟨0,24⟩]
theorem bezout_0_branch_derivative : U_0_branch_derivative*(poly (branchList i (conjugates 0)))+W_0_branch_derivative*((poly (branchList i (conjugates 0))).derivative)=1 := by
  unfold U_0_branch_derivative W_0_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_derivative : IsCoprime (poly (branchList i (conjugates 0))) ((poly (branchList i (conjugates 0))).derivative) := ⟨U_0_branch_derivative,W_0_branch_derivative,bezout_0_branch_derivative⟩
def U_0_branch_projection : Polynomial (GP p) := poly [⟨24,0⟩,⟨0,28⟩]
def W_0_branch_projection : Polynomial (GP p) := poly [⟨7,0⟩,⟨0,29⟩,⟨7,0⟩]
theorem bezout_0_branch_projection : U_0_branch_projection*(poly (branchList i (conjugates 0)))+W_0_branch_projection*(poly (h2List i (conjugates 0)))=1 := by
  unfold U_0_branch_projection W_0_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_projection : IsCoprime (poly (branchList i (conjugates 0))) (poly (h2List i (conjugates 0))) := ⟨U_0_branch_projection,W_0_branch_projection,bezout_0_branch_projection⟩
def U_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨0,0⟩,⟨0,10⟩]
def W_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨0,16⟩,⟨0,0⟩,⟨0,7⟩]
theorem bezout_0_reverse_branch_derivative : U_0_reverse_branch_derivative*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_derivative*((poly (branchList i (conjugates 0)).reverse).derivative)=1 := by
  unfold U_0_reverse_branch_derivative W_0_reverse_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_derivative : IsCoprime (poly (branchList i (conjugates 0)).reverse) ((poly (branchList i (conjugates 0)).reverse).derivative) := ⟨U_0_reverse_branch_derivative,W_0_reverse_branch_derivative,bezout_0_reverse_branch_derivative⟩
def U_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨21,0⟩,⟨0,19⟩]
def W_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨27,0⟩,⟨0,29⟩,⟨18,0⟩]
theorem bezout_0_reverse_branch_projection : U_0_reverse_branch_projection*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_projection*(poly (h2List i (conjugates 0)).reverse)=1 := by
  unfold U_0_reverse_branch_projection W_0_reverse_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_projection : IsCoprime (poly (branchList i (conjugates 0)).reverse) (poly (h2List i (conjugates 0)).reverse) := ⟨U_0_reverse_branch_projection,W_0_reverse_branch_projection,bezout_0_reverse_branch_projection⟩
def U_1_h4 : Polynomial (GP p) := poly [⟨11,29⟩,⟨17,5⟩,⟨14,7⟩]
def W_1_h4 : Polynomial (GP p) := poly [⟨28,0⟩,⟨6,13⟩,⟨15,19⟩,⟨12,6⟩]
theorem bezout_1_h4 : U_1_h4*(poly (h4List i (conjugates 1)))+W_1_h4*((poly (h4List i (conjugates 1))).derivative)=1 := by
  unfold U_1_h4 W_1_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_h4 : IsCoprime (poly (h4List i (conjugates 1))) ((poly (h4List i (conjugates 1))).derivative) := ⟨U_1_h4,W_1_h4,bezout_1_h4⟩
def U_1_reverse_h4 : Polynomial (GP p) := poly [⟨0,0⟩,⟨19,19⟩,⟨18,26⟩]
def W_1_reverse_h4 : Polynomial (GP p) := poly [⟨2,14⟩,⟨16,23⟩,⟨1,1⟩,⟨11,9⟩]
theorem bezout_1_reverse_h4 : U_1_reverse_h4*(poly (h4List i (conjugates 1)).reverse)+W_1_reverse_h4*((poly (h4List i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_h4 W_1_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_h4 : IsCoprime (poly (h4List i (conjugates 1)).reverse) ((poly (h4List i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_h4,W_1_reverse_h4,bezout_1_reverse_h4⟩
def U_1_gap : Polynomial (GP p) := poly [⟨21,21⟩,⟨14,24⟩,⟨24,13⟩]
def W_1_gap : Polynomial (GP p) := poly [⟨5,21⟩,⟨15,15⟩,⟨16,23⟩,⟨25,20⟩]
theorem bezout_1_gap : U_1_gap*(poly (gapList i (conjugates 1)))+W_1_gap*((poly (gapList i (conjugates 1))).derivative)=1 := by
  unfold U_1_gap W_1_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_gap : IsCoprime (poly (gapList i (conjugates 1))) ((poly (gapList i (conjugates 1))).derivative) := ⟨U_1_gap,W_1_gap,bezout_1_gap⟩
def U_1_reverse_gap : Polynomial (GP p) := poly [⟨0,13⟩,⟨9,28⟩,⟨18,24⟩]
def W_1_reverse_gap : Polynomial (GP p) := poly [⟨2,11⟩,⟨0,27⟩,⟨28,1⟩,⟨11,25⟩]
theorem bezout_1_reverse_gap : U_1_reverse_gap*(poly (gapList i (conjugates 1)).reverse)+W_1_reverse_gap*((poly (gapList i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_gap W_1_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_gap : IsCoprime (poly (gapList i (conjugates 1)).reverse) ((poly (gapList i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_gap,W_1_reverse_gap,bezout_1_reverse_gap⟩
def U_2_h4 : Polynomial (GP p) := poly [⟨12,27⟩,⟨0,29⟩,⟨20,24⟩]
def W_2_h4 : Polynomial (GP p) := poly [⟨22,26⟩,⟨18,28⟩,⟨0,2⟩,⟨26,25⟩]
theorem bezout_2_h4 : U_2_h4*(poly (h4List i (conjugates 2)))+W_2_h4*((poly (h4List i (conjugates 2))).derivative)=1 := by
  unfold U_2_h4 W_2_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_h4 : IsCoprime (poly (h4List i (conjugates 2))) ((poly (h4List i (conjugates 2))).derivative) := ⟨U_2_h4,W_2_h4,bezout_2_h4⟩
def U_2_reverse_h4 : Polynomial (GP p) := poly [⟨23,24⟩,⟨3,13⟩,⟨30,11⟩]
def W_2_reverse_h4 : Polynomial (GP p) := poly [⟨11,23⟩,⟨13,24⟩,⟨1,28⟩,⟨8,5⟩]
theorem bezout_2_reverse_h4 : U_2_reverse_h4*(poly (h4List i (conjugates 2)).reverse)+W_2_reverse_h4*((poly (h4List i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_h4 W_2_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_h4 : IsCoprime (poly (h4List i (conjugates 2)).reverse) ((poly (h4List i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_h4,W_2_reverse_h4,bezout_2_reverse_h4⟩
def U_2_gap : Polynomial (GP p) := poly [⟨22,4⟩,⟨11,18⟩,⟨0,17⟩]
def W_2_gap : Polynomial (GP p) := poly [⟨10,6⟩,⟨29,25⟩,⟨17,25⟩,⟨0,19⟩]
theorem bezout_2_gap : U_2_gap*(poly (gapList i (conjugates 2)))+W_2_gap*((poly (gapList i (conjugates 2))).derivative)=1 := by
  unfold U_2_gap W_2_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_gap : IsCoprime (poly (gapList i (conjugates 2))) ((poly (gapList i (conjugates 2))).derivative) := ⟨U_2_gap,W_2_gap,bezout_2_gap⟩
def U_2_reverse_gap : Polynomial (GP p) := poly [⟨5,13⟩,⟨4,6⟩,⟨19,12⟩]
def W_2_reverse_gap : Polynomial (GP p) := poly [⟨12,13⟩,⟨8,27⟩,⟨9,29⟩,⟨3,28⟩]
theorem bezout_2_reverse_gap : U_2_reverse_gap*(poly (gapList i (conjugates 2)).reverse)+W_2_reverse_gap*((poly (gapList i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_gap W_2_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_gap : IsCoprime (poly (gapList i (conjugates 2)).reverse) ((poly (gapList i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_gap,W_2_reverse_gap,bezout_2_reverse_gap⟩
def U_3_h4 : Polynomial (GP p) := poly [⟨17,12⟩,⟨7,16⟩,⟨27,14⟩]
def W_3_h4 : Polynomial (GP p) := poly [⟨21,3⟩,⟨19,25⟩,⟨17,6⟩,⟨1,12⟩]
theorem bezout_3_h4 : U_3_h4*(poly (h4List i (conjugates 3)))+W_3_h4*((poly (h4List i (conjugates 3))).derivative)=1 := by
  unfold U_3_h4 W_3_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_h4 : IsCoprime (poly (h4List i (conjugates 3))) ((poly (h4List i (conjugates 3))).derivative) := ⟨U_3_h4,W_3_h4,bezout_3_h4⟩
def U_3_reverse_h4 : Polynomial (GP p) := poly [⟨5,18⟩,⟨7,18⟩,⟨25,21⟩]
def W_3_reverse_h4 : Polynomial (GP p) := poly [⟨24,24⟩,⟨28,19⟩,⟨27,12⟩,⟨17,18⟩]
theorem bezout_3_reverse_h4 : U_3_reverse_h4*(poly (h4List i (conjugates 3)).reverse)+W_3_reverse_h4*((poly (h4List i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_h4 W_3_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_h4 : IsCoprime (poly (h4List i (conjugates 3)).reverse) ((poly (h4List i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_h4,W_3_reverse_h4,bezout_3_reverse_h4⟩
def U_3_gap : Polynomial (GP p) := poly [⟨25,21⟩,⟨9,15⟩,⟨11,8⟩]
def W_3_gap : Polynomial (GP p) := poly [⟨30,19⟩,⟨9,15⟩,⟨28,26⟩,⟨5,29⟩]
theorem bezout_3_gap : U_3_gap*(poly (gapList i (conjugates 3)))+W_3_gap*((poly (gapList i (conjugates 3))).derivative)=1 := by
  unfold U_3_gap W_3_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_gap : IsCoprime (poly (gapList i (conjugates 3))) ((poly (gapList i (conjugates 3))).derivative) := ⟨U_3_gap,W_3_gap,bezout_3_gap⟩
def U_3_reverse_gap : Polynomial (GP p) := poly [⟨14,13⟩,⟨5,29⟩,⟨22,16⟩]
def W_3_reverse_gap : Polynomial (GP p) := poly [⟨15,25⟩,⟨10,27⟩,⟨19,11⟩,⟨10,27⟩]
theorem bezout_3_reverse_gap : U_3_reverse_gap*(poly (gapList i (conjugates 3)).reverse)+W_3_reverse_gap*((poly (gapList i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_gap W_3_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_gap : IsCoprime (poly (gapList i (conjugates 3)).reverse) ((poly (gapList i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_gap,W_3_reverse_gap,bezout_3_reverse_gap⟩
def U_4_h4 : Polynomial (GP p) := poly [⟨30,22⟩,⟨17,5⟩,⟨26,8⟩]
def W_4_h4 : Polynomial (GP p) := poly [⟨11,26⟩,⟨26,6⟩,⟨14,26⟩,⟨9,29⟩]
theorem bezout_4_h4 : U_4_h4*(poly (h4List i (conjugates 4)))+W_4_h4*((poly (h4List i (conjugates 4))).derivative)=1 := by
  unfold U_4_h4 W_4_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_h4 : IsCoprime (poly (h4List i (conjugates 4))) ((poly (h4List i (conjugates 4))).derivative) := ⟨U_4_h4,W_4_h4,bezout_4_h4⟩
def U_4_reverse_h4 : Polynomial (GP p) := poly [⟨17,17⟩,⟨18,4⟩,⟨5,6⟩]
def W_4_reverse_h4 : Polynomial (GP p) := poly [⟨28,13⟩,⟨10,5⟩,⟨30,15⟩,⟨22,14⟩]
theorem bezout_4_reverse_h4 : U_4_reverse_h4*(poly (h4List i (conjugates 4)).reverse)+W_4_reverse_h4*((poly (h4List i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_h4 W_4_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_h4 : IsCoprime (poly (h4List i (conjugates 4)).reverse) ((poly (h4List i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_h4,W_4_reverse_h4,bezout_4_reverse_h4⟩
def U_4_gap : Polynomial (GP p) := poly [⟨5,13⟩,⟨10,18⟩,⟨8,21⟩]
def W_4_gap : Polynomial (GP p) := poly [⟨3,26⟩,⟨8,27⟩,⟨7,25⟩,⟨29,18⟩]
theorem bezout_4_gap : U_4_gap*(poly (gapList i (conjugates 4)))+W_4_gap*((poly (gapList i (conjugates 4))).derivative)=1 := by
  unfold U_4_gap W_4_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_gap : IsCoprime (poly (gapList i (conjugates 4))) ((poly (gapList i (conjugates 4))).derivative) := ⟨U_4_gap,W_4_gap,bezout_4_gap⟩
def U_4_reverse_gap : Polynomial (GP p) := poly [⟨10,11⟩,⟨17,30⟩,⟨5,27⟩]
def W_4_reverse_gap : Polynomial (GP p) := poly [⟨26,7⟩,⟨16,30⟩,⟨15,21⟩,⟨22,1⟩]
theorem bezout_4_reverse_gap : U_4_reverse_gap*(poly (gapList i (conjugates 4)).reverse)+W_4_reverse_gap*((poly (gapList i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_gap W_4_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_gap : IsCoprime (poly (gapList i (conjugates 4)).reverse) ((poly (gapList i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_gap,W_4_reverse_gap,bezout_4_reverse_gap⟩
def U_5_h4 : Polynomial (GP p) := poly [⟨16,3⟩,⟨15,3⟩,⟨26,5⟩]
def W_5_h4 : Polynomial (GP p) := poly [⟨3,15⟩,⟨16,29⟩,⟨22,1⟩,⟨9,22⟩]
theorem bezout_5_h4 : U_5_h4*(poly (h4List i (conjugates 5)))+W_5_h4*((poly (h4List i (conjugates 5))).derivative)=1 := by
  unfold U_5_h4 W_5_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_h4 : IsCoprime (poly (h4List i (conjugates 5))) ((poly (h4List i (conjugates 5))).derivative) := ⟨U_5_h4,W_5_h4,bezout_5_h4⟩
def U_5_reverse_h4 : Polynomial (GP p) := poly [⟨19,29⟩,⟨26,29⟩,⟨7,12⟩]
def W_5_reverse_h4 : Polynomial (GP p) := poly [⟨13,27⟩,⟨5,20⟩,⟨6,2⟩,⟨6,28⟩]
theorem bezout_5_reverse_h4 : U_5_reverse_h4*(poly (h4List i (conjugates 5)).reverse)+W_5_reverse_h4*((poly (h4List i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_h4 W_5_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_h4 : IsCoprime (poly (h4List i (conjugates 5)).reverse) ((poly (h4List i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_h4,W_5_reverse_h4,bezout_5_reverse_h4⟩
def U_5_gap : Polynomial (GP p) := poly [⟨28,25⟩,⟨17,9⟩,⟨18,13⟩]
def W_5_gap : Polynomial (GP p) := poly [⟨4,30⟩,⟨20,9⟩,⟨15,28⟩,⟨11,20⟩]
theorem bezout_5_gap : U_5_gap*(poly (gapList i (conjugates 5)))+W_5_gap*((poly (gapList i (conjugates 5))).derivative)=1 := by
  unfold U_5_gap W_5_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_gap : IsCoprime (poly (gapList i (conjugates 5))) ((poly (gapList i (conjugates 5))).derivative) := ⟨U_5_gap,W_5_gap,bezout_5_gap⟩
def U_5_reverse_gap : Polynomial (GP p) := poly [⟨19,4⟩,⟨16,10⟩,⟨0,15⟩]
def W_5_reverse_gap : Polynomial (GP p) := poly [⟨1,18⟩,⟨18,25⟩,⟨5,7⟩,⟨0,4⟩]
theorem bezout_5_reverse_gap : U_5_reverse_gap*(poly (gapList i (conjugates 5)).reverse)+W_5_reverse_gap*((poly (gapList i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_gap W_5_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_gap : IsCoprime (poly (gapList i (conjugates 5)).reverse) ((poly (gapList i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_gap,W_5_reverse_gap,bezout_5_reverse_gap⟩
def U_6_h4 : Polynomial (GP p) := poly [⟨4,12⟩,⟨8,22⟩,⟨17,13⟩]
def W_6_h4 : Polynomial (GP p) := poly [⟨22,22⟩,⟨14,26⟩,⟨20,2⟩,⟨19,20⟩]
theorem bezout_6_h4 : U_6_h4*(poly (h4List i (conjugates 6)))+W_6_h4*((poly (h4List i (conjugates 6))).derivative)=1 := by
  unfold U_6_h4 W_6_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_h4 : IsCoprime (poly (h4List i (conjugates 6))) ((poly (h4List i (conjugates 6))).derivative) := ⟨U_6_h4,W_6_h4,bezout_6_h4⟩
def U_6_reverse_h4 : Polynomial (GP p) := poly [⟨23,26⟩,⟨5,2⟩,⟨2,15⟩]
def W_6_reverse_h4 : Polynomial (GP p) := poly [⟨1,6⟩,⟨26,20⟩,⟨3,11⟩,⟨15,4⟩]
theorem bezout_6_reverse_h4 : U_6_reverse_h4*(poly (h4List i (conjugates 6)).reverse)+W_6_reverse_h4*((poly (h4List i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_h4 W_6_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_h4 : IsCoprime (poly (h4List i (conjugates 6)).reverse) ((poly (h4List i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_h4,W_6_reverse_h4,bezout_6_reverse_h4⟩
def U_6_gap : Polynomial (GP p) := poly [⟨14,27⟩,⟨6,26⟩,⟨7,5⟩]
def W_6_gap : Polynomial (GP p) := poly [⟨29,21⟩,⟨10,6⟩,⟨29,12⟩,⟨6,22⟩]
theorem bezout_6_gap : U_6_gap*(poly (gapList i (conjugates 6)))+W_6_gap*((poly (gapList i (conjugates 6))).derivative)=1 := by
  unfold U_6_gap W_6_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_gap : IsCoprime (poly (gapList i (conjugates 6))) ((poly (gapList i (conjugates 6))).derivative) := ⟨U_6_gap,W_6_gap,bezout_6_gap⟩
def U_6_reverse_gap : Polynomial (GP p) := poly [⟨21,29⟩,⟨10,27⟩,⟨6,30⟩]
def W_6_reverse_gap : Polynomial (GP p) := poly [⟨11,5⟩,⟨15,3⟩,⟨7,22⟩,⟨14,8⟩]
theorem bezout_6_reverse_gap : U_6_reverse_gap*(poly (gapList i (conjugates 6)).reverse)+W_6_reverse_gap*((poly (gapList i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_gap W_6_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_gap : IsCoprime (poly (gapList i (conjugates 6)).reverse) ((poly (gapList i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_gap,W_6_reverse_gap,bezout_6_reverse_gap⟩
def U_7_h4 : Polynomial (GP p) := poly [⟨28,7⟩,⟨15,1⟩,⟨23,23⟩]
def W_7_h4 : Polynomial (GP p) := poly [⟨24,24⟩,⟨28,7⟩,⟨26,30⟩,⟨2,2⟩]
theorem bezout_7_h4 : U_7_h4*(poly (h4List i (conjugates 7)))+W_7_h4*((poly (h4List i (conjugates 7))).derivative)=1 := by
  unfold U_7_h4 W_7_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_h4 : IsCoprime (poly (h4List i (conjugates 7))) ((poly (h4List i (conjugates 7))).derivative) := ⟨U_7_h4,W_7_h4,bezout_7_h4⟩
def U_7_reverse_h4 : Polynomial (GP p) := poly [⟨2,24⟩,⟨28,12⟩,⟨17,12⟩]
def W_7_reverse_h4 : Polynomial (GP p) := poly [⟨24,24⟩,⟨27,14⟩,⟨25,7⟩,⟨19,28⟩]
theorem bezout_7_reverse_h4 : U_7_reverse_h4*(poly (h4List i (conjugates 7)).reverse)+W_7_reverse_h4*((poly (h4List i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_h4 W_7_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_h4 : IsCoprime (poly (h4List i (conjugates 7)).reverse) ((poly (h4List i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_h4,W_7_reverse_h4,bezout_7_reverse_h4⟩
def U_7_gap : Polynomial (GP p) := poly [⟨8,14⟩,⟨3,24⟩,⟨6,1⟩]
def W_7_gap : Polynomial (GP p) := poly [⟨15,2⟩,⟨19,10⟩,⟨30,23⟩,⟨14,23⟩]
theorem bezout_7_gap : U_7_gap*(poly (gapList i (conjugates 7)))+W_7_gap*((poly (gapList i (conjugates 7))).derivative)=1 := by
  unfold U_7_gap W_7_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_gap : IsCoprime (poly (gapList i (conjugates 7))) ((poly (gapList i (conjugates 7))).derivative) := ⟨U_7_gap,W_7_gap,bezout_7_gap⟩
def U_7_reverse_gap : Polynomial (GP p) := poly [⟨21,29⟩,⟨3,19⟩,⟨21,19⟩]
def W_7_reverse_gap : Polynomial (GP p) := poly [⟨6,17⟩,⟨15,3⟩,⟨30,4⟩,⟨18,3⟩]
theorem bezout_7_reverse_gap : U_7_reverse_gap*(poly (gapList i (conjugates 7)).reverse)+W_7_reverse_gap*((poly (gapList i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_gap W_7_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_gap : IsCoprime (poly (gapList i (conjugates 7)).reverse) ((poly (gapList i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_gap,W_7_reverse_gap,bezout_7_reverse_gap⟩
def U_8_h4 : Polynomial (GP p) := poly [⟨28,24⟩,⟨24,16⟩,⟨2,7⟩]
def W_8_h4 : Polynomial (GP p) := poly [⟨9,12⟩,⟨24,19⟩,⟨14,6⟩,⟨15,6⟩]
theorem bezout_8_h4 : U_8_h4*(poly (h4List i (conjugates 8)))+W_8_h4*((poly (h4List i (conjugates 8))).derivative)=1 := by
  unfold U_8_h4 W_8_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_h4 : IsCoprime (poly (h4List i (conjugates 8))) ((poly (h4List i (conjugates 8))).derivative) := ⟨U_8_h4,W_8_h4,bezout_8_h4⟩
def U_8_reverse_h4 : Polynomial (GP p) := poly [⟨26,18⟩,⟨17,5⟩,⟨24,22⟩]
def W_8_reverse_h4 : Polynomial (GP p) := poly [⟨19,12⟩,⟨3,19⟩,⟨8,24⟩,⟨25,10⟩]
theorem bezout_8_reverse_h4 : U_8_reverse_h4*(poly (h4List i (conjugates 8)).reverse)+W_8_reverse_h4*((poly (h4List i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_h4 W_8_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_h4 : IsCoprime (poly (h4List i (conjugates 8)).reverse) ((poly (h4List i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_h4,W_8_reverse_h4,bezout_8_reverse_h4⟩
def U_8_gap : Polynomial (GP p) := poly [⟨14,18⟩,⟨5,2⟩,⟨22,15⟩]
def W_8_gap : Polynomial (GP p) := poly [⟨15,6⟩,⟨10,4⟩,⟨19,20⟩,⟨10,4⟩]
theorem bezout_8_gap : U_8_gap*(poly (gapList i (conjugates 8)))+W_8_gap*((poly (gapList i (conjugates 8))).derivative)=1 := by
  unfold U_8_gap W_8_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_gap : IsCoprime (poly (gapList i (conjugates 8))) ((poly (gapList i (conjugates 8))).derivative) := ⟨U_8_gap,W_8_gap,bezout_8_gap⟩
def U_8_reverse_gap : Polynomial (GP p) := poly [⟨25,10⟩,⟨9,16⟩,⟨11,23⟩]
def W_8_reverse_gap : Polynomial (GP p) := poly [⟨30,12⟩,⟨9,16⟩,⟨28,5⟩,⟨5,2⟩]
theorem bezout_8_reverse_gap : U_8_reverse_gap*(poly (gapList i (conjugates 8)).reverse)+W_8_reverse_gap*((poly (gapList i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_gap W_8_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_gap : IsCoprime (poly (gapList i (conjugates 8)).reverse) ((poly (gapList i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_gap,W_8_reverse_gap,bezout_8_reverse_gap⟩
def U_9_h4 : Polynomial (GP p) := poly [⟨4,15⟩,⟨6,7⟩,⟨23,24⟩]
def W_9_h4 : Polynomial (GP p) := poly [⟨9,8⟩,⟨1,6⟩,⟨9,22⟩,⟨2,25⟩]
theorem bezout_9_h4 : U_9_h4*(poly (h4List i (conjugates 9)))+W_9_h4*((poly (h4List i (conjugates 9))).derivative)=1 := by
  unfold U_9_h4 W_9_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_h4 : IsCoprime (poly (h4List i (conjugates 9))) ((poly (h4List i (conjugates 9))).derivative) := ⟨U_9_h4,W_9_h4,bezout_9_h4⟩
def U_9_reverse_h4 : Polynomial (GP p) := poly [⟨17,30⟩,⟨10,22⟩,⟨26,0⟩]
def W_9_reverse_h4 : Polynomial (GP p) := poly [⟨5,2⟩,⟨24,25⟩,⟨24,12⟩,⟨9,0⟩]
theorem bezout_9_reverse_h4 : U_9_reverse_h4*(poly (h4List i (conjugates 9)).reverse)+W_9_reverse_h4*((poly (h4List i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_h4 W_9_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_h4 : IsCoprime (poly (h4List i (conjugates 9)).reverse) ((poly (h4List i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_h4,W_9_reverse_h4,bezout_9_reverse_h4⟩
def U_9_gap : Polynomial (GP p) := poly [⟨7,21⟩,⟨25,16⟩,⟨10,8⟩]
def W_9_gap : Polynomial (GP p) := poly [⟨28,2⟩,⟨5,15⟩,⟨2,5⟩,⟨13,29⟩]
theorem bezout_9_gap : U_9_gap*(poly (gapList i (conjugates 9)))+W_9_gap*((poly (gapList i (conjugates 9))).derivative)=1 := by
  unfold U_9_gap W_9_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_gap : IsCoprime (poly (gapList i (conjugates 9))) ((poly (gapList i (conjugates 9))).derivative) := ⟨U_9_gap,W_9_gap,bezout_9_gap⟩
def U_9_reverse_gap : Polynomial (GP p) := poly [⟨10,1⟩,⟨30,12⟩,⟨28,21⟩]
def W_9_reverse_gap : Polynomial (GP p) := poly [⟨22,29⟩,⟨16,14⟩,⟨21,27⟩,⟨24,18⟩]
theorem bezout_9_reverse_gap : U_9_reverse_gap*(poly (gapList i (conjugates 9)).reverse)+W_9_reverse_gap*((poly (gapList i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_gap W_9_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_gap : IsCoprime (poly (gapList i (conjugates 9)).reverse) ((poly (gapList i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_gap,W_9_reverse_gap,bezout_9_reverse_gap⟩
def U_10_h4 : Polynomial (GP p) := poly [⟨14,25⟩,⟨3,6⟩,⟨20,20⟩]
def W_10_h4 : Polynomial (GP p) := poly [⟨16,15⟩,⟨14,25⟩,⟨30,25⟩,⟨26,26⟩]
theorem bezout_10_h4 : U_10_h4*(poly (h4List i (conjugates 10)))+W_10_h4*((poly (h4List i (conjugates 10))).derivative)=1 := by
  unfold U_10_h4 W_10_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_h4 : IsCoprime (poly (h4List i (conjugates 10))) ((poly (h4List i (conjugates 10))).derivative) := ⟨U_10_h4,W_10_h4,bezout_10_h4⟩
def U_10_reverse_h4 : Polynomial (GP p) := poly [⟨27,10⟩,⟨26,11⟩,⟨14,25⟩]
def W_10_reverse_h4 : Polynomial (GP p) := poly [⟨12,19⟩,⟨8,11⟩,⟨21,9⟩,⟨12,17⟩]
theorem bezout_10_reverse_h4 : U_10_reverse_h4*(poly (h4List i (conjugates 10)).reverse)+W_10_reverse_h4*((poly (h4List i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_h4 W_10_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_h4 : IsCoprime (poly (h4List i (conjugates 10)).reverse) ((poly (h4List i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_h4,W_10_reverse_h4,bezout_10_reverse_h4⟩
def U_10_gap : Polynomial (GP p) := poly [⟨2,12⟩,⟨18,10⟩,⟨2,10⟩]
def W_10_gap : Polynomial (GP p) := poly [⟨5,22⟩,⟨28,13⟩,⟨25,7⟩,⟨15,13⟩]
theorem bezout_10_gap : U_10_gap*(poly (gapList i (conjugates 10)))+W_10_gap*((poly (gapList i (conjugates 10))).derivative)=1 := by
  unfold U_10_gap W_10_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_gap : IsCoprime (poly (gapList i (conjugates 10))) ((poly (gapList i (conjugates 10))).derivative) := ⟨U_10_gap,W_10_gap,bezout_10_gap⟩
def U_10_reverse_gap : Polynomial (GP p) := poly [⟨17,9⟩,⟨18,11⟩,⟨5,25⟩]
def W_10_reverse_gap : Polynomial (GP p) := poly [⟨28,19⟩,⟨21,2⟩,⟨25,17⟩,⟨22,17⟩]
theorem bezout_10_reverse_gap : U_10_reverse_gap*(poly (gapList i (conjugates 10)).reverse)+W_10_reverse_gap*((poly (gapList i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_gap W_10_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_gap : IsCoprime (poly (gapList i (conjugates 10)).reverse) ((poly (gapList i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_gap,W_10_reverse_gap,bezout_10_reverse_gap⟩
def U_11_h4 : Polynomial (GP p) := poly [⟨7,0⟩,⟨21,13⟩,⟨28,15⟩]
def W_11_h4 : Polynomial (GP p) := poly [⟨20,20⟩,⟨13,9⟩,⟨5,10⟩,⟨24,4⟩]
theorem bezout_11_h4 : U_11_h4*(poly (h4List i (conjugates 11)))+W_11_h4*((poly (h4List i (conjugates 11))).derivative)=1 := by
  unfold U_11_h4 W_11_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_h4 : IsCoprime (poly (h4List i (conjugates 11))) ((poly (h4List i (conjugates 11))).derivative) := ⟨U_11_h4,W_11_h4,bezout_11_h4⟩
def U_11_reverse_h4 : Polynomial (GP p) := poly [⟨19,10⟩,⟨12,14⟩,⟨18,19⟩]
def W_11_reverse_h4 : Polynomial (GP p) := poly [⟨16,2⟩,⟨19,23⟩,⟨24,4⟩,⟨11,3⟩]
theorem bezout_11_reverse_h4 : U_11_reverse_h4*(poly (h4List i (conjugates 11)).reverse)+W_11_reverse_h4*((poly (h4List i (conjugates 11)).reverse).derivative)=1 := by
  unfold U_11_reverse_h4 W_11_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_reverse_h4 : IsCoprime (poly (h4List i (conjugates 11)).reverse) ((poly (h4List i (conjugates 11)).reverse).derivative) := ⟨U_11_reverse_h4,W_11_reverse_h4,bezout_11_reverse_h4⟩
def U_11_gap : Polynomial (GP p) := poly [⟨11,18⟩,⟨9,29⟩,⟨9,24⟩]
def W_11_gap : Polynomial (GP p) := poly [⟨23,12⟩,⟨30,4⟩,⟨28,11⟩,⟨21,25⟩]
theorem bezout_11_gap : U_11_gap*(poly (gapList i (conjugates 11)))+W_11_gap*((poly (gapList i (conjugates 11))).derivative)=1 := by
  unfold U_11_gap W_11_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_gap : IsCoprime (poly (gapList i (conjugates 11))) ((poly (gapList i (conjugates 11))).derivative) := ⟨U_11_gap,W_11_gap,bezout_11_gap⟩
def U_11_reverse_gap : Polynomial (GP p) := poly [⟨30,26⟩,⟨12,14⟩,⟨2,15⟩]
def W_11_reverse_gap : Polynomial (GP p) := poly [⟨28,23⟩,⟨17,23⟩,⟨27,16⟩,⟨15,4⟩]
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
end ArithCoh.Parshin.ModularPacketPowerStress.Local.RowControl31
