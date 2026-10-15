import RequestProject.Parshin.IntrinsicDescent.LocalCriterion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Local.Row40
open Certificate Model
abbrev p : ℕ := 43
def i : GP p := ⟨0,1⟩
def root : GP p := ⟨7,0⟩
theorem prime : Nat.Prime p := by norm_num [p]
theorem imaginary : i^2= -1 := by decide +kernel
def conjugates : Fin 12 → GP p := ![⟨7,0⟩,⟨24,0⟩,⟨6,31⟩,⟨20,7⟩,⟨6,12⟩,⟨28,21⟩,⟨39,35⟩,⟨37,2⟩,⟨20,36⟩,⟨28,22⟩,⟨37,41⟩,⟨39,8⟩]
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
theorem actual_source : (horner (Deck.Ncoeff.map (coefficient i)) root)^2=(⟨33,0⟩*inverse (⟨9,0⟩:GP p))^2*(horner (Deck.Dcoeff.map (coefficient i)) root) := by decide +kernel
theorem contact_factor : horner (Deck.Vcoeff.map (coefficient i)) root=0 := by decide +kernel
theorem unit_parameter : (1205617652931049708492673:ℕ)%p ≠ 0 ∧ (5496427895691167343614226:ℕ)%p ≠ 0 ∧ ((5496427895691167343614226:ℤ)^4-432*(1205617652931049708492673:ℤ)^4)%p ≠ 0 := by decide +kernel
def U_0_branch_derivative : Polynomial (GP p) := poly [⟨0,0⟩,⟨0,2⟩]
def W_0_branch_derivative : Polynomial (GP p) := poly [⟨0,10⟩,⟨0,0⟩,⟨0,28⟩]
theorem bezout_0_branch_derivative : U_0_branch_derivative*(poly (branchList i (conjugates 0)))+W_0_branch_derivative*((poly (branchList i (conjugates 0))).derivative)=1 := by
  unfold U_0_branch_derivative W_0_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_derivative : IsCoprime (poly (branchList i (conjugates 0))) ((poly (branchList i (conjugates 0))).derivative) := ⟨U_0_branch_derivative,W_0_branch_derivative,bezout_0_branch_derivative⟩
def U_0_branch_projection : Polynomial (GP p) := poly [⟨6,0⟩,⟨0,30⟩]
def W_0_branch_projection : Polynomial (GP p) := poly [⟨14,0⟩,⟨0,37⟩,⟨5,0⟩]
theorem bezout_0_branch_projection : U_0_branch_projection*(poly (branchList i (conjugates 0)))+W_0_branch_projection*(poly (h2List i (conjugates 0)))=1 := by
  unfold U_0_branch_projection W_0_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_projection : IsCoprime (poly (branchList i (conjugates 0))) (poly (h2List i (conjugates 0))) := ⟨U_0_branch_projection,W_0_branch_projection,bezout_0_branch_projection⟩
def U_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨0,0⟩,⟨0,41⟩]
def W_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨0,33⟩,⟨0,0⟩,⟨0,15⟩]
theorem bezout_0_reverse_branch_derivative : U_0_reverse_branch_derivative*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_derivative*((poly (branchList i (conjugates 0)).reverse).derivative)=1 := by
  unfold U_0_reverse_branch_derivative W_0_reverse_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_derivative : IsCoprime (poly (branchList i (conjugates 0)).reverse) ((poly (branchList i (conjugates 0)).reverse).derivative) := ⟨U_0_reverse_branch_derivative,W_0_reverse_branch_derivative,bezout_0_reverse_branch_derivative⟩
def U_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨26,0⟩,⟨0,4⟩]
def W_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨16,0⟩,⟨0,37⟩,⟨3,0⟩]
theorem bezout_0_reverse_branch_projection : U_0_reverse_branch_projection*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_projection*(poly (h2List i (conjugates 0)).reverse)=1 := by
  unfold U_0_reverse_branch_projection W_0_reverse_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_projection : IsCoprime (poly (branchList i (conjugates 0)).reverse) (poly (h2List i (conjugates 0)).reverse) := ⟨U_0_reverse_branch_projection,W_0_reverse_branch_projection,bezout_0_reverse_branch_projection⟩
def U_1_h4 : Polynomial (GP p) := poly [⟨37,17⟩,⟨10,13⟩,⟨42,0⟩]
def W_1_h4 : Polynomial (GP p) := poly [⟨19,10⟩,⟨24,18⟩,⟨34,27⟩,⟨11,0⟩]
theorem bezout_1_h4 : U_1_h4*(poly (h4List i (conjugates 1)))+W_1_h4*((poly (h4List i (conjugates 1))).derivative)=1 := by
  unfold U_1_h4 W_1_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_h4 : IsCoprime (poly (h4List i (conjugates 1))) ((poly (h4List i (conjugates 1))).derivative) := ⟨U_1_h4,W_1_h4,bezout_1_h4⟩
def U_1_reverse_h4 : Polynomial (GP p) := poly [⟨11,3⟩,⟨17,39⟩,⟨23,5⟩]
def W_1_reverse_h4 : Polynomial (GP p) := poly [⟨18,23⟩,⟨42,31⟩,⟨32,38⟩,⟨5,31⟩]
theorem bezout_1_reverse_h4 : U_1_reverse_h4*(poly (h4List i (conjugates 1)).reverse)+W_1_reverse_h4*((poly (h4List i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_h4 W_1_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_h4 : IsCoprime (poly (h4List i (conjugates 1)).reverse) ((poly (h4List i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_h4,W_1_reverse_h4,bezout_1_reverse_h4⟩
def U_1_gap : Polynomial (GP p) := poly [⟨40,1⟩,⟨39,9⟩,⟨34,13⟩]
def W_1_gap : Polynomial (GP p) := poly [⟨0,24⟩,⟨11,25⟩,⟨30,40⟩,⟨13,29⟩]
theorem bezout_1_gap : U_1_gap*(poly (gapList i (conjugates 1)))+W_1_gap*((poly (gapList i (conjugates 1))).derivative)=1 := by
  unfold U_1_gap W_1_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_gap : IsCoprime (poly (gapList i (conjugates 1))) ((poly (gapList i (conjugates 1))).derivative) := ⟨U_1_gap,W_1_gap,bezout_1_gap⟩
def U_1_reverse_gap : Polynomial (GP p) := poly [⟨24,6⟩,⟨28,42⟩,⟨35,10⟩]
def W_1_reverse_gap : Polynomial (GP p) := poly [⟨23,41⟩,⟨41,21⟩,⟨5,29⟩,⟨2,19⟩]
theorem bezout_1_reverse_gap : U_1_reverse_gap*(poly (gapList i (conjugates 1)).reverse)+W_1_reverse_gap*((poly (gapList i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_gap W_1_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_gap : IsCoprime (poly (gapList i (conjugates 1)).reverse) ((poly (gapList i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_gap,W_1_reverse_gap,bezout_1_reverse_gap⟩
def U_2_h4 : Polynomial (GP p) := poly [⟨29,37⟩,⟨41,10⟩,⟨38,19⟩]
def W_2_h4 : Polynomial (GP p) := poly [⟨5,40⟩,⟨17,8⟩,⟨28,23⟩,⟨12,6⟩]
theorem bezout_2_h4 : U_2_h4*(poly (h4List i (conjugates 2)))+W_2_h4*((poly (h4List i (conjugates 2))).derivative)=1 := by
  unfold U_2_h4 W_2_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_h4 : IsCoprime (poly (h4List i (conjugates 2))) ((poly (h4List i (conjugates 2))).derivative) := ⟨U_2_h4,W_2_h4,bezout_2_h4⟩
def U_2_reverse_h4 : Polynomial (GP p) := poly [⟨9,10⟩,⟨30,26⟩,⟨9,14⟩]
def W_2_reverse_h4 : Polynomial (GP p) := poly [⟨27,33⟩,⟨9,3⟩,⟨22,29⟩,⟨30,18⟩]
theorem bezout_2_reverse_h4 : U_2_reverse_h4*(poly (h4List i (conjugates 2)).reverse)+W_2_reverse_h4*((poly (h4List i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_h4 W_2_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_h4 : IsCoprime (poly (h4List i (conjugates 2)).reverse) ((poly (h4List i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_h4,W_2_reverse_h4,bezout_2_reverse_h4⟩
def U_2_gap : Polynomial (GP p) := poly [⟨16,6⟩,⟨18,1⟩,⟨5,40⟩]
def W_2_gap : Polynomial (GP p) := poly [⟨12,8⟩,⟨13,21⟩,⟨37,14⟩,⟨31,33⟩]
theorem bezout_2_gap : U_2_gap*(poly (gapList i (conjugates 2)))+W_2_gap*((poly (gapList i (conjugates 2))).derivative)=1 := by
  unfold U_2_gap W_2_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_gap : IsCoprime (poly (gapList i (conjugates 2))) ((poly (gapList i (conjugates 2))).derivative) := ⟨U_2_gap,W_2_gap,bezout_2_gap⟩
def U_2_reverse_gap : Polynomial (GP p) := poly [⟨15,16⟩,⟨19,18⟩,⟨9,24⟩]
def W_2_reverse_gap : Polynomial (GP p) := poly [⟨38,12⟩,⟨31,13⟩,⟨8,37⟩,⟨30,37⟩]
theorem bezout_2_reverse_gap : U_2_reverse_gap*(poly (gapList i (conjugates 2)).reverse)+W_2_reverse_gap*((poly (gapList i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_gap W_2_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_gap : IsCoprime (poly (gapList i (conjugates 2)).reverse) ((poly (gapList i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_gap,W_2_reverse_gap,bezout_2_reverse_gap⟩
def U_3_h4 : Polynomial (GP p) := poly [⟨12,4⟩,⟨21,34⟩,⟨21,21⟩]
def W_3_h4 : Polynomial (GP p) := poly [⟨24,3⟩,⟨37,13⟩,⟨8,15⟩,⟨27,27⟩]
theorem bezout_3_h4 : U_3_h4*(poly (h4List i (conjugates 3)))+W_3_h4*((poly (h4List i (conjugates 3))).derivative)=1 := by
  unfold U_3_h4 W_3_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_h4 : IsCoprime (poly (h4List i (conjugates 3))) ((poly (h4List i (conjugates 3))).derivative) := ⟨U_3_h4,W_3_h4,bezout_3_h4⟩
def U_3_reverse_h4 : Polynomial (GP p) := poly [⟨32,33⟩,⟨21,27⟩,⟨17,17⟩]
def W_3_reverse_h4 : Polynomial (GP p) := poly [⟨20,14⟩,⟨6,18⟩,⟨24,6⟩,⟨28,28⟩]
theorem bezout_3_reverse_h4 : U_3_reverse_h4*(poly (h4List i (conjugates 3)).reverse)+W_3_reverse_h4*((poly (h4List i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_h4 W_3_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_h4 : IsCoprime (poly (h4List i (conjugates 3)).reverse) ((poly (h4List i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_h4,W_3_reverse_h4,bezout_3_reverse_h4⟩
def U_3_gap : Polynomial (GP p) := poly [⟨29,30⟩,⟨21,41⟩,⟨11,1⟩]
def W_3_gap : Polynomial (GP p) := poly [⟨12,5⟩,⟨37,19⟩,⟨36,15⟩,⟨8,32⟩]
theorem bezout_3_gap : U_3_gap*(poly (gapList i (conjugates 3)))+W_3_gap*((poly (gapList i (conjugates 3))).derivative)=1 := by
  unfold U_3_gap W_3_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_gap : IsCoprime (poly (gapList i (conjugates 3))) ((poly (gapList i (conjugates 3))).derivative) := ⟨U_3_gap,W_3_gap,bezout_3_gap⟩
def U_3_reverse_gap : Polynomial (GP p) := poly [⟨18,29⟩,⟨8,32⟩,⟨41,35⟩]
def W_3_reverse_gap : Polynomial (GP p) := poly [⟨6,24⟩,⟨20,37⟩,⟨26,18⟩,⟨22,2⟩]
theorem bezout_3_reverse_gap : U_3_reverse_gap*(poly (gapList i (conjugates 3)).reverse)+W_3_reverse_gap*((poly (gapList i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_gap W_3_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_gap : IsCoprime (poly (gapList i (conjugates 3)).reverse) ((poly (gapList i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_gap,W_3_reverse_gap,bezout_3_reverse_gap⟩
def U_4_h4 : Polynomial (GP p) := poly [⟨16,19⟩,⟨28,34⟩,⟨41,1⟩]
def W_4_h4 : Polynomial (GP p) := poly [⟨11,11⟩,⟨8,11⟩,⟨18,14⟩,⟨22,32⟩]
theorem bezout_4_h4 : U_4_h4*(poly (h4List i (conjugates 4)))+W_4_h4*((poly (h4List i (conjugates 4))).derivative)=1 := by
  unfold U_4_h4 W_4_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_h4 : IsCoprime (poly (h4List i (conjugates 4))) ((poly (h4List i (conjugates 4))).derivative) := ⟨U_4_h4,W_4_h4,bezout_4_h4⟩
def U_4_reverse_h4 : Polynomial (GP p) := poly [⟨0,42⟩,⟨30,18⟩,⟨25,18⟩]
def W_4_reverse_h4 : Polynomial (GP p) := poly [⟨14,9⟩,⟨7,2⟩,⟨5,0⟩,⟨26,17⟩]
theorem bezout_4_reverse_h4 : U_4_reverse_h4*(poly (h4List i (conjugates 4)).reverse)+W_4_reverse_h4*((poly (h4List i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_h4 W_4_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_h4 : IsCoprime (poly (h4List i (conjugates 4)).reverse) ((poly (h4List i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_h4,W_4_reverse_h4,bezout_4_reverse_h4⟩
def U_4_gap : Polynomial (GP p) := poly [⟨3,16⟩,⟨34,30⟩,⟨30,11⟩]
def W_4_gap : Polynomial (GP p) := poly [⟨21,29⟩,⟨32,13⟩,⟨3,33⟩,⟨14,8⟩]
theorem bezout_4_gap : U_4_gap*(poly (gapList i (conjugates 4)))+W_4_gap*((poly (gapList i (conjugates 4))).derivative)=1 := by
  unfold U_4_gap W_4_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_gap : IsCoprime (poly (gapList i (conjugates 4))) ((poly (gapList i (conjugates 4))).derivative) := ⟨U_4_gap,W_4_gap,bezout_4_gap⟩
def U_4_reverse_gap : Polynomial (GP p) := poly [⟨9,14⟩,⟨2,24⟩,⟨2,31⟩]
def W_4_reverse_gap : Polynomial (GP p) := poly [⟨36,41⟩,⟨10,6⟩,⟨28,35⟩,⟨21,3⟩]
theorem bezout_4_reverse_gap : U_4_reverse_gap*(poly (gapList i (conjugates 4)).reverse)+W_4_reverse_gap*((poly (gapList i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_gap W_4_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_gap : IsCoprime (poly (gapList i (conjugates 4)).reverse) ((poly (gapList i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_gap,W_4_reverse_gap,bezout_4_reverse_gap⟩
def U_5_h4 : Polynomial (GP p) := poly [⟨12,33⟩,⟨30,15⟩,⟨22,8⟩]
def W_5_h4 : Polynomial (GP p) := poly [⟨33,14⟩,⟨35,8⟩,⟨11,17⟩,⟨16,41⟩]
theorem bezout_5_h4 : U_5_h4*(poly (h4List i (conjugates 5)))+W_5_h4*((poly (h4List i (conjugates 5))).derivative)=1 := by
  unfold U_5_h4 W_5_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_h4 : IsCoprime (poly (h4List i (conjugates 5))) ((poly (h4List i (conjugates 5))).derivative) := ⟨U_5_h4,W_5_h4,bezout_5_h4⟩
def U_5_reverse_h4 : Polynomial (GP p) := poly [⟨21,20⟩,⟨23,29⟩,⟨39,8⟩]
def W_5_reverse_h4 : Polynomial (GP p) := poly [⟨24,8⟩,⟨37,32⟩,⟨4,11⟩,⟨1,41⟩]
theorem bezout_5_reverse_h4 : U_5_reverse_h4*(poly (h4List i (conjugates 5)).reverse)+W_5_reverse_h4*((poly (h4List i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_h4 W_5_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_h4 : IsCoprime (poly (h4List i (conjugates 5)).reverse) ((poly (h4List i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_h4,W_5_reverse_h4,bezout_5_reverse_h4⟩
def U_5_gap : Polynomial (GP p) := poly [⟨31,31⟩,⟨17,31⟩,⟨24,31⟩]
def W_5_gap : Polynomial (GP p) := poly [⟨36,20⟩,⟨1,1⟩,⟨23,4⟩,⟨37,3⟩]
theorem bezout_5_gap : U_5_gap*(poly (gapList i (conjugates 5)))+W_5_gap*((poly (gapList i (conjugates 5))).derivative)=1 := by
  unfold U_5_gap W_5_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_gap : IsCoprime (poly (gapList i (conjugates 5))) ((poly (gapList i (conjugates 5))).derivative) := ⟨U_5_gap,W_5_gap,bezout_5_gap⟩
def U_5_reverse_gap : Polynomial (GP p) := poly [⟨39,24⟩,⟨30,6⟩,⟨36,26⟩]
def W_5_reverse_gap : Polynomial (GP p) := poly [⟨19,42⟩,⟨29,41⟩,⟨33,41⟩,⟨34,15⟩]
theorem bezout_5_reverse_gap : U_5_reverse_gap*(poly (gapList i (conjugates 5)).reverse)+W_5_reverse_gap*((poly (gapList i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_gap W_5_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_gap : IsCoprime (poly (gapList i (conjugates 5)).reverse) ((poly (gapList i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_gap,W_5_reverse_gap,bezout_5_reverse_gap⟩
def U_6_h4 : Polynomial (GP p) := poly [⟨17,5⟩,⟨41,30⟩,⟨22,17⟩]
def W_6_h4 : Polynomial (GP p) := poly [⟨34,16⟩,⟨18,20⟩,⟨19,35⟩,⟨16,28⟩]
theorem bezout_6_h4 : U_6_h4*(poly (h4List i (conjugates 6)))+W_6_h4*((poly (h4List i (conjugates 6))).derivative)=1 := by
  unfold U_6_h4 W_6_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_h4 : IsCoprime (poly (h4List i (conjugates 6))) ((poly (h4List i (conjugates 6))).derivative) := ⟨U_6_h4,W_6_h4,bezout_6_h4⟩
def U_6_reverse_h4 : Polynomial (GP p) := poly [⟨37,17⟩,⟨16,39⟩,⟨33,21⟩]
def W_6_reverse_h4 : Polynomial (GP p) := poly [⟨21,24⟩,⟨23,2⟩,⟨37,25⟩,⟨24,27⟩]
theorem bezout_6_reverse_h4 : U_6_reverse_h4*(poly (h4List i (conjugates 6)).reverse)+W_6_reverse_h4*((poly (h4List i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_h4 W_6_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_h4 : IsCoprime (poly (h4List i (conjugates 6)).reverse) ((poly (h4List i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_h4,W_6_reverse_h4,bezout_6_reverse_h4⟩
def U_6_gap : Polynomial (GP p) := poly [⟨2,19⟩,⟨2,41⟩,⟨39,38⟩]
def W_6_gap : Polynomial (GP p) := poly [⟨11,21⟩,⟨7,2⟩,⟨28,15⟩,⟨1,12⟩]
theorem bezout_6_gap : U_6_gap*(poly (gapList i (conjugates 6)))+W_6_gap*((poly (gapList i (conjugates 6))).derivative)=1 := by
  unfold U_6_gap W_6_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_gap : IsCoprime (poly (gapList i (conjugates 6))) ((poly (gapList i (conjugates 6))).derivative) := ⟨U_6_gap,W_6_gap,bezout_6_gap⟩
def U_6_reverse_gap : Polynomial (GP p) := poly [⟨6,23⟩,⟨27,41⟩,⟨16,12⟩]
def W_6_reverse_gap : Polynomial (GP p) := poly [⟨9,23⟩,⟨21,16⟩,⟨34,15⟩,⟨39,40⟩]
theorem bezout_6_reverse_gap : U_6_reverse_gap*(poly (gapList i (conjugates 6)).reverse)+W_6_reverse_gap*((poly (gapList i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_gap W_6_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_gap : IsCoprime (poly (gapList i (conjugates 6)).reverse) ((poly (gapList i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_gap,W_6_reverse_gap,bezout_6_reverse_gap⟩
def U_7_h4 : Polynomial (GP p) := poly [⟨21,26⟩,⟨8,38⟩,⟨39,22⟩]
def W_7_h4 : Polynomial (GP p) := poly [⟨14,39⟩,⟨41,26⟩,⟨7,4⟩,⟨1,16⟩]
theorem bezout_7_h4 : U_7_h4*(poly (h4List i (conjugates 7)))+W_7_h4*((poly (h4List i (conjugates 7))).derivative)=1 := by
  unfold U_7_h4 W_7_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_h4 : IsCoprime (poly (h4List i (conjugates 7))) ((poly (h4List i (conjugates 7))).derivative) := ⟨U_7_h4,W_7_h4,bezout_7_h4⟩
def U_7_reverse_h4 : Polynomial (GP p) := poly [⟨16,12⟩,⟨9,18⟩,⟨10,11⟩]
def W_7_reverse_h4 : Polynomial (GP p) := poly [⟨4,39⟩,⟨20,36⟩,⟨9,20⟩,⟨19,8⟩]
theorem bezout_7_reverse_h4 : U_7_reverse_h4*(poly (h4List i (conjugates 7)).reverse)+W_7_reverse_h4*((poly (h4List i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_h4 W_7_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_h4 : IsCoprime (poly (h4List i (conjugates 7)).reverse) ((poly (h4List i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_h4,W_7_reverse_h4,bezout_7_reverse_h4⟩
def U_7_gap : Polynomial (GP p) := poly [⟨8,32⟩,⟨11,24⟩,⟨4,42⟩]
def W_7_gap : Polynomial (GP p) := poly [⟨16,7⟩,⟨28,26⟩,⟨25,35⟩,⟨42,11⟩]
theorem bezout_7_gap : U_7_gap*(poly (gapList i (conjugates 7)))+W_7_gap*((poly (gapList i (conjugates 7))).derivative)=1 := by
  unfold U_7_gap W_7_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_gap : IsCoprime (poly (gapList i (conjugates 7))) ((poly (gapList i (conjugates 7))).derivative) := ⟨U_7_gap,W_7_gap,bezout_7_gap⟩
def U_7_reverse_gap : Polynomial (GP p) := poly [⟨14,13⟩,⟨3,4⟩,⟨23,5⟩]
def W_7_reverse_gap : Polynomial (GP p) := poly [⟨22,5⟩,⟨6,24⟩,⟨42,13⟩,⟨5,31⟩]
theorem bezout_7_reverse_gap : U_7_reverse_gap*(poly (gapList i (conjugates 7)).reverse)+W_7_reverse_gap*((poly (gapList i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_gap W_7_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_gap : IsCoprime (poly (gapList i (conjugates 7)).reverse) ((poly (gapList i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_gap,W_7_reverse_gap,bezout_7_reverse_gap⟩
def U_8_h4 : Polynomial (GP p) := poly [⟨3,42⟩,⟨8,28⟩,⟨4,39⟩]
def W_8_h4 : Polynomial (GP p) := poly [⟨12,20⟩,⟨20,29⟩,⟨1,25⟩,⟨42,1⟩]
theorem bezout_8_h4 : U_8_h4*(poly (h4List i (conjugates 8)))+W_8_h4*((poly (h4List i (conjugates 8))).derivative)=1 := by
  unfold U_8_h4 W_8_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_h4 : IsCoprime (poly (h4List i (conjugates 8))) ((poly (h4List i (conjugates 8))).derivative) := ⟨U_8_h4,W_8_h4,bezout_8_h4⟩
def U_8_reverse_h4 : Polynomial (GP p) := poly [⟨42,40⟩,⟨39,42⟩,⟨14,29⟩]
def W_8_reverse_h4 : Polynomial (GP p) := poly [⟨40,15⟩,⟨24,14⟩,⟨20,38⟩,⟨18,25⟩]
theorem bezout_8_reverse_h4 : U_8_reverse_h4*(poly (h4List i (conjugates 8)).reverse)+W_8_reverse_h4*((poly (h4List i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_h4 W_8_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_h4 : IsCoprime (poly (h4List i (conjugates 8)).reverse) ((poly (h4List i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_h4,W_8_reverse_h4,bezout_8_reverse_h4⟩
def U_8_gap : Polynomial (GP p) := poly [⟨30,9⟩,⟨42,4⟩,⟨11,42⟩]
def W_8_gap : Polynomial (GP p) := poly [⟨10,3⟩,⟨19,10⟩,⟨29,13⟩,⟨8,11⟩]
theorem bezout_8_gap : U_8_gap*(poly (gapList i (conjugates 8)))+W_8_gap*((poly (gapList i (conjugates 8))).derivative)=1 := by
  unfold U_8_gap W_8_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_gap : IsCoprime (poly (gapList i (conjugates 8))) ((poly (gapList i (conjugates 8))).derivative) := ⟨U_8_gap,W_8_gap,bezout_8_gap⟩
def U_8_reverse_gap : Polynomial (GP p) := poly [⟨34,36⟩,⟨35,32⟩,⟨4,27⟩]
def W_8_reverse_gap : Polynomial (GP p) := poly [⟨20,6⟩,⟨33,40⟩,⟨17,18⟩,⟨42,4⟩]
theorem bezout_8_reverse_gap : U_8_reverse_gap*(poly (gapList i (conjugates 8)).reverse)+W_8_reverse_gap*((poly (gapList i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_gap W_8_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_gap : IsCoprime (poly (gapList i (conjugates 8)).reverse) ((poly (gapList i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_gap,W_8_reverse_gap,bezout_8_reverse_gap⟩
def U_9_h4 : Polynomial (GP p) := poly [⟨13,26⟩,⟨39,4⟩,⟨10,6⟩]
def W_9_h4 : Polynomial (GP p) := poly [⟨32,40⟩,⟨17,10⟩,⟨41,40⟩,⟨19,20⟩]
theorem bezout_9_h4 : U_9_h4*(poly (h4List i (conjugates 9)))+W_9_h4*((poly (h4List i (conjugates 9))).derivative)=1 := by
  unfold U_9_h4 W_9_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_h4 : IsCoprime (poly (h4List i (conjugates 9))) ((poly (h4List i (conjugates 9))).derivative) := ⟨U_9_h4,W_9_h4,bezout_9_h4⟩
def U_9_reverse_h4 : Polynomial (GP p) := poly [⟨4,5⟩,⟨12,23⟩,⟨10,36⟩]
def W_9_reverse_h4 : Polynomial (GP p) := poly [⟨29,39⟩,⟨7,36⟩,⟨36,10⟩,⟨19,34⟩]
theorem bezout_9_reverse_h4 : U_9_reverse_h4*(poly (h4List i (conjugates 9)).reverse)+W_9_reverse_h4*((poly (h4List i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_h4 W_9_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_h4 : IsCoprime (poly (h4List i (conjugates 9)).reverse) ((poly (h4List i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_h4,W_9_reverse_h4,bezout_9_reverse_h4⟩
def U_9_gap : Polynomial (GP p) := poly [⟨17,13⟩,⟨32,37⟩,⟨21,18⟩]
def W_9_gap : Polynomial (GP p) := poly [⟨18,41⟩,⟨38,24⟩,⟨18,2⟩,⟨27,17⟩]
theorem bezout_9_gap : U_9_gap*(poly (gapList i (conjugates 9)))+W_9_gap*((poly (gapList i (conjugates 9))).derivative)=1 := by
  unfold U_9_gap W_9_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_gap : IsCoprime (poly (gapList i (conjugates 9))) ((poly (gapList i (conjugates 9))).derivative) := ⟨U_9_gap,W_9_gap,bezout_9_gap⟩
def U_9_reverse_gap : Polynomial (GP p) := poly [⟨40,6⟩,⟨24,40⟩,⟨32,23⟩]
def W_9_reverse_gap : Polynomial (GP p) := poly [⟨11,31⟩,⟨11,21⟩,⟨35,1⟩,⟨35,5⟩]
theorem bezout_9_reverse_gap : U_9_reverse_gap*(poly (gapList i (conjugates 9)).reverse)+W_9_reverse_gap*((poly (gapList i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_gap W_9_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_gap : IsCoprime (poly (gapList i (conjugates 9)).reverse) ((poly (gapList i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_gap,W_9_reverse_gap,bezout_9_reverse_gap⟩
def U_10_h4 : Polynomial (GP p) := poly [⟨15,27⟩,⟨37,7⟩,⟨28,34⟩]
def W_10_h4 : Polynomial (GP p) := poly [⟨37,29⟩,⟨15,22⟩,⟨27,3⟩,⟨36,13⟩]
theorem bezout_10_h4 : U_10_h4*(poly (h4List i (conjugates 10)))+W_10_h4*((poly (h4List i (conjugates 10))).derivative)=1 := by
  unfold U_10_h4 W_10_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_h4 : IsCoprime (poly (h4List i (conjugates 10))) ((poly (h4List i (conjugates 10))).derivative) := ⟨U_10_h4,W_10_h4,bezout_10_h4⟩
def U_10_reverse_h4 : Polynomial (GP p) := poly [⟨35,18⟩,⟨2,39⟩,⟨4,31⟩]
def W_10_reverse_h4 : Polynomial (GP p) := poly [⟨35,35⟩,⟨19,1⟩,⟨2,29⟩,⟨42,3⟩]
theorem bezout_10_reverse_h4 : U_10_reverse_h4*(poly (h4List i (conjugates 10)).reverse)+W_10_reverse_h4*((poly (h4List i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_h4 W_10_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_h4 : IsCoprime (poly (h4List i (conjugates 10)).reverse) ((poly (h4List i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_h4,W_10_reverse_h4,bezout_10_reverse_h4⟩
def U_10_gap : Polynomial (GP p) := poly [⟨32,1⟩,⟨13,40⟩,⟨28,7⟩]
def W_10_gap : Polynomial (GP p) := poly [⟨38,7⟩,⟨26,25⟩,⟨10,1⟩,⟨36,9⟩]
theorem bezout_10_gap : U_10_gap*(poly (gapList i (conjugates 10)))+W_10_gap*((poly (gapList i (conjugates 10))).derivative)=1 := by
  unfold U_10_gap W_10_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_gap : IsCoprime (poly (gapList i (conjugates 10))) ((poly (gapList i (conjugates 10))).derivative) := ⟨U_10_gap,W_10_gap,bezout_10_gap⟩
def U_10_reverse_gap : Polynomial (GP p) := poly [⟨6,19⟩,⟨19,25⟩,⟨3,33⟩]
def W_10_reverse_gap : Polynomial (GP p) := poly [⟨12,27⟩,⟨21,2⟩,⟨8,6⟩,⟨10,24⟩]
theorem bezout_10_reverse_gap : U_10_reverse_gap*(poly (gapList i (conjugates 10)).reverse)+W_10_reverse_gap*((poly (gapList i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_gap W_10_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_gap : IsCoprime (poly (gapList i (conjugates 10)).reverse) ((poly (gapList i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_gap,W_10_reverse_gap,bezout_10_reverse_gap⟩
def U_11_h4 : Polynomial (GP p) := poly [⟨11,38⟩,⟨10,34⟩,⟨36,23⟩]
def W_11_h4 : Polynomial (GP p) := poly [⟨32,14⟩,⟨39,16⟩,⟨13,1⟩,⟨34,5⟩]
theorem bezout_11_h4 : U_11_h4*(poly (h4List i (conjugates 11)))+W_11_h4*((poly (h4List i (conjugates 11))).derivative)=1 := by
  unfold U_11_h4 W_11_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_h4 : IsCoprime (poly (h4List i (conjugates 11))) ((poly (h4List i (conjugates 11))).derivative) := ⟨U_11_h4,W_11_h4,bezout_11_h4⟩
def U_11_reverse_h4 : Polynomial (GP p) := poly [⟨16,4⟩,⟨18,12⟩,⟨21,36⟩]
def W_11_reverse_h4 : Polynomial (GP p) := poly [⟨21,18⟩,⟨14,22⟩,⟨15,12⟩,⟨27,34⟩]
theorem bezout_11_reverse_h4 : U_11_reverse_h4*(poly (h4List i (conjugates 11)).reverse)+W_11_reverse_h4*((poly (h4List i (conjugates 11)).reverse).derivative)=1 := by
  unfold U_11_reverse_h4 W_11_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_reverse_h4 : IsCoprime (poly (h4List i (conjugates 11)).reverse) ((poly (h4List i (conjugates 11)).reverse).derivative) := ⟨U_11_reverse_h4,W_11_reverse_h4,bezout_11_reverse_h4⟩
def U_11_gap : Polynomial (GP p) := poly [⟨1,15⟩,⟨35,30⟩,⟨10,19⟩]
def W_11_gap : Polynomial (GP p) := poly [⟨25,7⟩,⟨25,31⟩,⟨17,33⟩,⟨19,6⟩]
theorem bezout_11_gap : U_11_gap*(poly (gapList i (conjugates 11)))+W_11_gap*((poly (gapList i (conjugates 11))).derivative)=1 := by
  unfold U_11_gap W_11_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_gap : IsCoprime (poly (gapList i (conjugates 11))) ((poly (gapList i (conjugates 11))).derivative) := ⟨U_11_gap,W_11_gap,bezout_11_gap⟩
def U_11_reverse_gap : Polynomial (GP p) := poly [⟨37,29⟩,⟨7,25⟩,⟨10,22⟩]
def W_11_reverse_gap : Polynomial (GP p) := poly [⟨32,32⟩,⟨22,37⟩,⟨12,6⟩,⟨19,16⟩]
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
end ArithCoh.Parshin.IntrinsicDescent.Local.Row40
