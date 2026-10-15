import RequestProject.Parshin.IntrinsicDescent.LocalCriterion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Local.Row60
open Certificate Model
abbrev p : ℕ := 47
def i : GP p := ⟨0,1⟩
def root : GP p := ⟨27,0⟩
theorem prime : Nat.Prime p := by norm_num [p]
theorem imaginary : i^2= -1 := by decide +kernel
def conjugates : Fin 12 → GP p := ![⟨27,0⟩,⟨13,0⟩,⟨41,17⟩,⟨38,39⟩,⟨41,30⟩,⟨45,12⟩,⟨0,36⟩,⟨19,16⟩,⟨38,8⟩,⟨45,35⟩,⟨19,31⟩,⟨0,11⟩]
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
theorem actual_source : (horner (Deck.Ncoeff.map (coefficient i)) root)^2=(⟨27,0⟩*inverse (⟨4,0⟩:GP p))^2*(horner (Deck.Dcoeff.map (coefficient i)) root) := by decide +kernel
theorem contact_factor : horner (Deck.Vcoeff.map (coefficient i)) root=0 := by decide +kernel
theorem unit_parameter : (287520438581460736395299915235881461:ℕ)%p ≠ 0 ∧ (1310809737530344931547608744418055992:ℕ)%p ≠ 0 ∧ ((1310809737530344931547608744418055992:ℤ)^4-432*(287520438581460736395299915235881461:ℤ)^4)%p ≠ 0 := by decide +kernel
def U_0_branch_derivative : Polynomial (GP p) := poly [⟨34,0⟩,⟨44,12⟩,⟨24,41⟩]
def W_0_branch_derivative : Polynomial (GP p) := poly [⟨32,34⟩,⟨26,0⟩,⟨1,43⟩,⟨41,25⟩]
theorem bezout_0_branch_derivative : U_0_branch_derivative*(poly (branchList i (conjugates 0)))+W_0_branch_derivative*((poly (branchList i (conjugates 0))).derivative)=1 := by
  unfold U_0_branch_derivative W_0_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_derivative : IsCoprime (poly (branchList i (conjugates 0))) ((poly (branchList i (conjugates 0))).derivative) := ⟨U_0_branch_derivative,W_0_branch_derivative,bezout_0_branch_derivative⟩
def U_0_branch_projection : Polynomial (GP p) := poly [⟨29,0⟩,⟨44,12⟩]
def W_0_branch_projection : Polynomial (GP p) := poly [⟨7,0⟩,⟨1,43⟩,⟨13,32⟩,⟨0,4⟩]
theorem bezout_0_branch_projection : U_0_branch_projection*(poly (branchList i (conjugates 0)))+W_0_branch_projection*(poly (h2List i (conjugates 0)))=1 := by
  unfold U_0_branch_projection W_0_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_projection : IsCoprime (poly (branchList i (conjugates 0))) (poly (h2List i (conjugates 0))) := ⟨U_0_branch_projection,W_0_branch_projection,bezout_0_branch_projection⟩
def U_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨30,16⟩,⟨3,35⟩,⟨46,0⟩]
def W_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨0,21⟩,⟨34,15⟩,⟨46,4⟩,⟨12,0⟩]
theorem bezout_0_reverse_branch_derivative : U_0_reverse_branch_derivative*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_derivative*((poly (branchList i (conjugates 0)).reverse).derivative)=1 := by
  unfold U_0_reverse_branch_derivative W_0_reverse_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_derivative : IsCoprime (poly (branchList i (conjugates 0)).reverse) ((poly (branchList i (conjugates 0)).reverse).derivative) := ⟨U_0_reverse_branch_derivative,W_0_reverse_branch_derivative,bezout_0_reverse_branch_derivative⟩
def U_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨13,32⟩,⟨9,11⟩]
def W_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨4,1⟩,⟨0,27⟩,⟨19,7⟩,⟨7,19⟩]
theorem bezout_0_reverse_branch_projection : U_0_reverse_branch_projection*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_projection*(poly (h2List i (conjugates 0)).reverse)=1 := by
  unfold U_0_reverse_branch_projection W_0_reverse_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_projection : IsCoprime (poly (branchList i (conjugates 0)).reverse) (poly (h2List i (conjugates 0)).reverse) := ⟨U_0_reverse_branch_projection,W_0_reverse_branch_projection,bezout_0_reverse_branch_projection⟩
def U_1_h4 : Polynomial (GP p) := poly [⟨3,29⟩,⟨30,18⟩,⟨28,6⟩]
def W_1_h4 : Polynomial (GP p) := poly [⟨1,43⟩,⟨44,18⟩,⟨9,43⟩,⟨40,22⟩]
theorem bezout_1_h4 : U_1_h4*(poly (h4List i (conjugates 1)))+W_1_h4*((poly (h4List i (conjugates 1))).derivative)=1 := by
  unfold U_1_h4 W_1_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_h4 : IsCoprime (poly (h4List i (conjugates 1))) ((poly (h4List i (conjugates 1))).derivative) := ⟨U_1_h4,W_1_h4,bezout_1_h4⟩
def U_1_reverse_h4 : Polynomial (GP p) := poly [⟨15,29⟩,⟨45,24⟩,⟨15,21⟩]
def W_1_reverse_h4 : Polynomial (GP p) := poly [⟨24,23⟩,⟨42,6⟩,⟨23,6⟩,⟨8,30⟩]
theorem bezout_1_reverse_h4 : U_1_reverse_h4*(poly (h4List i (conjugates 1)).reverse)+W_1_reverse_h4*((poly (h4List i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_h4 W_1_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_h4 : IsCoprime (poly (h4List i (conjugates 1)).reverse) ((poly (h4List i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_h4,W_1_reverse_h4,bezout_1_reverse_h4⟩
def U_1_gap : Polynomial (GP p) := poly [⟨0,33⟩,⟨21,4⟩,⟨10,1⟩]
def W_1_gap : Polynomial (GP p) := poly [⟨36,20⟩,⟨0,28⟩,⟨40,30⟩,⟨21,35⟩]
theorem bezout_1_gap : U_1_gap*(poly (gapList i (conjugates 1)))+W_1_gap*((poly (gapList i (conjugates 1))).derivative)=1 := by
  unfold U_1_gap W_1_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_gap : IsCoprime (poly (gapList i (conjugates 1))) ((poly (gapList i (conjugates 1))).derivative) := ⟨U_1_gap,W_1_gap,bezout_1_gap⟩
def U_1_reverse_gap : Polynomial (GP p) := poly [⟨40,10⟩,⟨17,11⟩,⟨11,11⟩]
def W_1_reverse_gap : Polynomial (GP p) := poly [⟨29,44⟩,⟨14,27⟩,⟨10,12⟩,⟨9,9⟩]
theorem bezout_1_reverse_gap : U_1_reverse_gap*(poly (gapList i (conjugates 1)).reverse)+W_1_reverse_gap*((poly (gapList i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_gap W_1_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_gap : IsCoprime (poly (gapList i (conjugates 1)).reverse) ((poly (gapList i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_gap,W_1_reverse_gap,bezout_1_reverse_gap⟩
def U_2_h4 : Polynomial (GP p) := poly [⟨41,18⟩,⟨15,7⟩,⟨0,26⟩]
def W_2_h4 : Polynomial (GP p) := poly [⟨45,23⟩,⟨17,9⟩,⟨29,30⟩,⟨0,17⟩]
theorem bezout_2_h4 : U_2_h4*(poly (h4List i (conjugates 2)))+W_2_h4*((poly (h4List i (conjugates 2))).derivative)=1 := by
  unfold U_2_h4 W_2_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_h4 : IsCoprime (poly (h4List i (conjugates 2))) ((poly (h4List i (conjugates 2))).derivative) := ⟨U_2_h4,W_2_h4,bezout_2_h4⟩
def U_2_reverse_h4 : Polynomial (GP p) := poly [⟨44,23⟩,⟨44,43⟩,⟨35,30⟩]
def W_2_reverse_h4 : Polynomial (GP p) := poly [⟨3,43⟩,⟨36,27⟩,⟨1,31⟩,⟨3,16⟩]
theorem bezout_2_reverse_h4 : U_2_reverse_h4*(poly (h4List i (conjugates 2)).reverse)+W_2_reverse_h4*((poly (h4List i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_h4 W_2_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_h4 : IsCoprime (poly (h4List i (conjugates 2)).reverse) ((poly (h4List i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_h4,W_2_reverse_h4,bezout_2_reverse_h4⟩
def U_2_gap : Polynomial (GP p) := poly [⟨20,11⟩,⟨15,21⟩,⟨21,10⟩]
def W_2_gap : Polynomial (GP p) := poly [⟨29,18⟩,⟨7,25⟩,⟨42,40⟩,⟨30,21⟩]
theorem bezout_2_gap : U_2_gap*(poly (gapList i (conjugates 2)))+W_2_gap*((poly (gapList i (conjugates 2))).derivative)=1 := by
  unfold U_2_gap W_2_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_gap : IsCoprime (poly (gapList i (conjugates 2))) ((poly (gapList i (conjugates 2))).derivative) := ⟨U_2_gap,W_2_gap,bezout_2_gap⟩
def U_2_reverse_gap : Polynomial (GP p) := poly [⟨9,31⟩,⟨21,0⟩,⟨27,42⟩]
def W_2_reverse_gap : Polynomial (GP p) := poly [⟨17,39⟩,⟨29,32⟩,⟨40,0⟩,⟨5,13⟩]
theorem bezout_2_reverse_gap : U_2_reverse_gap*(poly (gapList i (conjugates 2)).reverse)+W_2_reverse_gap*((poly (gapList i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_gap W_2_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_gap : IsCoprime (poly (gapList i (conjugates 2)).reverse) ((poly (gapList i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_gap,W_2_reverse_gap,bezout_2_reverse_gap⟩
def U_3_h4 : Polynomial (GP p) := poly [⟨14,14⟩,⟨30,1⟩,⟨40,34⟩]
def W_3_h4 : Polynomial (GP p) := poly [⟨22,2⟩,⟨34,8⟩,⟨21,46⟩,⟨37,15⟩]
theorem bezout_3_h4 : U_3_h4*(poly (h4List i (conjugates 3)))+W_3_h4*((poly (h4List i (conjugates 3))).derivative)=1 := by
  unfold U_3_h4 W_3_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_h4 : IsCoprime (poly (h4List i (conjugates 3))) ((poly (h4List i (conjugates 3))).derivative) := ⟨U_3_h4,W_3_h4,bezout_3_h4⟩
def U_3_reverse_h4 : Polynomial (GP p) := poly [⟨8,38⟩,⟨20,25⟩,⟨12,21⟩]
def W_3_reverse_h4 : Polynomial (GP p) := poly [⟨36,9⟩,⟨0,7⟩,⟨41,35⟩,⟨44,30⟩]
theorem bezout_3_reverse_h4 : U_3_reverse_h4*(poly (h4List i (conjugates 3)).reverse)+W_3_reverse_h4*((poly (h4List i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_h4 W_3_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_h4 : IsCoprime (poly (h4List i (conjugates 3)).reverse) ((poly (h4List i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_h4,W_3_reverse_h4,bezout_3_reverse_h4⟩
def U_3_gap : Polynomial (GP p) := poly [⟨6,13⟩,⟨17,30⟩,⟨1,33⟩]
def W_3_gap : Polynomial (GP p) := poly [⟨12,21⟩,⟨35,21⟩,⟨10,37⟩,⟨35,27⟩]
theorem bezout_3_gap : U_3_gap*(poly (gapList i (conjugates 3)))+W_3_gap*((poly (gapList i (conjugates 3))).derivative)=1 := by
  unfold U_3_gap W_3_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_gap : IsCoprime (poly (gapList i (conjugates 3))) ((poly (gapList i (conjugates 3))).derivative) := ⟨U_3_gap,W_3_gap,bezout_3_gap⟩
def U_3_reverse_gap : Polynomial (GP p) := poly [⟨13,6⟩,⟨30,17⟩,⟨33,1⟩]
def W_3_reverse_gap : Polynomial (GP p) := poly [⟨21,12⟩,⟨21,35⟩,⟨37,10⟩,⟨27,35⟩]
theorem bezout_3_reverse_gap : U_3_reverse_gap*(poly (gapList i (conjugates 3)).reverse)+W_3_reverse_gap*((poly (gapList i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_gap W_3_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_gap : IsCoprime (poly (gapList i (conjugates 3)).reverse) ((poly (gapList i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_gap,W_3_reverse_gap,bezout_3_reverse_gap⟩
def U_4_h4 : Polynomial (GP p) := poly [⟨19,44⟩,⟨32,6⟩,⟨46,41⟩]
def W_4_h4 : Polynomial (GP p) := poly [⟨39,2⟩,⟨14,42⟩,⟨43,46⟩,⟨12,25⟩]
theorem bezout_4_h4 : U_4_h4*(poly (h4List i (conjugates 4)))+W_4_h4*((poly (h4List i (conjugates 4))).derivative)=1 := by
  unfold U_4_h4 W_4_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_h4 : IsCoprime (poly (h4List i (conjugates 4))) ((poly (h4List i (conjugates 4))).derivative) := ⟨U_4_h4,W_4_h4,bezout_4_h4⟩
def U_4_reverse_h4 : Polynomial (GP p) := poly [⟨27,0⟩,⟨39,41⟩,⟨29,45⟩]
def W_4_reverse_h4 : Polynomial (GP p) := poly [⟨45,14⟩,⟨15,34⟩,⟨15,2⟩,⟨28,24⟩]
theorem bezout_4_reverse_h4 : U_4_reverse_h4*(poly (h4List i (conjugates 4)).reverse)+W_4_reverse_h4*((poly (h4List i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_h4 W_4_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_h4 : IsCoprime (poly (h4List i (conjugates 4)).reverse) ((poly (h4List i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_h4,W_4_reverse_h4,bezout_4_reverse_h4⟩
def U_4_gap : Polynomial (GP p) := poly [⟨41,19⟩,⟨10,37⟩,⟨13,41⟩]
def W_4_gap : Polynomial (GP p) := poly [⟨41,36⟩,⟨12,9⟩,⟨28,19⟩,⟨32,25⟩]
theorem bezout_4_gap : U_4_gap*(poly (gapList i (conjugates 4)))+W_4_gap*((poly (gapList i (conjugates 4))).derivative)=1 := by
  unfold U_4_gap W_4_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_gap : IsCoprime (poly (gapList i (conjugates 4))) ((poly (gapList i (conjugates 4))).derivative) := ⟨U_4_gap,W_4_gap,bezout_4_gap⟩
def U_4_reverse_gap : Polynomial (GP p) := poly [⟨11,30⟩,⟨24,3⟩,⟨3,30⟩]
def W_4_reverse_gap : Polynomial (GP p) := poly [⟨3,0⟩,⟨25,34⟩,⟨39,46⟩,⟨11,16⟩]
theorem bezout_4_reverse_gap : U_4_reverse_gap*(poly (gapList i (conjugates 4)).reverse)+W_4_reverse_gap*((poly (gapList i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_gap W_4_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_gap : IsCoprime (poly (gapList i (conjugates 4)).reverse) ((poly (gapList i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_gap,W_4_reverse_gap,bezout_4_reverse_gap⟩
def U_5_h4 : Polynomial (GP p) := poly [⟨46,43⟩,⟨19,15⟩,⟨27,25⟩]
def W_5_h4 : Polynomial (GP p) := poly [⟨12,24⟩,⟨18,41⟩,⟨1,27⟩,⟨5,29⟩]
theorem bezout_5_h4 : U_5_h4*(poly (h4List i (conjugates 5)))+W_5_h4*((poly (h4List i (conjugates 5))).derivative)=1 := by
  unfold U_5_h4 W_5_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_h4 : IsCoprime (poly (h4List i (conjugates 5))) ((poly (h4List i (conjugates 5))).derivative) := ⟨U_5_h4,W_5_h4,bezout_5_h4⟩
def U_5_reverse_h4 : Polynomial (GP p) := poly [⟨37,17⟩,⟨10,22⟩,⟨8,14⟩]
def W_5_reverse_h4 : Polynomial (GP p) := poly [⟨0,11⟩,⟨32,43⟩,⟨14,9⟩,⟨45,20⟩]
theorem bezout_5_reverse_h4 : U_5_reverse_h4*(poly (h4List i (conjugates 5)).reverse)+W_5_reverse_h4*((poly (h4List i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_h4 W_5_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_h4 : IsCoprime (poly (h4List i (conjugates 5)).reverse) ((poly (h4List i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_h4,W_5_reverse_h4,bezout_5_reverse_h4⟩
def U_5_gap : Polynomial (GP p) := poly [⟨39,17⟩,⟨15,27⟩,⟨2,19⟩]
def W_5_gap : Polynomial (GP p) := poly [⟨15,38⟩,⟨16,13⟩,⟨42,38⟩,⟨23,7⟩]
theorem bezout_5_gap : U_5_gap*(poly (gapList i (conjugates 5)))+W_5_gap*((poly (gapList i (conjugates 5))).derivative)=1 := by
  unfold U_5_gap W_5_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_gap : IsCoprime (poly (gapList i (conjugates 5))) ((poly (gapList i (conjugates 5))).derivative) := ⟨U_5_gap,W_5_gap,bezout_5_gap⟩
def U_5_reverse_gap : Polynomial (GP p) := poly [⟨29,31⟩,⟨33,38⟩,⟨33,14⟩]
def W_5_reverse_gap : Polynomial (GP p) := poly [⟨14,37⟩,⟨36,32⟩,⟨36,3⟩,⟨27,20⟩]
theorem bezout_5_reverse_gap : U_5_reverse_gap*(poly (gapList i (conjugates 5)).reverse)+W_5_reverse_gap*((poly (gapList i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_gap W_5_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_gap : IsCoprime (poly (gapList i (conjugates 5)).reverse) ((poly (gapList i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_gap,W_5_reverse_gap,bezout_5_reverse_gap⟩
def U_6_h4 : Polynomial (GP p) := poly [⟨1,17⟩,⟨36,33⟩,⟨36,24⟩]
def W_6_h4 : Polynomial (GP p) := poly [⟨29,44⟩,⟨17,2⟩,⟨30,11⟩,⟨38,41⟩]
theorem bezout_6_h4 : U_6_h4*(poly (h4List i (conjugates 6)))+W_6_h4*((poly (h4List i (conjugates 6))).derivative)=1 := by
  unfold U_6_h4 W_6_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_h4 : IsCoprime (poly (h4List i (conjugates 6))) ((poly (h4List i (conjugates 6))).derivative) := ⟨U_6_h4,W_6_h4,bezout_6_h4⟩
def U_6_reverse_h4 : Polynomial (GP p) := poly [⟨11,0⟩,⟨33,16⟩,⟨21,42⟩]
def W_6_reverse_h4 : Polynomial (GP p) := poly [⟨4,24⟩,⟨42,7⟩,⟨46,30⟩,⟨30,13⟩]
theorem bezout_6_reverse_h4 : U_6_reverse_h4*(poly (h4List i (conjugates 6)).reverse)+W_6_reverse_h4*((poly (h4List i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_h4 W_6_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_h4 : IsCoprime (poly (h4List i (conjugates 6)).reverse) ((poly (h4List i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_h4,W_6_reverse_h4,bezout_6_reverse_h4⟩
def U_6_gap : Polynomial (GP p) := poly [⟨36,17⟩,⟨4,44⟩,⟨14,14⟩]
def W_6_gap : Polynomial (GP p) := poly [⟨45,0⟩,⟨22,13⟩,⟨30,1⟩,⟨20,20⟩]
theorem bezout_6_gap : U_6_gap*(poly (gapList i (conjugates 6)))+W_6_gap*((poly (gapList i (conjugates 6))).derivative)=1 := by
  unfold U_6_gap W_6_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_gap : IsCoprime (poly (gapList i (conjugates 6))) ((poly (gapList i (conjugates 6))).derivative) := ⟨U_6_gap,W_6_gap,bezout_6_gap⟩
def U_6_reverse_gap : Polynomial (GP p) := poly [⟨24,44⟩,⟨12,21⟩,⟨13,41⟩]
def W_6_reverse_gap : Polynomial (GP p) := poly [⟨46,11⟩,⟨46,6⟩,⟨43,40⟩,⟨32,25⟩]
theorem bezout_6_reverse_gap : U_6_reverse_gap*(poly (gapList i (conjugates 6)).reverse)+W_6_reverse_gap*((poly (gapList i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_gap W_6_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_gap : IsCoprime (poly (gapList i (conjugates 6)).reverse) ((poly (gapList i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_gap,W_6_reverse_gap,bezout_6_reverse_gap⟩
def U_7_h4 : Polynomial (GP p) := poly [⟨7,41⟩,⟨19,1⟩,⟨38,28⟩]
def W_7_h4 : Polynomial (GP p) := poly [⟨20,30⟩,⟨22,1⟩,⟨37,38⟩,⟨14,40⟩]
theorem bezout_7_h4 : U_7_h4*(poly (h4List i (conjugates 7)))+W_7_h4*((poly (h4List i (conjugates 7))).derivative)=1 := by
  unfold U_7_h4 W_7_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_h4 : IsCoprime (poly (h4List i (conjugates 7))) ((poly (h4List i (conjugates 7))).derivative) := ⟨U_7_h4,W_7_h4,bezout_7_h4⟩
def U_7_reverse_h4 : Polynomial (GP p) := poly [⟨38,20⟩,⟨38,42⟩,⟨3,5⟩]
def W_7_reverse_h4 : Polynomial (GP p) := poly [⟨42,19⟩,⟨4,9⟩,⟨38,10⟩,⟨11,34⟩]
theorem bezout_7_reverse_h4 : U_7_reverse_h4*(poly (h4List i (conjugates 7)).reverse)+W_7_reverse_h4*((poly (h4List i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_h4 W_7_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_h4 : IsCoprime (poly (h4List i (conjugates 7)).reverse) ((poly (h4List i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_h4,W_7_reverse_h4,bezout_7_reverse_h4⟩
def U_7_gap : Polynomial (GP p) := poly [⟨29,37⟩,⟨19,5⟩,⟨13,37⟩]
def W_7_gap : Polynomial (GP p) := poly [⟨37,17⟩,⟨36,20⟩,⟨25,14⟩,⟨32,26⟩]
theorem bezout_7_gap : U_7_gap*(poly (gapList i (conjugates 7)))+W_7_gap*((poly (gapList i (conjugates 7))).derivative)=1 := by
  unfold U_7_gap W_7_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_gap : IsCoprime (poly (gapList i (conjugates 7))) ((poly (gapList i (conjugates 7))).derivative) := ⟨U_7_gap,W_7_gap,bezout_7_gap⟩
def U_7_reverse_gap : Polynomial (GP p) := poly [⟨6,36⟩,⟨40,36⟩,⟨17,7⟩]
def W_7_reverse_gap : Polynomial (GP p) := poly [⟨38,26⟩,⟨35,22⟩,⟨18,35⟩,⟨31,10⟩]
theorem bezout_7_reverse_gap : U_7_reverse_gap*(poly (gapList i (conjugates 7)).reverse)+W_7_reverse_gap*((poly (gapList i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_gap W_7_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_gap : IsCoprime (poly (gapList i (conjugates 7)).reverse) ((poly (gapList i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_gap,W_7_reverse_gap,bezout_7_reverse_gap⟩
def U_8_h4 : Polynomial (GP p) := poly [⟨14,33⟩,⟨9,31⟩,⟨11,12⟩]
def W_8_h4 : Polynomial (GP p) := poly [⟨23,37⟩,⟨34,39⟩,⟨40,39⟩,⟨9,44⟩]
theorem bezout_8_h4 : U_8_h4*(poly (h4List i (conjugates 8)))+W_8_h4*((poly (h4List i (conjugates 8))).derivative)=1 := by
  unfold U_8_h4 W_8_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_h4 : IsCoprime (poly (h4List i (conjugates 8))) ((poly (h4List i (conjugates 8))).derivative) := ⟨U_8_h4,W_8_h4,bezout_8_h4⟩
def U_8_reverse_h4 : Polynomial (GP p) := poly [⟨3,18⟩,⟨1,32⟩,⟨12,26⟩]
def W_8_reverse_h4 : Polynomial (GP p) := poly [⟨11,9⟩,⟨5,27⟩,⟨22,42⟩,⟨44,17⟩]
theorem bezout_8_reverse_h4 : U_8_reverse_h4*(poly (h4List i (conjugates 8)).reverse)+W_8_reverse_h4*((poly (h4List i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_h4 W_8_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_h4 : IsCoprime (poly (h4List i (conjugates 8)).reverse) ((poly (h4List i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_h4,W_8_reverse_h4,bezout_8_reverse_h4⟩
def U_8_gap : Polynomial (GP p) := poly [⟨6,34⟩,⟨40,24⟩,⟨13,34⟩]
def W_8_gap : Polynomial (GP p) := poly [⟨38,38⟩,⟨35,26⟩,⟨18,39⟩,⟨32,15⟩]
theorem bezout_8_gap : U_8_gap*(poly (gapList i (conjugates 8)))+W_8_gap*((poly (gapList i (conjugates 8))).derivative)=1 := by
  unfold U_8_gap W_8_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_gap : IsCoprime (poly (gapList i (conjugates 8))) ((poly (gapList i (conjugates 8))).derivative) := ⟨U_8_gap,W_8_gap,bezout_8_gap⟩
def U_8_reverse_gap : Polynomial (GP p) := poly [⟨28,19⟩,⟨7,23⟩,⟨33,46⟩]
def W_8_reverse_gap : Polynomial (GP p) := poly [⟨26,12⟩,⟨38,9⟩,⟨29,8⟩,⟨27,12⟩]
theorem bezout_8_reverse_gap : U_8_reverse_gap*(poly (gapList i (conjugates 8)).reverse)+W_8_reverse_gap*((poly (gapList i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_gap W_8_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_gap : IsCoprime (poly (gapList i (conjugates 8)).reverse) ((poly (gapList i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_gap,W_8_reverse_gap,bezout_8_reverse_gap⟩
def U_9_h4 : Polynomial (GP p) := poly [⟨14,13⟩,⟨45,32⟩,⟨21,14⟩]
def W_9_h4 : Polynomial (GP p) := poly [⟨30,6⟩,⟨1,15⟩,⟨15,4⟩,⟨30,20⟩]
theorem bezout_9_h4 : U_9_h4*(poly (h4List i (conjugates 9)))+W_9_h4*((poly (h4List i (conjugates 9))).derivative)=1 := by
  unfold U_9_h4 W_9_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_h4 : IsCoprime (poly (h4List i (conjugates 9))) ((poly (h4List i (conjugates 9))).derivative) := ⟨U_9_h4,W_9_h4,bezout_9_h4⟩
def U_9_reverse_h4 : Polynomial (GP p) := poly [⟨44,8⟩,⟨30,13⟩,⟨5,35⟩]
def W_9_reverse_h4 : Polynomial (GP p) := poly [⟨45,45⟩,⟨18,39⟩,⟨41,25⟩,⟨34,3⟩]
theorem bezout_9_reverse_h4 : U_9_reverse_h4*(poly (h4List i (conjugates 9)).reverse)+W_9_reverse_h4*((poly (h4List i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_h4 W_9_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_h4 : IsCoprime (poly (h4List i (conjugates 9)).reverse) ((poly (h4List i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_h4,W_9_reverse_h4,bezout_9_reverse_h4⟩
def U_9_gap : Polynomial (GP p) := poly [⟨35,25⟩,⟨35,20⟩,⟨46,4⟩]
def W_9_gap : Polynomial (GP p) := poly [⟨7,30⟩,⟨24,44⟩,⟨4,9⟩,⟨12,46⟩]
theorem bezout_9_gap : U_9_gap*(poly (gapList i (conjugates 9)))+W_9_gap*((poly (gapList i (conjugates 9))).derivative)=1 := by
  unfold U_9_gap W_9_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_gap : IsCoprime (poly (gapList i (conjugates 9))) ((poly (gapList i (conjugates 9))).derivative) := ⟨U_9_gap,W_9_gap,bezout_9_gap⟩
def U_9_reverse_gap : Polynomial (GP p) := poly [⟨23,15⟩,⟨7,17⟩,⟨35,0⟩]
def W_9_reverse_gap : Polynomial (GP p) := poly [⟨0,40⟩,⟨1,17⟩,⟨29,10⟩,⟨3,0⟩]
theorem bezout_9_reverse_gap : U_9_reverse_gap*(poly (gapList i (conjugates 9)).reverse)+W_9_reverse_gap*((poly (gapList i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_gap W_9_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_gap : IsCoprime (poly (gapList i (conjugates 9)).reverse) ((poly (gapList i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_gap,W_9_reverse_gap,bezout_9_reverse_gap⟩
def U_10_h4 : Polynomial (GP p) := poly [⟨30,12⟩,⟨35,30⟩,⟨3,20⟩]
def W_10_h4 : Polynomial (GP p) := poly [⟨42,43⟩,⟨42,31⟩,⟨20,34⟩,⟨11,42⟩]
theorem bezout_10_h4 : U_10_h4*(poly (h4List i (conjugates 10)))+W_10_h4*((poly (h4List i (conjugates 10))).derivative)=1 := by
  unfold U_10_h4 W_10_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_h4 : IsCoprime (poly (h4List i (conjugates 10))) ((poly (h4List i (conjugates 10))).derivative) := ⟨U_10_h4,W_10_h4,bezout_10_h4⟩
def U_10_reverse_h4 : Polynomial (GP p) := poly [⟨20,17⟩,⟨32,11⟩,⟨7,23⟩]
def W_10_reverse_h4 : Polynomial (GP p) := poly [⟨9,6⟩,⟨13,41⟩,⟨2,32⟩,⟨10,6⟩]
theorem bezout_10_reverse_h4 : U_10_reverse_h4*(poly (h4List i (conjugates 10)).reverse)+W_10_reverse_h4*((poly (h4List i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_h4 W_10_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_h4 : IsCoprime (poly (h4List i (conjugates 10)).reverse) ((poly (h4List i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_h4,W_10_reverse_h4,bezout_10_reverse_h4⟩
def U_10_gap : Polynomial (GP p) := poly [⟨15,23⟩,⟨33,42⟩,⟨6,21⟩]
def W_10_gap : Polynomial (GP p) := poly [⟨7,13⟩,⟨17,1⟩,⟨36,33⟩,⟨22,30⟩]
theorem bezout_10_gap : U_10_gap*(poly (gapList i (conjugates 10)))+W_10_gap*((poly (gapList i (conjugates 10))).derivative)=1 := by
  unfold U_10_gap W_10_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_gap : IsCoprime (poly (gapList i (conjugates 10))) ((poly (gapList i (conjugates 10))).derivative) := ⟨U_10_gap,W_10_gap,bezout_10_gap⟩
def U_10_reverse_gap : Polynomial (GP p) := poly [⟨7,45⟩,⟨17,37⟩,⟨40,25⟩]
def W_10_reverse_gap : Polynomial (GP p) := poly [⟨36,2⟩,⟨33,4⟩,⟨10,19⟩,⟨37,29⟩]
theorem bezout_10_reverse_gap : U_10_reverse_gap*(poly (gapList i (conjugates 10)).reverse)+W_10_reverse_gap*((poly (gapList i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_gap W_10_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_gap : IsCoprime (poly (gapList i (conjugates 10)).reverse) ((poly (gapList i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_gap,W_10_reverse_gap,bezout_10_reverse_gap⟩
def U_11_h4 : Polynomial (GP p) := poly [⟨25,6⟩,⟨28,30⟩,⟨5,4⟩]
def W_11_h4 : Polynomial (GP p) := poly [⟨11,32⟩,⟨44,1⟩,⟨45,12⟩,⟨34,46⟩]
theorem bezout_11_h4 : U_11_h4*(poly (h4List i (conjugates 11)))+W_11_h4*((poly (h4List i (conjugates 11))).derivative)=1 := by
  unfold U_11_h4 W_11_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_h4 : IsCoprime (poly (h4List i (conjugates 11))) ((poly (h4List i (conjugates 11))).derivative) := ⟨U_11_h4,W_11_h4,bezout_11_h4⟩
def U_11_reverse_h4 : Polynomial (GP p) := poly [⟨38,8⟩,⟨43,37⟩,⟨45,38⟩]
def W_11_reverse_h4 : Polynomial (GP p) := poly [⟨7,38⟩,⟨22,32⟩,⟨42,30⟩,⟨24,14⟩]
theorem bezout_11_reverse_h4 : U_11_reverse_h4*(poly (h4List i (conjugates 11)).reverse)+W_11_reverse_h4*((poly (h4List i (conjugates 11)).reverse).derivative)=1 := by
  unfold U_11_reverse_h4 W_11_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_reverse_h4 : IsCoprime (poly (h4List i (conjugates 11)).reverse) ((poly (h4List i (conjugates 11)).reverse).derivative) := ⟨U_11_reverse_h4,W_11_reverse_h4,bezout_11_reverse_h4⟩
def U_11_gap : Polynomial (GP p) := poly [⟨5,41⟩,⟨0,22⟩,⟨28,18⟩]
def W_11_gap : Polynomial (GP p) := poly [⟨26,28⟩,⟨37,12⟩,⟨0,24⟩,⟨40,19⟩]
theorem bezout_11_gap : U_11_gap*(poly (gapList i (conjugates 11)))+W_11_gap*((poly (gapList i (conjugates 11))).derivative)=1 := by
  unfold U_11_gap W_11_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_gap : IsCoprime (poly (gapList i (conjugates 11))) ((poly (gapList i (conjugates 11))).derivative) := ⟨U_11_gap,W_11_gap,bezout_11_gap⟩
def U_11_reverse_gap : Polynomial (GP p) := poly [⟨26,41⟩,⟨22,38⟩,⟨9,14⟩]
def W_11_reverse_gap : Polynomial (GP p) := poly [⟨44,42⟩,⟨42,12⟩,⟨24,3⟩,⟨33,20⟩]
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
end ArithCoh.Parshin.IntrinsicDescent.Local.Row60
