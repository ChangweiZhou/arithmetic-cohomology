import RequestProject.Parshin.IntrinsicDescent.LocalCriterion
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace ArithCoh.Parshin.IntrinsicDescent.Local.Row9
open Certificate Model
abbrev p : ℕ := 71
def i : GP p := ⟨0,1⟩
def root : GP p := ⟨53,0⟩
theorem prime : Nat.Prime p := by norm_num [p]
theorem imaginary : i^2= -1 := by decide +kernel
def conjugates : Fin 12 → GP p := ![⟨53,0⟩,⟨33,0⟩,⟨12,15⟩,⟨35,47⟩,⟨12,56⟩,⟨18,6⟩,⟨19,33⟩,⟨61,36⟩,⟨35,24⟩,⟨18,65⟩,⟨61,35⟩,⟨19,38⟩]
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
theorem actual_source : (horner (Deck.Ncoeff.map (coefficient i)) root)^2=(⟨51,0⟩*inverse (⟨61,0⟩:GP p))^2*(horner (Deck.Dcoeff.map (coefficient i)) root) := by decide +kernel
theorem contact_factor : horner (Deck.Vcoeff.map (coefficient i)) root=0 := by decide +kernel
theorem unit_parameter : (57571:ℕ)%p ≠ 0 ∧ (262467:ℕ)%p ≠ 0 ∧ ((262467:ℤ)^4-432*(57571:ℤ)^4)%p ≠ 0 := by decide +kernel
def U_0_branch_derivative : Polynomial (GP p) := poly [⟨0,0⟩,⟨0,60⟩]
def W_0_branch_derivative : Polynomial (GP p) := poly [⟨0,37⟩,⟨0,0⟩,⟨0,51⟩]
theorem bezout_0_branch_derivative : U_0_branch_derivative*(poly (branchList i (conjugates 0)))+W_0_branch_derivative*((poly (branchList i (conjugates 0))).derivative)=1 := by
  unfold U_0_branch_derivative W_0_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_derivative : IsCoprime (poly (branchList i (conjugates 0))) ((poly (branchList i (conjugates 0))).derivative) := ⟨U_0_branch_derivative,W_0_branch_derivative,bezout_0_branch_derivative⟩
def U_0_branch_projection : Polynomial (GP p) := poly [⟨37,0⟩,⟨0,51⟩]
def W_0_branch_projection : Polynomial (GP p) := poly [⟨37,0⟩,⟨0,21⟩,⟨49,0⟩]
theorem bezout_0_branch_projection : U_0_branch_projection*(poly (branchList i (conjugates 0)))+W_0_branch_projection*(poly (h2List i (conjugates 0)))=1 := by
  unfold U_0_branch_projection W_0_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_branch_projection : IsCoprime (poly (branchList i (conjugates 0))) (poly (h2List i (conjugates 0))) := ⟨U_0_branch_projection,W_0_branch_projection,bezout_0_branch_projection⟩
def U_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨0,0⟩,⟨0,11⟩]
def W_0_reverse_branch_derivative : Polynomial (GP p) := poly [⟨0,34⟩,⟨0,0⟩,⟨0,20⟩]
theorem bezout_0_reverse_branch_derivative : U_0_reverse_branch_derivative*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_derivative*((poly (branchList i (conjugates 0)).reverse).derivative)=1 := by
  unfold U_0_reverse_branch_derivative W_0_reverse_branch_derivative
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_derivative : IsCoprime (poly (branchList i (conjugates 0)).reverse) ((poly (branchList i (conjugates 0)).reverse).derivative) := ⟨U_0_reverse_branch_derivative,W_0_reverse_branch_derivative,bezout_0_reverse_branch_derivative⟩
def U_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨64,0⟩,⟨0,47⟩]
def W_0_reverse_branch_projection : Polynomial (GP p) := poly [⟨62,0⟩,⟨0,21⟩,⟨24,0⟩]
theorem bezout_0_reverse_branch_projection : U_0_reverse_branch_projection*(poly (branchList i (conjugates 0)).reverse)+W_0_reverse_branch_projection*(poly (h2List i (conjugates 0)).reverse)=1 := by
  unfold U_0_reverse_branch_projection W_0_reverse_branch_projection
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_0_reverse_branch_projection : IsCoprime (poly (branchList i (conjugates 0)).reverse) (poly (h2List i (conjugates 0)).reverse) := ⟨U_0_reverse_branch_projection,W_0_reverse_branch_projection,bezout_0_reverse_branch_projection⟩
def U_1_h4 : Polynomial (GP p) := poly [⟨49,49⟩,⟨15,21⟩,⟨54,27⟩]
def W_1_h4 : Polynomial (GP p) := poly [⟨15,31⟩,⟨66,66⟩,⟨20,28⟩,⟨22,11⟩]
theorem bezout_1_h4 : U_1_h4*(poly (h4List i (conjugates 1)))+W_1_h4*((poly (h4List i (conjugates 1))).derivative)=1 := by
  unfold U_1_h4 W_1_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_h4 : IsCoprime (poly (h4List i (conjugates 1))) ((poly (h4List i (conjugates 1))).derivative) := ⟨U_1_h4,W_1_h4,bezout_1_h4⟩
def U_1_reverse_h4 : Polynomial (GP p) := poly [⟨14,27⟩,⟨13,41⟩,⟨13,35⟩]
def W_1_reverse_h4 : Polynomial (GP p) := poly [⟨37,42⟩,⟨41,3⟩,⟨44,35⟩,⟨50,9⟩]
theorem bezout_1_reverse_h4 : U_1_reverse_h4*(poly (h4List i (conjugates 1)).reverse)+W_1_reverse_h4*((poly (h4List i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_h4 W_1_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_h4 : IsCoprime (poly (h4List i (conjugates 1)).reverse) ((poly (h4List i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_h4,W_1_reverse_h4,bezout_1_reverse_h4⟩
def U_1_gap : Polynomial (GP p) := poly [⟨31,55⟩,⟨42,61⟩,⟨53,24⟩]
def W_1_gap : Polynomial (GP p) := poly [⟨13,45⟩,⟨39,44⟩,⟨57,27⟩,⟨40,65⟩]
theorem bezout_1_gap : U_1_gap*(poly (gapList i (conjugates 1)))+W_1_gap*((poly (gapList i (conjugates 1))).derivative)=1 := by
  unfold U_1_gap W_1_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_gap : IsCoprime (poly (gapList i (conjugates 1))) ((poly (gapList i (conjugates 1))).derivative) := ⟨U_1_gap,W_1_gap,bezout_1_gap⟩
def U_1_reverse_gap : Polynomial (GP p) := poly [⟨6,20⟩,⟨25,23⟩,⟨6,15⟩]
def W_1_reverse_gap : Polynomial (GP p) := poly [⟨48,23⟩,⟨19,16⟩,⟨39,16⟩,⟨34,14⟩]
theorem bezout_1_reverse_gap : U_1_reverse_gap*(poly (gapList i (conjugates 1)).reverse)+W_1_reverse_gap*((poly (gapList i (conjugates 1)).reverse).derivative)=1 := by
  unfold U_1_reverse_gap W_1_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_1_reverse_gap : IsCoprime (poly (gapList i (conjugates 1)).reverse) ((poly (gapList i (conjugates 1)).reverse).derivative) := ⟨U_1_reverse_gap,W_1_reverse_gap,bezout_1_reverse_gap⟩
def U_2_h4 : Polynomial (GP p) := poly [⟨52,68⟩,⟨10,22⟩,⟨23,26⟩]
def W_2_h4 : Polynomial (GP p) := poly [⟨25,51⟩,⟨66,60⟩,⟨63,54⟩,⟨12,29⟩]
theorem bezout_2_h4 : U_2_h4*(poly (h4List i (conjugates 2)))+W_2_h4*((poly (h4List i (conjugates 2))).derivative)=1 := by
  unfold U_2_h4 W_2_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_h4 : IsCoprime (poly (h4List i (conjugates 2))) ((poly (h4List i (conjugates 2))).derivative) := ⟨U_2_h4,W_2_h4,bezout_2_h4⟩
def U_2_reverse_h4 : Polynomial (GP p) := poly [⟨51,11⟩,⟨14,47⟩,⟨70,27⟩]
def W_2_reverse_h4 : Polynomial (GP p) := poly [⟨24,1⟩,⟨14,18⟩,⟨29,26⟩,⟨18,11⟩]
theorem bezout_2_reverse_h4 : U_2_reverse_h4*(poly (h4List i (conjugates 2)).reverse)+W_2_reverse_h4*((poly (h4List i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_h4 W_2_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_h4 : IsCoprime (poly (h4List i (conjugates 2)).reverse) ((poly (h4List i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_h4,W_2_reverse_h4,bezout_2_reverse_h4⟩
def U_2_gap : Polynomial (GP p) := poly [⟨50,12⟩,⟨56,67⟩,⟨66,70⟩]
def W_2_gap : Polynomial (GP p) := poly [⟨69,13⟩,⟨40,38⟩,⟨5,25⟩,⟨19,18⟩]
theorem bezout_2_gap : U_2_gap*(poly (gapList i (conjugates 2)))+W_2_gap*((poly (gapList i (conjugates 2))).derivative)=1 := by
  unfold U_2_gap W_2_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_gap : IsCoprime (poly (gapList i (conjugates 2))) ((poly (gapList i (conjugates 2))).derivative) := ⟨U_2_gap,W_2_gap,bezout_2_gap⟩
def U_2_reverse_gap : Polynomial (GP p) := poly [⟨23,38⟩,⟨32,61⟩,⟨3,66⟩]
def W_2_reverse_gap : Polynomial (GP p) := poly [⟨62,1⟩,⟨61,2⟩,⟨13,27⟩,⟨17,19⟩]
theorem bezout_2_reverse_gap : U_2_reverse_gap*(poly (gapList i (conjugates 2)).reverse)+W_2_reverse_gap*((poly (gapList i (conjugates 2)).reverse).derivative)=1 := by
  unfold U_2_reverse_gap W_2_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_2_reverse_gap : IsCoprime (poly (gapList i (conjugates 2)).reverse) ((poly (gapList i (conjugates 2)).reverse).derivative) := ⟨U_2_reverse_gap,W_2_reverse_gap,bezout_2_reverse_gap⟩
def U_3_h4 : Polynomial (GP p) := poly [⟨21,7⟩,⟨48,46⟩,⟨8,56⟩]
def W_3_h4 : Polynomial (GP p) := poly [⟨37,14⟩,⟨0,58⟩,⟨7,30⟩,⟨69,57⟩]
theorem bezout_3_h4 : U_3_h4*(poly (h4List i (conjugates 3)))+W_3_h4*((poly (h4List i (conjugates 3))).derivative)=1 := by
  unfold U_3_h4 W_3_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_h4 : IsCoprime (poly (h4List i (conjugates 3))) ((poly (h4List i (conjugates 3))).derivative) := ⟨U_3_h4,W_3_h4,bezout_3_h4⟩
def U_3_reverse_h4 : Polynomial (GP p) := poly [⟨60,2⟩,⟨8,56⟩,⟨41,1⟩]
def W_3_reverse_h4 : Polynomial (GP p) := poly [⟨3,18⟩,⟨5,14⟩,⟨59,38⟩,⟨43,53⟩]
theorem bezout_3_reverse_h4 : U_3_reverse_h4*(poly (h4List i (conjugates 3)).reverse)+W_3_reverse_h4*((poly (h4List i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_h4 W_3_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_h4 : IsCoprime (poly (h4List i (conjugates 3)).reverse) ((poly (h4List i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_h4,W_3_reverse_h4,bezout_3_reverse_h4⟩
def U_3_gap : Polynomial (GP p) := poly [⟨26,20⟩,⟨32,41⟩,⟨55,15⟩]
def W_3_gap : Polynomial (GP p) := poly [⟨28,27⟩,⟨35,16⟩,⟨13,10⟩,⟨4,14⟩]
theorem bezout_3_gap : U_3_gap*(poly (gapList i (conjugates 3)))+W_3_gap*((poly (gapList i (conjugates 3))).derivative)=1 := by
  unfold U_3_gap W_3_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_gap : IsCoprime (poly (gapList i (conjugates 3))) ((poly (gapList i (conjugates 3))).derivative) := ⟨U_3_gap,W_3_gap,bezout_3_gap⟩
def U_3_reverse_gap : Polynomial (GP p) := poly [⟨42,5⟩,⟨4,14⟩,⟨70,32⟩]
def W_3_reverse_gap : Polynomial (GP p) := poly [⟨14,49⟩,⟨62,4⟩,⟨46,19⟩,⟨18,63⟩]
theorem bezout_3_reverse_gap : U_3_reverse_gap*(poly (gapList i (conjugates 3)).reverse)+W_3_reverse_gap*((poly (gapList i (conjugates 3)).reverse).derivative)=1 := by
  unfold U_3_reverse_gap W_3_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_3_reverse_gap : IsCoprime (poly (gapList i (conjugates 3)).reverse) ((poly (gapList i (conjugates 3)).reverse).derivative) := ⟨U_3_reverse_gap,W_3_reverse_gap,bezout_3_reverse_gap⟩
def U_4_h4 : Polynomial (GP p) := poly [⟨56,2⟩,⟨5,61⟩,⟨68,16⟩]
def W_4_h4 : Polynomial (GP p) := poly [⟨28,47⟩,⟨2,17⟩,⟨23,60⟩,⟨54,67⟩]
theorem bezout_4_h4 : U_4_h4*(poly (h4List i (conjugates 4)))+W_4_h4*((poly (h4List i (conjugates 4))).derivative)=1 := by
  unfold U_4_h4 W_4_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_h4 : IsCoprime (poly (h4List i (conjugates 4))) ((poly (h4List i (conjugates 4))).derivative) := ⟨U_4_h4,W_4_h4,bezout_4_h4⟩
def U_4_reverse_h4 : Polynomial (GP p) := poly [⟨68,64⟩,⟨56,68⟩,⟨14,7⟩]
def W_4_reverse_h4 : Polynomial (GP p) := poly [⟨54,1⟩,⟨30,7⟩,⟨61,54⟩,⟨32,16⟩]
theorem bezout_4_reverse_h4 : U_4_reverse_h4*(poly (h4List i (conjugates 4)).reverse)+W_4_reverse_h4*((poly (h4List i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_h4 W_4_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_h4 : IsCoprime (poly (h4List i (conjugates 4)).reverse) ((poly (h4List i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_h4,W_4_reverse_h4,bezout_4_reverse_h4⟩
def U_4_gap : Polynomial (GP p) := poly [⟨23,50⟩,⟨52,42⟩,⟨59,38⟩]
def W_4_gap : Polynomial (GP p) := poly [⟨27,58⟩,⟨61,40⟩,⟨30,57⟩,⟨3,26⟩]
theorem bezout_4_gap : U_4_gap*(poly (gapList i (conjugates 4)))+W_4_gap*((poly (gapList i (conjugates 4))).derivative)=1 := by
  unfold U_4_gap W_4_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_gap : IsCoprime (poly (gapList i (conjugates 4))) ((poly (gapList i (conjugates 4))).derivative) := ⟨U_4_gap,W_4_gap,bezout_4_gap⟩
def U_4_reverse_gap : Polynomial (GP p) := poly [⟨54,47⟩,⟨16,4⟩,⟨14,4⟩]
def W_4_reverse_gap : Polynomial (GP p) := poly [⟨70,52⟩,⟨29,66⟩,⟨42,46⟩,⟨32,70⟩]
theorem bezout_4_reverse_gap : U_4_reverse_gap*(poly (gapList i (conjugates 4)).reverse)+W_4_reverse_gap*((poly (gapList i (conjugates 4)).reverse).derivative)=1 := by
  unfold U_4_reverse_gap W_4_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_4_reverse_gap : IsCoprime (poly (gapList i (conjugates 4)).reverse) ((poly (gapList i (conjugates 4)).reverse).derivative) := ⟨U_4_reverse_gap,W_4_reverse_gap,bezout_4_reverse_gap⟩
def U_5_h4 : Polynomial (GP p) := poly [⟨57,49⟩,⟨24,39⟩,⟨53,32⟩]
def W_5_h4 : Polynomial (GP p) := poly [⟨33,31⟩,⟨66,70⟩,⟨28,38⟩,⟨40,63⟩]
theorem bezout_5_h4 : U_5_h4*(poly (h4List i (conjugates 5)))+W_5_h4*((poly (h4List i (conjugates 5))).derivative)=1 := by
  unfold U_5_h4 W_5_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_h4 : IsCoprime (poly (h4List i (conjugates 5))) ((poly (h4List i (conjugates 5))).derivative) := ⟨U_5_h4,W_5_h4,bezout_5_h4⟩
def U_5_reverse_h4 : Polynomial (GP p) := poly [⟨35,29⟩,⟨25,24⟩,⟨37,24⟩]
def W_5_reverse_h4 : Polynomial (GP p) := poly [⟨28,1⟩,⟨13,16⟩,⟨8,65⟩,⟨44,65⟩]
theorem bezout_5_reverse_h4 : U_5_reverse_h4*(poly (h4List i (conjugates 5)).reverse)+W_5_reverse_h4*((poly (h4List i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_h4 W_5_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_h4 : IsCoprime (poly (h4List i (conjugates 5)).reverse) ((poly (h4List i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_h4,W_5_reverse_h4,bezout_5_reverse_h4⟩
def U_5_gap : Polynomial (GP p) := poly [⟨69,39⟩,⟨39,15⟩,⟨5,70⟩]
def W_5_gap : Polynomial (GP p) := poly [⟨55,11⟩,⟨41,17⟩,⟨58,66⟩,⟨52,18⟩]
theorem bezout_5_gap : U_5_gap*(poly (gapList i (conjugates 5)))+W_5_gap*((poly (gapList i (conjugates 5))).derivative)=1 := by
  unfold U_5_gap W_5_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_gap : IsCoprime (poly (gapList i (conjugates 5))) ((poly (gapList i (conjugates 5))).derivative) := ⟨U_5_gap,W_5_gap,bezout_5_gap⟩
def U_5_reverse_gap : Polynomial (GP p) := poly [⟨60,55⟩,⟨51,38⟩,⟨59,51⟩]
def W_5_reverse_gap : Polynomial (GP p) := poly [⟨65,32⟩,⟨48,44⟩,⟨54,11⟩,⟨3,5⟩]
theorem bezout_5_reverse_gap : U_5_reverse_gap*(poly (gapList i (conjugates 5)).reverse)+W_5_reverse_gap*((poly (gapList i (conjugates 5)).reverse).derivative)=1 := by
  unfold U_5_reverse_gap W_5_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_5_reverse_gap : IsCoprime (poly (gapList i (conjugates 5)).reverse) ((poly (gapList i (conjugates 5)).reverse).derivative) := ⟨U_5_reverse_gap,W_5_reverse_gap,bezout_5_reverse_gap⟩
def U_6_h4 : Polynomial (GP p) := poly [⟨40,29⟩,⟨60,27⟩,⟨11,51⟩]
def W_6_h4 : Polynomial (GP p) := poly [⟨54,5⟩,⟨8,7⟩,⟨12,11⟩,⟨15,5⟩]
theorem bezout_6_h4 : U_6_h4*(poly (h4List i (conjugates 6)))+W_6_h4*((poly (h4List i (conjugates 6))).derivative)=1 := by
  unfold U_6_h4 W_6_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_h4 : IsCoprime (poly (h4List i (conjugates 6))) ((poly (h4List i (conjugates 6))).derivative) := ⟨U_6_h4,W_6_h4,bezout_6_h4⟩
def U_6_reverse_h4 : Polynomial (GP p) := poly [⟨60,26⟩,⟨54,4⟩,⟨51,32⟩]
def W_6_reverse_h4 : Polynomial (GP p) := poly [⟨16,54⟩,⟨50,8⟩,⟨53,26⟩,⟨5,63⟩]
theorem bezout_6_reverse_h4 : U_6_reverse_h4*(poly (h4List i (conjugates 6)).reverse)+W_6_reverse_h4*((poly (h4List i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_h4 W_6_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_h4 : IsCoprime (poly (h4List i (conjugates 6)).reverse) ((poly (h4List i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_h4,W_6_reverse_h4,bezout_6_reverse_h4⟩
def U_6_gap : Polynomial (GP p) := poly [⟨10,53⟩,⟨43,42⟩,⟨59,21⟩]
def W_6_gap : Polynomial (GP p) := poly [⟨54,24⟩,⟨8,14⟩,⟨33,57⟩,⟨3,48⟩]
theorem bezout_6_gap : U_6_gap*(poly (gapList i (conjugates 6)))+W_6_gap*((poly (gapList i (conjugates 6))).derivative)=1 := by
  unfold U_6_gap W_6_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_gap : IsCoprime (poly (gapList i (conjugates 6))) ((poly (gapList i (conjugates 6))).derivative) := ⟨U_6_gap,W_6_gap,bezout_6_gap⟩
def U_6_reverse_gap : Polynomial (GP p) := poly [⟨36,21⟩,⟨45,41⟩,⟨57,30⟩]
def W_6_reverse_gap : Polynomial (GP p) := poly [⟨28,63⟩,⟨43,31⟩,⟨56,10⟩,⟨39,28⟩]
theorem bezout_6_reverse_gap : U_6_reverse_gap*(poly (gapList i (conjugates 6)).reverse)+W_6_reverse_gap*((poly (gapList i (conjugates 6)).reverse).derivative)=1 := by
  unfold U_6_reverse_gap W_6_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_6_reverse_gap : IsCoprime (poly (gapList i (conjugates 6)).reverse) ((poly (gapList i (conjugates 6)).reverse).derivative) := ⟨U_6_reverse_gap,W_6_reverse_gap,bezout_6_reverse_gap⟩
def U_7_h4 : Polynomial (GP p) := poly [⟨20,29⟩,⟨36,59⟩,⟨33,3⟩]
def W_7_h4 : Polynomial (GP p) := poly [⟨20,17⟩,⟨5,15⟩,⟨6,11⟩,⟨45,17⟩]
theorem bezout_7_h4 : U_7_h4*(poly (h4List i (conjugates 7)))+W_7_h4*((poly (h4List i (conjugates 7))).derivative)=1 := by
  unfold U_7_h4 W_7_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_h4 : IsCoprime (poly (h4List i (conjugates 7))) ((poly (h4List i (conjugates 7))).derivative) := ⟨U_7_h4,W_7_h4,bezout_7_h4⟩
def U_7_reverse_h4 : Polynomial (GP p) := poly [⟨8,29⟩,⟨8,54⟩,⟨49,12⟩]
def W_7_reverse_h4 : Polynomial (GP p) := poly [⟨64,19⟩,⟨23,52⟩,⟨16,47⟩,⟨41,68⟩]
theorem bezout_7_reverse_h4 : U_7_reverse_h4*(poly (h4List i (conjugates 7)).reverse)+W_7_reverse_h4*((poly (h4List i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_h4 W_7_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_h4 : IsCoprime (poly (h4List i (conjugates 7)).reverse) ((poly (h4List i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_h4,W_7_reverse_h4,bezout_7_reverse_h4⟩
def U_7_gap : Polynomial (GP p) := poly [⟨36,36⟩,⟨4,13⟩,⟨10,61⟩]
def W_7_gap : Polynomial (GP p) := poly [⟨11,13⟩,⟨43,43⟩,⟨46,43⟩,⟨33,38⟩]
theorem bezout_7_gap : U_7_gap*(poly (gapList i (conjugates 7)))+W_7_gap*((poly (gapList i (conjugates 7))).derivative)=1 := by
  unfold U_7_gap W_7_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_gap : IsCoprime (poly (gapList i (conjugates 7))) ((poly (gapList i (conjugates 7))).derivative) := ⟨U_7_gap,W_7_gap,bezout_7_gap⟩
def U_7_reverse_gap : Polynomial (GP p) := poly [⟨70,70⟩,⟨28,46⟩,⟨40,31⟩]
def W_7_reverse_gap : Polynomial (GP p) := poly [⟨57,61⟩,⟨56,56⟩,⟨38,32⟩,⟨61,10⟩]
theorem bezout_7_reverse_gap : U_7_reverse_gap*(poly (gapList i (conjugates 7)).reverse)+W_7_reverse_gap*((poly (gapList i (conjugates 7)).reverse).derivative)=1 := by
  unfold U_7_reverse_gap W_7_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_7_reverse_gap : IsCoprime (poly (gapList i (conjugates 7)).reverse) ((poly (gapList i (conjugates 7)).reverse).derivative) := ⟨U_7_reverse_gap,W_7_reverse_gap,bezout_7_reverse_gap⟩
def U_8_h4 : Polynomial (GP p) := poly [⟨27,62⟩,⟨41,11⟩,⟨33,53⟩]
def W_8_h4 : Polynomial (GP p) := poly [⟨14,35⟩,⟨0,37⟩,⟨40,1⟩,⟨45,40⟩]
theorem bezout_8_h4 : U_8_h4*(poly (h4List i (conjugates 8)))+W_8_h4*((poly (h4List i (conjugates 8))).derivative)=1 := by
  unfold U_8_h4 W_8_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_h4 : IsCoprime (poly (h4List i (conjugates 8))) ((poly (h4List i (conjugates 8))).derivative) := ⟨U_8_h4,W_8_h4,bezout_8_h4⟩
def U_8_reverse_h4 : Polynomial (GP p) := poly [⟨7,40⟩,⟨35,39⟩,⟨57,9⟩]
def W_8_reverse_h4 : Polynomial (GP p) := poly [⟨41,38⟩,⟨42,67⟩,⟨54,29⟩,⟨39,51⟩]
theorem bezout_8_reverse_h4 : U_8_reverse_h4*(poly (h4List i (conjugates 8)).reverse)+W_8_reverse_h4*((poly (h4List i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_h4 W_8_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_h4 : IsCoprime (poly (h4List i (conjugates 8)).reverse) ((poly (h4List i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_h4,W_8_reverse_h4,bezout_8_reverse_h4⟩
def U_8_gap : Polynomial (GP p) := poly [⟨44,59⟩,⟨38,9⟩,⟨26,51⟩]
def W_8_gap : Polynomial (GP p) := poly [⟨62,67⟩,⟨21,33⟩,⟨11,68⟩,⟨29,5⟩]
theorem bezout_8_gap : U_8_gap*(poly (gapList i (conjugates 8)))+W_8_gap*((poly (gapList i (conjugates 8))).derivative)=1 := by
  unfold U_8_gap W_8_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_gap : IsCoprime (poly (gapList i (conjugates 8))) ((poly (gapList i (conjugates 8))).derivative) := ⟨U_8_gap,W_8_gap,bezout_8_gap⟩
def U_8_reverse_gap : Polynomial (GP p) := poly [⟨34,23⟩,⟨20,1⟩,⟨61,35⟩]
def W_8_reverse_gap : Polynomial (GP p) := poly [⟨53,63⟩,⟨13,61⟩,⟨17,47⟩,⟨38,9⟩]
theorem bezout_8_reverse_gap : U_8_reverse_gap*(poly (gapList i (conjugates 8)).reverse)+W_8_reverse_gap*((poly (gapList i (conjugates 8)).reverse).derivative)=1 := by
  unfold U_8_reverse_gap W_8_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_8_reverse_gap : IsCoprime (poly (gapList i (conjugates 8)).reverse) ((poly (gapList i (conjugates 8)).reverse).derivative) := ⟨U_8_reverse_gap,W_8_reverse_gap,bezout_8_reverse_gap⟩
def U_9_h4 : Polynomial (GP p) := poly [⟨59,50⟩,⟨32,27⟩,⟨45,23⟩]
def W_9_h4 : Polynomial (GP p) := poly [⟨36,54⟩,⟨69,46⟩,⟨53,64⟩,⟨42,12⟩]
theorem bezout_9_h4 : U_9_h4*(poly (h4List i (conjugates 9)))+W_9_h4*((poly (h4List i (conjugates 9))).derivative)=1 := by
  unfold U_9_h4 W_9_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_h4 : IsCoprime (poly (h4List i (conjugates 9))) ((poly (h4List i (conjugates 9))).derivative) := ⟨U_9_h4,W_9_h4,bezout_9_h4⟩
def U_9_reverse_h4 : Polynomial (GP p) := poly [⟨42,24⟩,⟨17,52⟩,⟨47,40⟩]
def W_9_reverse_h4 : Polynomial (GP p) := poly [⟨17,0⟩,⟨5,4⟩,⟨60,13⟩,⟨6,61⟩]
theorem bezout_9_reverse_h4 : U_9_reverse_h4*(poly (h4List i (conjugates 9)).reverse)+W_9_reverse_h4*((poly (h4List i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_h4 W_9_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_h4 : IsCoprime (poly (h4List i (conjugates 9)).reverse) ((poly (h4List i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_h4,W_9_reverse_h4,bezout_9_reverse_h4⟩
def U_9_gap : Polynomial (GP p) := poly [⟨60,56⟩,⟨13,44⟩,⟨26,35⟩]
def W_9_gap : Polynomial (GP p) := poly [⟨25,22⟩,⟨48,59⟩,⟨43,9⟩,⟨29,9⟩]
theorem bezout_9_gap : U_9_gap*(poly (gapList i (conjugates 9)))+W_9_gap*((poly (gapList i (conjugates 9))).derivative)=1 := by
  unfold U_9_gap W_9_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_gap : IsCoprime (poly (gapList i (conjugates 9))) ((poly (gapList i (conjugates 9))).derivative) := ⟨U_9_gap,W_9_gap,bezout_9_gap⟩
def U_9_reverse_gap : Polynomial (GP p) := poly [⟨57,67⟩,⟨28,66⟩,⟨22,14⟩]
def W_9_reverse_gap : Polynomial (GP p) := poly [⟨15,60⟩,⟨3,11⟩,⟨38,49⟩,⟨30,32⟩]
theorem bezout_9_reverse_gap : U_9_reverse_gap*(poly (gapList i (conjugates 9)).reverse)+W_9_reverse_gap*((poly (gapList i (conjugates 9)).reverse).derivative)=1 := by
  unfold U_9_reverse_gap W_9_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_9_reverse_gap : IsCoprime (poly (gapList i (conjugates 9)).reverse) ((poly (gapList i (conjugates 9)).reverse).derivative) := ⟨U_9_reverse_gap,W_9_reverse_gap,bezout_9_reverse_gap⟩
def U_10_h4 : Polynomial (GP p) := poly [⟨30,6⟩,⟨16,29⟩,⟨55,37⟩]
def W_10_h4 : Polynomial (GP p) := poly [⟨35,59⟩,⟨40,37⟩,⟨50,3⟩,⟨4,44⟩]
theorem bezout_10_h4 : U_10_h4*(poly (h4List i (conjugates 10)))+W_10_h4*((poly (h4List i (conjugates 10))).derivative)=1 := by
  unfold U_10_h4 W_10_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_h4 : IsCoprime (poly (h4List i (conjugates 10))) ((poly (h4List i (conjugates 10))).derivative) := ⟨U_10_h4,W_10_h4,bezout_10_h4⟩
def U_10_reverse_h4 : Polynomial (GP p) := poly [⟨43,29⟩,⟨39,3⟩,⟨67,31⟩]
def W_10_reverse_h4 : Polynomial (GP p) := poly [⟨15,61⟩,⟨11,39⟩,⟨7,46⟩,⟨1,10⟩]
theorem bezout_10_reverse_h4 : U_10_reverse_h4*(poly (h4List i (conjugates 10)).reverse)+W_10_reverse_h4*((poly (h4List i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_h4 W_10_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_h4 : IsCoprime (poly (h4List i (conjugates 10)).reverse) ((poly (h4List i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_h4,W_10_reverse_h4,bezout_10_reverse_h4⟩
def U_10_gap : Polynomial (GP p) := poly [⟨32,39⟩,⟨27,52⟩,⟨69,69⟩]
def W_10_gap : Polynomial (GP p) := poly [⟨22,35⟩,⟨54,17⟩,⟨62,30⟩,⟨36,36⟩]
theorem bezout_10_gap : U_10_gap*(poly (gapList i (conjugates 10)))+W_10_gap*((poly (gapList i (conjugates 10))).derivative)=1 := by
  unfold U_10_gap W_10_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_gap : IsCoprime (poly (gapList i (conjugates 10))) ((poly (gapList i (conjugates 10))).derivative) := ⟨U_10_gap,W_10_gap,bezout_10_gap⟩
def U_10_reverse_gap : Polynomial (GP p) := poly [⟨55,16⟩,⟨14,61⟩,⟨35,35⟩]
def W_10_reverse_gap : Polynomial (GP p) := poly [⟨3,61⟩,⟨44,27⟩,⟨19,27⟩,⟨9,9⟩]
theorem bezout_10_reverse_gap : U_10_reverse_gap*(poly (gapList i (conjugates 10)).reverse)+W_10_reverse_gap*((poly (gapList i (conjugates 10)).reverse).derivative)=1 := by
  unfold U_10_reverse_gap W_10_reverse_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_10_reverse_gap : IsCoprime (poly (gapList i (conjugates 10)).reverse) ((poly (gapList i (conjugates 10)).reverse).derivative) := ⟨U_10_reverse_gap,W_10_reverse_gap,bezout_10_reverse_gap⟩
def U_11_h4 : Polynomial (GP p) := poly [⟨36,13⟩,⟨11,59⟩,⟨5,66⟩]
def W_11_h4 : Polynomial (GP p) := poly [⟨31,41⟩,⟨42,9⟩,⟨8,69⟩,⟨52,19⟩]
theorem bezout_11_h4 : U_11_h4*(poly (h4List i (conjugates 11)))+W_11_h4*((poly (h4List i (conjugates 11))).derivative)=1 := by
  unfold U_11_h4 W_11_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_h4 : IsCoprime (poly (h4List i (conjugates 11))) ((poly (h4List i (conjugates 11))).derivative) := ⟨U_11_h4,W_11_h4,bezout_11_h4⟩
def U_11_reverse_h4 : Polynomial (GP p) := poly [⟨35,36⟩,⟨14,70⟩,⟨63,0⟩]
def W_11_reverse_h4 : Polynomial (GP p) := poly [⟨40,31⟩,⟨25,48⟩,⟨34,4⟩,⟨2,0⟩]
theorem bezout_11_reverse_h4 : U_11_reverse_h4*(poly (h4List i (conjugates 11)).reverse)+W_11_reverse_h4*((poly (h4List i (conjugates 11)).reverse).derivative)=1 := by
  unfold U_11_reverse_h4 W_11_reverse_h4
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_reverse_h4 : IsCoprime (poly (h4List i (conjugates 11)).reverse) ((poly (h4List i (conjugates 11)).reverse).derivative) := ⟨U_11_reverse_h4,W_11_reverse_h4,bezout_11_reverse_h4⟩
def U_11_gap : Polynomial (GP p) := poly [⟨29,17⟩,⟨14,24⟩,⟨44,58⟩]
def W_11_gap : Polynomial (GP p) := poly [⟨61,2⟩,⟨9,42⟩,⟨19,63⟩,⟨60,21⟩]
theorem bezout_11_gap : U_11_gap*(poly (gapList i (conjugates 11)))+W_11_gap*((poly (gapList i (conjugates 11))).derivative)=1 := by
  unfold U_11_gap W_11_gap
  try rw [poly_derivative]
  apply polynomial_bezout
  decide +kernel
theorem coprime_11_gap : IsCoprime (poly (gapList i (conjugates 11))) ((poly (gapList i (conjugates 11))).derivative) := ⟨U_11_gap,W_11_gap,bezout_11_gap⟩
def U_11_reverse_gap : Polynomial (GP p) := poly [⟨65,67⟩,⟨61,26⟩,⟨56,16⟩]
def W_11_reverse_gap : Polynomial (GP p) := poly [⟨50,59⟩,⟨52,11⟩,⟨27,15⟩,⟨57,67⟩]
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
end ArithCoh.Parshin.IntrinsicDescent.Local.Row9
