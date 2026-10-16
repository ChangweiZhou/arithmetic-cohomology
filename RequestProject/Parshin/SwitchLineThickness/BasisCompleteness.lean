import RequestProject.Parshin.SwitchLineThickness.Completeness.Part0
import RequestProject.Parshin.SwitchLineThickness.Completeness.Part1
import RequestProject.Parshin.SwitchLineThickness.Completeness.Part2
import RequestProject.Parshin.SwitchLineThickness.Completeness.Part3
import RequestProject.Parshin.SwitchLineThickness.Completeness.Part4
import RequestProject.Parshin.SwitchLineThickness.Completeness.Part5
import RequestProject.Parshin.SwitchLineThickness.Completeness.Part6
import RequestProject.Parshin.SwitchLineThickness.Completeness.Part7
import RequestProject.Parshin.SwitchLineThickness.Mask
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem complete_mask (a b c : Point) (hi : independent a b c) (hab : pair a b=0) (hac : pair a c=0) (hbc : pair b c=0) :
    spanMask a b c=lagMask (choose (spanMask a b c)) := by
  fin_cases a
  · exact complete_0 b c hi hab hac hbc
  · exact complete_1 b c hi hab hac hbc
  · exact complete_2 b c hi hab hac hbc
  · exact complete_3 b c hi hab hac hbc
  · exact complete_4 b c hi hab hac hbc
  · exact complete_5 b c hi hab hac hbc
  · exact complete_6 b c hi hab hac hbc
  · exact complete_7 b c hi hab hac hbc
  · exact complete_8 b c hi hab hac hbc
  · exact complete_9 b c hi hab hac hbc
  · exact complete_10 b c hi hab hac hbc
  · exact complete_11 b c hi hab hac hbc
  · exact complete_12 b c hi hab hac hbc
  · exact complete_13 b c hi hab hac hbc
  · exact complete_14 b c hi hab hac hbc
  · exact complete_15 b c hi hab hac hbc
  · exact complete_16 b c hi hab hac hbc
  · exact complete_17 b c hi hab hac hbc
  · exact complete_18 b c hi hab hac hbc
  · exact complete_19 b c hi hab hac hbc
  · exact complete_20 b c hi hab hac hbc
  · exact complete_21 b c hi hab hac hbc
  · exact complete_22 b c hi hab hac hbc
  · exact complete_23 b c hi hab hac hbc
  · exact complete_24 b c hi hab hac hbc
  · exact complete_25 b c hi hab hac hbc
  · exact complete_26 b c hi hab hac hbc
  · exact complete_27 b c hi hab hac hbc
  · exact complete_28 b c hi hab hac hbc
  · exact complete_29 b c hi hab hac hbc
  · exact complete_30 b c hi hab hac hbc
  · exact complete_31 b c hi hab hac hbc
  · exact complete_32 b c hi hab hac hbc
  · exact complete_33 b c hi hab hac hbc
  · exact complete_34 b c hi hab hac hbc
  · exact complete_35 b c hi hab hac hbc
  · exact complete_36 b c hi hab hac hbc
  · exact complete_37 b c hi hab hac hbc
  · exact complete_38 b c hi hab hac hbc
  · exact complete_39 b c hi hab hac hbc
  · exact complete_40 b c hi hab hac hbc
  · exact complete_41 b c hi hab hac hbc
  · exact complete_42 b c hi hab hac hbc
  · exact complete_43 b c hi hab hac hbc
  · exact complete_44 b c hi hab hac hbc
  · exact complete_45 b c hi hab hac hbc
  · exact complete_46 b c hi hab hac hbc
  · exact complete_47 b c hi hab hac hbc
  · exact complete_48 b c hi hab hac hbc
  · exact complete_49 b c hi hab hac hbc
  · exact complete_50 b c hi hab hac hbc
  · exact complete_51 b c hi hab hac hbc
  · exact complete_52 b c hi hab hac hbc
  · exact complete_53 b c hi hab hac hbc
  · exact complete_54 b c hi hab hac hbc
  · exact complete_55 b c hi hab hac hbc
  · exact complete_56 b c hi hab hac hbc
  · exact complete_57 b c hi hab hac hbc
  · exact complete_58 b c hi hab hac hbc
  · exact complete_59 b c hi hab hac hbc
  · exact complete_60 b c hi hab hac hbc
  · exact complete_61 b c hi hab hac hbc
  · exact complete_62 b c hi hab hac hbc
  · exact complete_63 b c hi hab hac hbc


theorem all_isotropic_bases (a b c : Point) (hi : independent a b c)
    (hab : pair a b=0) (hac : pair a c=0) (hbc : pair b c=0) :
    ∃ j, (spanPoints a b c).toFinset=candidate j := by
  refine ⟨choose (spanMask a b c),?_⟩
  apply mask_eq_sets
  exact complete_mask a b c hi hab hac hbc
end ArithCoh.Parshin.SwitchLineThickness.Model
