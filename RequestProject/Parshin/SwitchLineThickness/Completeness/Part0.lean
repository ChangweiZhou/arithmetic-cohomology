import RequestProject.Parshin.SwitchLineThickness.CompletenessData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem complete_0 : ∀ b c : Point, independent 0 b c → pair 0 b=0 → pair 0 c=0 → pair b c=0 →
    spanMask 0 b c=lagMask (choose (spanMask 0 b c)) := by decide +kernel
theorem complete_1 : ∀ b c : Point, independent 1 b c → pair 1 b=0 → pair 1 c=0 → pair b c=0 →
    spanMask 1 b c=lagMask (choose (spanMask 1 b c)) := by decide +kernel
theorem complete_2 : ∀ b c : Point, independent 2 b c → pair 2 b=0 → pair 2 c=0 → pair b c=0 →
    spanMask 2 b c=lagMask (choose (spanMask 2 b c)) := by decide +kernel
theorem complete_3 : ∀ b c : Point, independent 3 b c → pair 3 b=0 → pair 3 c=0 → pair b c=0 →
    spanMask 3 b c=lagMask (choose (spanMask 3 b c)) := by decide +kernel
theorem complete_4 : ∀ b c : Point, independent 4 b c → pair 4 b=0 → pair 4 c=0 → pair b c=0 →
    spanMask 4 b c=lagMask (choose (spanMask 4 b c)) := by decide +kernel
theorem complete_5 : ∀ b c : Point, independent 5 b c → pair 5 b=0 → pair 5 c=0 → pair b c=0 →
    spanMask 5 b c=lagMask (choose (spanMask 5 b c)) := by decide +kernel
theorem complete_6 : ∀ b c : Point, independent 6 b c → pair 6 b=0 → pair 6 c=0 → pair b c=0 →
    spanMask 6 b c=lagMask (choose (spanMask 6 b c)) := by decide +kernel
theorem complete_7 : ∀ b c : Point, independent 7 b c → pair 7 b=0 → pair 7 c=0 → pair b c=0 →
    spanMask 7 b c=lagMask (choose (spanMask 7 b c)) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
