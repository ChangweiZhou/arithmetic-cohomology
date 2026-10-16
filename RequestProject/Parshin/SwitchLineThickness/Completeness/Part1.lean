import RequestProject.Parshin.SwitchLineThickness.CompletenessData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem complete_8 : ∀ b c : Point, independent 8 b c → pair 8 b=0 → pair 8 c=0 → pair b c=0 →
    spanMask 8 b c=lagMask (choose (spanMask 8 b c)) := by decide +kernel
theorem complete_9 : ∀ b c : Point, independent 9 b c → pair 9 b=0 → pair 9 c=0 → pair b c=0 →
    spanMask 9 b c=lagMask (choose (spanMask 9 b c)) := by decide +kernel
theorem complete_10 : ∀ b c : Point, independent 10 b c → pair 10 b=0 → pair 10 c=0 → pair b c=0 →
    spanMask 10 b c=lagMask (choose (spanMask 10 b c)) := by decide +kernel
theorem complete_11 : ∀ b c : Point, independent 11 b c → pair 11 b=0 → pair 11 c=0 → pair b c=0 →
    spanMask 11 b c=lagMask (choose (spanMask 11 b c)) := by decide +kernel
theorem complete_12 : ∀ b c : Point, independent 12 b c → pair 12 b=0 → pair 12 c=0 → pair b c=0 →
    spanMask 12 b c=lagMask (choose (spanMask 12 b c)) := by decide +kernel
theorem complete_13 : ∀ b c : Point, independent 13 b c → pair 13 b=0 → pair 13 c=0 → pair b c=0 →
    spanMask 13 b c=lagMask (choose (spanMask 13 b c)) := by decide +kernel
theorem complete_14 : ∀ b c : Point, independent 14 b c → pair 14 b=0 → pair 14 c=0 → pair b c=0 →
    spanMask 14 b c=lagMask (choose (spanMask 14 b c)) := by decide +kernel
theorem complete_15 : ∀ b c : Point, independent 15 b c → pair 15 b=0 → pair 15 c=0 → pair b c=0 →
    spanMask 15 b c=lagMask (choose (spanMask 15 b c)) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
