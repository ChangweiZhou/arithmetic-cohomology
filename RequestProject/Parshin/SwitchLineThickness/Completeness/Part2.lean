import RequestProject.Parshin.SwitchLineThickness.CompletenessData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem complete_16 : ∀ b c : Point, independent 16 b c → pair 16 b=0 → pair 16 c=0 → pair b c=0 →
    spanMask 16 b c=lagMask (choose (spanMask 16 b c)) := by decide +kernel
theorem complete_17 : ∀ b c : Point, independent 17 b c → pair 17 b=0 → pair 17 c=0 → pair b c=0 →
    spanMask 17 b c=lagMask (choose (spanMask 17 b c)) := by decide +kernel
theorem complete_18 : ∀ b c : Point, independent 18 b c → pair 18 b=0 → pair 18 c=0 → pair b c=0 →
    spanMask 18 b c=lagMask (choose (spanMask 18 b c)) := by decide +kernel
theorem complete_19 : ∀ b c : Point, independent 19 b c → pair 19 b=0 → pair 19 c=0 → pair b c=0 →
    spanMask 19 b c=lagMask (choose (spanMask 19 b c)) := by decide +kernel
theorem complete_20 : ∀ b c : Point, independent 20 b c → pair 20 b=0 → pair 20 c=0 → pair b c=0 →
    spanMask 20 b c=lagMask (choose (spanMask 20 b c)) := by decide +kernel
theorem complete_21 : ∀ b c : Point, independent 21 b c → pair 21 b=0 → pair 21 c=0 → pair b c=0 →
    spanMask 21 b c=lagMask (choose (spanMask 21 b c)) := by decide +kernel
theorem complete_22 : ∀ b c : Point, independent 22 b c → pair 22 b=0 → pair 22 c=0 → pair b c=0 →
    spanMask 22 b c=lagMask (choose (spanMask 22 b c)) := by decide +kernel
theorem complete_23 : ∀ b c : Point, independent 23 b c → pair 23 b=0 → pair 23 c=0 → pair b c=0 →
    spanMask 23 b c=lagMask (choose (spanMask 23 b c)) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
