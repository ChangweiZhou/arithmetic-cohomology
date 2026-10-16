import RequestProject.Parshin.SwitchLineThickness.CompletenessData
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.SwitchLineThickness.Model
theorem complete_32 : ∀ b c : Point, independent 32 b c → pair 32 b=0 → pair 32 c=0 → pair b c=0 →
    spanMask 32 b c=lagMask (choose (spanMask 32 b c)) := by decide +kernel
theorem complete_33 : ∀ b c : Point, independent 33 b c → pair 33 b=0 → pair 33 c=0 → pair b c=0 →
    spanMask 33 b c=lagMask (choose (spanMask 33 b c)) := by decide +kernel
theorem complete_34 : ∀ b c : Point, independent 34 b c → pair 34 b=0 → pair 34 c=0 → pair b c=0 →
    spanMask 34 b c=lagMask (choose (spanMask 34 b c)) := by decide +kernel
theorem complete_35 : ∀ b c : Point, independent 35 b c → pair 35 b=0 → pair 35 c=0 → pair b c=0 →
    spanMask 35 b c=lagMask (choose (spanMask 35 b c)) := by decide +kernel
theorem complete_36 : ∀ b c : Point, independent 36 b c → pair 36 b=0 → pair 36 c=0 → pair b c=0 →
    spanMask 36 b c=lagMask (choose (spanMask 36 b c)) := by decide +kernel
theorem complete_37 : ∀ b c : Point, independent 37 b c → pair 37 b=0 → pair 37 c=0 → pair b c=0 →
    spanMask 37 b c=lagMask (choose (spanMask 37 b c)) := by decide +kernel
theorem complete_38 : ∀ b c : Point, independent 38 b c → pair 38 b=0 → pair 38 c=0 → pair b c=0 →
    spanMask 38 b c=lagMask (choose (spanMask 38 b c)) := by decide +kernel
theorem complete_39 : ∀ b c : Point, independent 39 b c → pair 39 b=0 → pair 39 c=0 → pair b c=0 →
    spanMask 39 b c=lagMask (choose (spanMask 39 b c)) := by decide +kernel
end ArithCoh.Parshin.SwitchLineThickness.Model
