import RequestProject.Parshin.DepthTwoPacket.Data
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
namespace ArithCoh.Parshin.DepthTwoPacket.Model
theorem pivot_identity : ∀ p r s, rows p r (pivot p s)=if r=s then 1 else 0 := by decide +kernel
theorem row_isotropy : ∀ p r s, pair (rows p r) (rows p s)=0 := by decide +kernel
theorem restore_stamp : ∀ p, unstamp (stamp p)=p := by decide +kernel
theorem decode_code : ∀ a b c : ZMod 4, coord (code a b c) 0=a ∧ coord (code a b c) 1=b ∧ coord (code a b c) 2=c := by decide +kernel
theorem encode_coord : ∀ c, code (coord c 0) (coord c 1) (coord c 2)=c := by decide +kernel
theorem u_injective : Function.Injective u := by decide +kernel
theorem two_digits_injective : ∀ a b : Fin 16, ((a.val%4:ℕ):ZMod 4)=((b.val%4:ℕ):ZMod 4) → ((a.val/4:ℕ):ZMod 4)=((b.val/4:ℕ):ZMod 4) → a=b := by decide +kernel
theorem tail_injective (p : Plane) : Function.Injective (tail p) := by
  intro a b h
  exact two_digits_injective a b (congrFun h 4) (congrFun h 5)
theorem tail_in_W (p : Plane) (z : Fin 16) : inW (tail p z) := by constructor <;> rfl
theorem digits_even : ∀ z : Fin 16, (((z.val%4:ℕ):ZMod 4).val%2=0 ∧ ((z.val/4:ℕ):ZMod 4).val%2=0) ↔ evenIndex z := by decide +kernel
theorem tail_even (p : Plane) (z : Fin 16) : evenTail (tail p z) ↔ evenIndex z := digits_even z
theorem evenCode_injective : Function.Injective evenCode := by decide +kernel
theorem evenCode_range : ∀ z, evenIndex z ↔ ∃ i, evenCode i=z := by decide +kernel
theorem even_tail_reduction : ∀ p i, tail p (evenCode i)=tail (binaryPlane (reducePlane p)) (evenCode i) := by decide +kernel
end ArithCoh.Parshin.DepthTwoPacket.Model
