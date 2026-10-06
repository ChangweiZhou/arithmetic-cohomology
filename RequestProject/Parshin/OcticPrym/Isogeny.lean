module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.OcticPrym

/-- Kernel of (a,p) ↦ pullback(a)+p, with the connected norm kernel as P.
The relation norm∘pullback=[2] is standard double-cover functoriality. -/
theorem splitting_kernel {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (pullback : A →+ B) (norm : B →+ A)
    (h : ∀ a, norm (pullback a)=2 • a) (a : A) (p : norm.ker) :
    pullback a+p.val=0 ↔ (2 • a=0 ∧ p.val= -pullback a) := by
  constructor
  · intro he
    have hn := congrArg norm he
    simp only [map_add,map_zero,h,AddMonoidHom.mem_ker.mp p.property,add_zero] at hn
    exact ⟨hn,eq_neg_of_add_eq_zero_right he⟩
  · rintro ⟨ha,hp⟩; rw [hp,add_neg_cancel]

/-- The kernel is bijective with the actual two-torsion of the source
Jacobian. Its cardinality is obtained from the standard torsion realization. -/
def splittingKernelEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (pullback : A →+ B) (norm : B →+ A)
    (h : ∀ a, norm (pullback a)=2 • a) :
    {z : A × norm.ker // pullback z.1+z.2.val=0} ≃ {a : A // 2 • a=0} where
  toFun z := ⟨z.val.1,((splitting_kernel pullback norm h _ _).mp z.property).1⟩
  invFun a := ⟨(a.val,⟨-pullback a.val,by simp [AddMonoidHom.mem_ker,h,a.property]⟩),by simp⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (((splitting_kernel pullback norm h _ _).mp z.property).2).symm
  right_inv a := by rfl

theorem splitting_kernel_card {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (pullback : A →+ B) (norm : B →+ A)
    (h : ∀ a, norm (pullback a)=2 • a)
    (htorsion : Nat.card {a : A // 2 • a=0} = 2^(2*3)) :
    Nat.card {z : A × norm.ker // pullback z.1+z.2.val=0}=64 := by
  rw [Nat.card_congr (splittingKernelEquiv pullback norm h),htorsion]
  norm_num
end ArithCoh.Parshin.OcticPrym
