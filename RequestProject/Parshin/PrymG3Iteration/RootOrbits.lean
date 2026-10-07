import RequestProject.Parshin.PrymG3Iteration.Transvection

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymG3Iteration

theorem binary_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  have h : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
  exact h a

@[simp] theorem rootTransvection_twice (x : RootLabel) : rootTransvection (rootTransvection x)=x :=
  rootTransvection_involutive x

theorem root_fixed_iff (x : RootLabel) : rootTransvection x=x ↔ x.val 3=0 := by
  constructor
  · intro h
    have hh := congrArg (fun y : RootLabel => y.val 0) h
    change x.val 0+x.val 3=x.val 0 at hh
    exact add_left_cancel (a:=x.val 0) (by simpa using hh)
  · intro h
    apply Subtype.ext
    funext i
    by_cases hi : i=0
    · subst i; simp [rootTransvection,transvection,h]
    · simp [rootTransvection,transvection,hi]

def OrbitIndex := FixedLabel ⊕ (PairRepresentative × Bool)

def orbitLabel : OrbitIndex → RootLabel
  | .inl x => x.val
  | .inr (r,false) => r.val
  | .inr (r,true) => rootTransvection r.val

theorem orbitLabel_pair_zero (r : PairRepresentative) :
    (orbitLabel (.inr (r,false))).val 0=0 := r.property.2

theorem orbitLabel_pair_one (r : PairRepresentative) :
    (orbitLabel (.inr (r,true))).val 0=1 := by
  simp [orbitLabel,rootTransvection,transvection,r.property.1,r.property.2]

theorem orbitLabel_pair_third (r : PairRepresentative) (b : Bool) :
    (orbitLabel (.inr (r,b))).val 3=1 := by
  cases b <;> simp [orbitLabel,rootTransvection,transvection,Fin.ext_iff,r.property.1]

theorem orbitLabel_injective : Function.Injective orbitLabel := by
  intro a b h
  cases a with
  | inl x =>
    cases b with
    | inl y => exact congrArg Sum.inl (Subtype.ext h)
    | inr y =>
      have hx := (root_fixed_iff x.val).mp x.property
      have hy := orbitLabel_pair_third y.1 y.2
      have hh := congrArg (fun z : RootLabel => z.val 3) h
      change x.val.val 3=(orbitLabel (.inr y)).val 3 at hh
      rw [hx,hy] at hh
      exact False.elim (by simp at hh)
  | inr x =>
    cases b with
    | inl y =>
      have hy := (root_fixed_iff y.val).mp y.property
      have hx := orbitLabel_pair_third x.1 x.2
      have hh := congrArg (fun z : RootLabel => z.val 3) h
      change (orbitLabel (.inr x)).val 3=y.val.val 3 at hh
      rw [hy] at hh
      exact False.elim (by simpa [hh] using hx)
    | inr y =>
      rcases x with ⟨r,br⟩; rcases y with ⟨s,bs⟩
      cases br <;> cases bs
      · exact congrArg Sum.inr (congrArg (fun q => (q,false)) (Subtype.ext h))
      · have hh := congrArg (fun z : RootLabel => z.val 0) h
        dsimp only at hh
        rw [orbitLabel_pair_zero,orbitLabel_pair_one] at hh
        exact False.elim (by simp at hh)
      · have hh := congrArg (fun z : RootLabel => z.val 0) h
        dsimp only at hh
        rw [orbitLabel_pair_one,orbitLabel_pair_zero] at hh
        exact False.elim (by simp at hh)
      · have hh := congrArg rootTransvection h
        simp only [orbitLabel,rootTransvection_twice] at hh
        exact congrArg Sum.inr (congrArg (fun q => (q,true)) (Subtype.ext hh))

theorem orbitLabel_surjective : Function.Surjective orbitLabel := by
  intro x
  by_cases hf : rootTransvection x=x
  · exact ⟨.inl ⟨x,hf⟩,rfl⟩
  · have hx3 : x.val 3=1 := by
      rcases binary_cases (x.val 3) with h|h
      · exact False.elim (hf ((root_fixed_iff x).mpr h))
      · exact h
    rcases binary_cases (x.val 0) with h0|h1
    · exact ⟨.inr (⟨x,⟨hx3,h0⟩⟩,false),rfl⟩
    · have hrep : (rootTransvection x).val 3=1 ∧ (rootTransvection x).val 0=0 := by
        simp [rootTransvection,transvection,Fin.ext_iff,hx3,h1,show (1:ZMod 2)+1=0 by decide]
      exact ⟨.inr (⟨rootTransvection x,hrep⟩,true),rootTransvection_involutive x⟩

def rootOrbitEquiv : OrbitIndex ≃ RootLabel := Equiv.ofBijective orbitLabel
  ⟨orbitLabel_injective,orbitLabel_surjective⟩

def orbitSwap : OrbitIndex → OrbitIndex
  | .inl x => .inl x
  | .inr (r,b) => .inr (r,!b)

theorem transvection_orbit_swap (i : OrbitIndex) :
    rootTransvection (orbitLabel i)=orbitLabel (orbitSwap i) := by
  cases i with
  | inl x => exact x.property
  | inr r => rcases r with ⟨r,b⟩; cases b <;> simp [orbitLabel,orbitSwap,rootTransvection_twice]

end ArithCoh.Parshin.PrymG3Iteration
