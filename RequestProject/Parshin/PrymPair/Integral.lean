module
public import RequestProject.Parshin.PrymPair.Deformation
public import RequestProject.Parshin.Tangential.Valuations
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymPair

/-- A product inverted on the split smooth branch chart makes every
individual branch difference a unit. This proof works over any commutative
ring; the characteristic restriction belongs to the smooth-cover realization. -/
theorem factors_unit {R : Type*} [CommRing R] (l : List R) (h : IsUnit l.prod) :
    ∀ x ∈ l, IsUnit x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons,IsUnit.mul_iff] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- The raw determinant's valuation retains all seven factors and their
multiplicities. It is not identified with a stable-lattice index. -/
theorem raw_determinant_order {p : ℕ} (hp : p.Prime) (a : Fin 8 → ℤ)
    (h : Function.Injective a) :
    padicValInt p (branchDet a)=padicValInt p (a 1-a 0)+padicValInt p (a 1-a 2)+
      padicValInt p (a 1-a 3)+padicValInt p (a 1-a 4)+padicValInt p (a 0-a 5)+
      padicValInt p (a 0-a 6)+padicValInt p (a 0-a 7) := by
  let l : List ℤ := [a 1-a 0,a 1-a 2,a 1-a 3,a 1-a 4,a 0-a 5,a 0-a 6,a 0-a 7]
  have hn : ∀ z ∈ l, z ≠ 0 := by
    intro z hz
    simp only [l,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sub_ne_zero.mpr (h.ne (by decide))
  have hh := ArithCoh.Parshin.Tangential.list_product_order hp l hn
  simpa [l,branchDet,mul_assoc,add_assoc] using hh

/-- An invertible multiplication comparison has zero cokernel as a module,
so every intrinsic cokernel length function takes its zero-module value. -/
theorem cokernel_trivial {R V W : Type*} [CommRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (mu : V →ₗ[R] W) (h : Function.Surjective mu) : LinearMap.range mu=⊤ :=
  LinearMap.range_eq_top.mpr h
end ArithCoh.Parshin.PrymPair
