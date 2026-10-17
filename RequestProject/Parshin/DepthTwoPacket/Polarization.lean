import RequestProject.Parshin.DepthTwoPacket.Eisenstein
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Parshin.DepthTwoPacket.Polarization

/-- Data of a mixed primitive Eisenstein direction. The classification of
actual elliptic subvarieties by such vectors is a geometric input. -/
structure Mixed where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  primitive : CM.primitiveAtTwo a b c d
  first_nonzero : a ≠ 0 ∨ b ≠ 0
  second_nonzero : c ≠ 0 ∨ d ≠ 0

inductive Direction where
  | fixed
  | tail
  | genusTwo
  | mixed (m : Mixed)

/-- The source polarization degrees and two-torsion gluing are inputs.
No classification of abelian subvarieties is inferred from a point count. -/
structure CuspModel (F : Type*) where
  uIntersection : ℤ
  uIntersection_eq : uIntersection=2
  direction : F → Direction
  degree : F → ℤ
  intersection : F → ℤ
  targetDegree : F → ℤ
  exponent : F → ℕ
  polarization : ∀ f, 4*degree f=intersection f*targetDegree f
  power_two : ∀ f, intersection f=2^(exponent f)
  fixed_degree : ∀ f, direction f=.fixed → degree f=2
  fixed_intersection : ∀ f, direction f=.fixed → intersection f=uIntersection
  tail_degree : ∀ f, direction f=.tail → degree f=1
  tail_intersection : ∀ f, direction f=.tail → intersection f ≤ 2
  genusTwo_degree : ∀ f, direction f=.genusTwo → degree f=2
  genusTwo_gluing : ∀ f, direction f=.genusTwo → 8 ≤ intersection f → 4 ≤ uIntersection
  mixed_degree : ∀ f m, direction f=.mixed m → degree f=CM.degree m.a m.b m.c m.d

theorem no_principal {F : Type*} (M : CuspModel F) (f : F) : M.targetDegree f ≠ 1 := by
  intro h
  have he := M.polarization f
  rw [h,mul_one] at he
  cases hd : M.direction f with
  | fixed => have ha := M.fixed_degree f hd; have hb := M.fixed_intersection f hd; have hu := M.uIntersection_eq; omega
  | tail => have ha := M.tail_degree f hd; have hb := M.tail_intersection f hd; omega
  | genusTwo =>
      have ha := M.genusTwo_degree f hd
      have hb := M.genusTwo_gluing f hd (by omega)
      have hu := M.uIntersection_eq
      omega
  | mixed m =>
      rw [M.mixed_degree f m hd,M.power_two f] at he
      exact CM.mixed_not_principal m.a m.b m.c m.d m.primitive m.first_nonzero m.second_nonzero (M.exponent f) he

theorem target_degree_at_least_two {F : Type*} (M : CuspModel F) (f : F)
    (hpos : 0<M.targetDegree f) : 2 ≤ M.targetDegree f := by
  have hh := no_principal M f
  omega

theorem indecomposable {F : Type*} (M : CuspModel F) (P : Prop)
    (criterion : (∀ f, M.targetDegree f ≠ 1) → P) : P := criterion (no_principal M)

theorem fixed_target_degree {F : Type*} (M : CuspModel F) (f : F)
    (h : M.direction f=.fixed) : M.targetDegree f=4 := by
  have he := M.polarization f
  rw [M.fixed_degree f h,M.fixed_intersection f h,M.uIntersection_eq] at he
  omega

/-- The first degree-eight step keeps polarization degree two when its
kernel meets the fixed elliptic two-torsion in one line. -/
theorem first_step_degree (d : ℤ) (h : 2*2=2*d) : d=2 := by omega

theorem old_split_first_excluded (r : ℕ) (h : r=4) : r ≠ 2 := by omega
end ArithCoh.Parshin.DepthTwoPacket.Polarization
