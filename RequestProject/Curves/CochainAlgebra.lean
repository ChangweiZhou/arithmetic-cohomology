module

public import Mathlib

/-!
# Round 4C: transport of cohomology of three-term complexes along isomorphisms

Small algebraic helpers.  Given additive isomorphisms `eᵢ : Cᵢ ≃+ Dᵢ` commuting with differentials
`d⁰, d¹` and `d'⁰, d'¹`, we get `ker d⁰ ≃+ ker d'⁰` (`kerEquivOfSquare`) and
`ker d¹ ⧸ im d⁰ ≃+ ker d'¹ ⧸ im d'⁰` (`h1EquivOfSquares`).
-/

@[expose] public section

noncomputable section

namespace ArithCoh.Curves

variable {C0 C1 C2 D0 D1 D2 : Type*} [AddCommGroup C0] [AddCommGroup C1] [AddCommGroup C2]
  [AddCommGroup D0] [AddCommGroup D1] [AddCommGroup D2]

/-- Kernels correspond under isomorphisms commuting with the differentials. -/
def kerEquivOfSquare (d : C0 →+ C1) (d' : D0 →+ D1) (e0 : C0 ≃+ D0) (e1 : C1 ≃+ D1)
    (s : ∀ a, e1 (d a) = d' (e0 a)) : d.ker ≃+ d'.ker where
  toFun x := ⟨e0 x, by rw [AddMonoidHom.mem_ker, ← s, x.2, map_zero]⟩
  invFun y := ⟨e0.symm y, by
    rw [AddMonoidHom.mem_ker]
    apply e1.injective
    rw [s, AddEquiv.apply_symm_apply, y.2, map_zero]⟩
  left_inv x := Subtype.ext (e0.symm_apply_apply _)
  right_inv y := Subtype.ext (e0.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add e0 _ _)

@[simp] lemma kerEquivOfSquare_coe (d : C0 →+ C1) (d' : D0 →+ D1) (e0 : C0 ≃+ D0) (e1 : C1 ≃+ D1)
    (s : ∀ a, e1 (d a) = d' (e0 a)) (x : d.ker) :
    (kerEquivOfSquare d d' e0 e1 s x : D0) = e0 x := rfl

/-- `H¹ = ker d¹ ⧸ im d⁰` corresponds under isomorphisms commuting with the differentials. -/
def h1EquivOfSquares (d0 : C0 →+ C1) (d1 : C1 →+ C2) (d0' : D0 →+ D1) (d1' : D1 →+ D2)
    (hd : ∀ a, d1 (d0 a) = 0) (hd' : ∀ a, d1' (d0' a) = 0)
    (e0 : C0 ≃+ D0) (e1 : C1 ≃+ D1) (e2 : C2 ≃+ D2)
    (s0 : ∀ a, e1 (d0 a) = d0' (e0 a)) (s1 : ∀ c, e2 (d1 c) = d1' (e1 c)) :
    (d1.ker ⧸ (d0.codRestrict _ hd).range) ≃+ (d1'.ker ⧸ (d0'.codRestrict _ hd').range) :=
  QuotientAddGroup.congr _ _ (kerEquivOfSquare d1 d1' e1 e2 s1) (by
    ext y
    simp only [AddSubgroup.mem_map, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨e0 a, Subtype.ext (s0 a).symm⟩
    · rintro ⟨b, rfl⟩
      refine ⟨_, ⟨e0.symm b, rfl⟩, Subtype.ext ?_⟩
      change e1 (d0 (e0.symm b)) = d0' b
      rw [s0, AddEquiv.apply_symm_apply])

@[simp] lemma h1EquivOfSquares_mk (d0 : C0 →+ C1) (d1 : C1 →+ C2) (d0' : D0 →+ D1)
    (d1' : D1 →+ D2) (hd : ∀ a, d1 (d0 a) = 0) (hd' : ∀ a, d1' (d0' a) = 0)
    (e0 : C0 ≃+ D0) (e1 : C1 ≃+ D1) (e2 : C2 ≃+ D2)
    (s0 : ∀ a, e1 (d0 a) = d0' (e0 a)) (s1 : ∀ c, e2 (d1 c) = d1' (e1 c)) (z : d1.ker) :
    h1EquivOfSquares d0 d1 d0' d1' hd hd' e0 e1 e2 s0 s1 (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk (kerEquivOfSquare d1 d1' e1 e2 s1 z) := rfl

end ArithCoh.Curves
