module

public import RequestProject.Lattice.TraceLattice

/-!
# Finite character duality (C.10, torsion part)

* The Pontryagin dual `T^∧ = Hom(T, ℝ/ℤ)` of a finite abelian group `T` is in bijection with the
  complex characters of `T`, hence has exactly `#T` elements.
* **C.10 (torsion part)**: the finite part `B₁/B₀ = coker ι` of `H¹_cmp(X, L)` and the torsion
  `coker ι^∨` of `H¹(X, L^⋆)` (C.04) are dual finite groups of the same order: for `ι` given by a
  nonsingular integer matrix `A`, `#(coker A)^∧ = #coker Aᵀ = |det A|`.

AUDIT NOTE: `compact_discrete_torsion_duality` is only an equality of orders.  The actual group
isomorphism `Hom(coker A, ℝ/ℤ) ≃+ coker Aᵀ` is `ArithCoh.matrix_torsion_character_equiv`
(`RequestProject/Arith/MatrixDuality.lean`), and the general form with an explicit perfect pairing
is `ArithCoh.torsion_character_equiv` / `ArithCoh.torsionPairing_eq`
(`RequestProject/Arith/TorsionDuality.lean`).
-/

@[expose] public section

noncomputable section

open AddCircle

namespace ArithCoh

/-- `toCircle : ℝ/ℤ → S¹` is surjective. -/
lemma toCircle_surjective_one (z : Circle) : ∃ a : AddCircle (1 : ℝ), a.toCircle = z := by
  obtain ⟨θ, -, hθ⟩ := Circle.surjOn_exp_neg_pi_pi (Set.mem_univ z)
  refine ⟨((θ / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [toCircle_apply_mk, ← hθ]
  congr 1
  field_simp

/-- An `ℝ/ℤ`-valued character, viewed as a complex character `t ↦ e^{2πi f(t)}`. -/
def charToComplex {T : Type*} [AddCommGroup T] (f : T →+ AddCircle (1 : ℝ)) : AddChar T ℂ where
  toFun t := ((f t).toCircle : ℂ)
  map_zero_eq_one' := by simp [toCircle_zero]
  map_add_eq_mul' a b := by simp [toCircle_add]

/-- For finite `T`, `ℝ/ℤ`-valued characters and complex characters correspond bijectively. -/
theorem charToComplex_bijective {T : Type*} [AddCommGroup T] [Finite T] :
    Function.Bijective (charToComplex (T := T)) := by
  constructor
  · intro f g h
    ext t
    have := congrArg (fun ψ : AddChar T ℂ => ψ t) h
    simp only [charToComplex, AddChar.coe_mk] at this
    exact injective_toCircle one_ne_zero (Circle.coe_injective this)
  · intro ψ
    have hz : ∀ t, ∃ a : AddCircle (1 : ℝ), (a.toCircle : ℂ) = ψ t := by
      intro t
      obtain ⟨a, ha⟩ :=
        toCircle_surjective_one ⟨ψ t, by simp [Submonoid.unitSphere, AddChar.norm_apply]⟩
      exact ⟨a, by rw [ha]⟩
    choose a ha using hz
    refine ⟨{ toFun := a, map_zero' := ?_, map_add' := ?_ }, ?_⟩
    · apply injective_toCircle one_ne_zero
      apply Circle.coe_injective
      rw [ha]; simp [toCircle_zero]
    · intro x y
      apply injective_toCircle one_ne_zero
      apply Circle.coe_injective
      rw [toCircle_add, Circle.coe_mul, ha, ha, ha, AddChar.map_add_eq_mul]
    · ext t; simp [charToComplex, ha]

/-- **Finite character duality.** A finite abelian group `T` has exactly `#T` characters
`T → ℝ/ℤ`. -/
theorem card_characters {T : Type*} [AddCommGroup T] [Finite T] :
    Nat.card (T →+ AddCircle (1 : ℝ)) = Nat.card T := by
  haveI := Fintype.ofFinite T
  rw [Nat.card_eq_of_bijective _ charToComplex_bijective, Nat.card_eq_fintype_card,
    AddChar.card_eq, Nat.card_eq_fintype_card]

/-- **C.10 (torsion part).** Let the saturation map `ι : B₀ → B₁` be given by a nonsingular
integer matrix `A`. Then the finite part `B₁/B₀ = coker A` of `H¹_cmp(X, L)` is finite, and its
character group has the same order as the torsion `coker Aᵀ = coker ι^∨` of `H¹(X, L^⋆)`,
namely `|det A|`. -/
theorem compact_discrete_torsion_duality {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) (h : A.det ≠ 0) :
    Finite ((n → ℤ) ⧸ LinearMap.range A.mulVecLin) ∧
    Nat.card (((n → ℤ) ⧸ LinearMap.range A.mulVecLin) →+ AddCircle (1 : ℝ)) =
      Nat.card ((n → ℤ) ⧸ LinearMap.range A.transpose.mulVecLin) ∧
    Nat.card ((n → ℤ) ⧸ LinearMap.range A.transpose.mulVecLin) = A.det.natAbs := by
  obtain ⟨h1, h2⟩ := uct_torsion_card A h
  have hfin : Finite ((n → ℤ) ⧸ LinearMap.range A.mulVecLin) :=
    Nat.finite_of_card_ne_zero (by rw [h2]; exact Int.natAbs_ne_zero.2 h)
  refine ⟨hfin, ?_, by rw [h1, h2]⟩
  rw [card_characters, h1]

end ArithCoh
