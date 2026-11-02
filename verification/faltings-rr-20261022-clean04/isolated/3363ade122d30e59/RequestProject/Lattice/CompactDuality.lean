module

public import RequestProject.Lattice.Defs
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Characters of tori and compact–discrete duality (C.01, second part; C.10, torus part)

* Every continuous additive character `χ : E → ℝ/ℤ` of a real normed space is
  `x ↦ ℓ(x) mod ℤ` for a unique continuous linear functional `ℓ` (lifting through the covering
  map `ℝ → ℝ/ℤ`, using that `E` is simply connected).
* Consequently the continuous characters of the torus `V/Λ` (for a full lattice `Λ` of a
  Euclidean space `V`) are in canonical bijection with the dual lattice `Λ^#`:
  `(M_∞/M)^∧ ≅ M^†`.
* **C.10 (torus part)**: `H²_cmp(X, L) = F_∞/F` has character group `F^# = H⁰(X, L^⋆)` (the latter
  by C.04), and the torus factor `A_∞/A` of `H¹_cmp` has character group `A^#`, the free part of
  `H¹(X, L^⋆)`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh

/-- Every continuous additive character `χ : E → ℝ/ℤ` of a real normed space lifts uniquely to a
continuous linear functional: `χ x = ℓ x mod ℤ`. -/
theorem character_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : E →+ AddCircle (1 : ℝ)) (hχ : Continuous χ) :
    ∃! ℓ : E →L[ℝ] ℝ, ∀ x, χ x = (ℓ x : AddCircle (1 : ℝ)) := by
  have cov := AddCircle.isCoveringMap_coe (𝕜 := ℝ) 1
  let f : C(E, AddCircle (1 : ℝ)) := ⟨χ, hχ⟩
  obtain ⟨F, ⟨hF0, hFl⟩, huniq⟩ := cov.existsUnique_continuousMap_lifts f 0 0 (by simp [f])
  have hFx : ∀ x, ((F x : ℝ) : AddCircle (1 : ℝ)) = χ x := fun x => congrFun hFl x
  have hadd : ∀ x y, F (x + y) = F x + F y := by
    intro x y
    let Fy : C(E, ℝ) := ⟨fun x => F (x + y) - F y, by fun_prop⟩
    have h := huniq Fy ⟨by simp [Fy], by
      funext x
      simp only [Function.comp_apply, ContinuousMap.coe_mk, Fy, f, QuotientAddGroup.mk_sub]
      rw [hFx, hFx, map_add]; abel⟩
    have := congrArg (fun G : C(E, ℝ) => G x) h
    simp only [ContinuousMap.coe_mk, Fy] at this
    linarith
  let Fh : E →+ ℝ := { toFun := F, map_zero' := hF0, map_add' := hadd }
  let ℓ := Fh.toRealLinearMap F.continuous
  refine ⟨ℓ, fun x => (hFx x).symm, fun ℓ' hℓ' => ?_⟩
  have h := huniq ⟨ℓ', ℓ'.continuous⟩ ⟨by simp, by funext x; exact (hℓ' x).symm⟩
  ext x
  have := congrArg (fun G : C(E, ℝ) => G x) h
  simpa [ℓ, Fh] using this

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The continuous characters of `V` trivial on `Λ`, i.e. the characters of the torus `V/Λ`. -/
def TorusCharacters (Λ : Submodule ℤ V) : Type _ :=
  {χ : V →+ AddCircle (1 : ℝ) // Continuous χ ∧ ∀ x ∈ Λ, χ x = 0}

/-- The character `x ↦ ⟪y, x⟫ mod ℤ` attached to `y ∈ V`. -/
def innerCharacter (y : V) : V →+ AddCircle (1 : ℝ) :=
  (QuotientAddGroup.mk' _).comp (innerₛₗ ℝ y).toAddMonoidHom

omit [FiniteDimensional ℝ V] in
lemma innerCharacter_apply (y x : V) :
    innerCharacter y x = ((inner ℝ y x : ℝ) : AddCircle (1 : ℝ)) := rfl

omit [FiniteDimensional ℝ V] in
lemma continuous_innerCharacter (y : V) : Continuous (innerCharacter y) :=
  (AddCircle.continuous_mk' 1).comp (continuous_const.inner continuous_id)

omit [FiniteDimensional ℝ V] in
lemma innerCharacter_vanishes_iff (Λ : Submodule ℤ V) (y : V) :
    (∀ x ∈ Λ, innerCharacter y x = 0) ↔ y ∈ dualLattice Λ := by
  rw [mem_dualLattice]
  refine forall₂_congr fun x _ => ?_
  rw [innerCharacter_apply, AddCircle.coe_eq_zero_iff, real_inner_comm]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, by simpa using hn.symm⟩

/-- **C.01 (second part) / C.10 (torus part).** The character group of the torus `V/Λ` is the
dual lattice: `(V/Λ)^∧ ≅ Λ^#`, via `y ↦ (x ↦ ⟪y, x⟫ mod ℤ)`. In particular
`H²_cmp(X, L)^∧ = (F_∞/F)^∧ ≅ F^# = H⁰(X, L^⋆)`, and the torus factor `A_∞/A` of `H¹_cmp(X, L)`
has character group `A^#`, the free quotient of `H¹(X, L^⋆)`. -/
def torusCharactersEquiv (Λ : Submodule ℤ V) : TorusCharacters Λ ≃ dualLattice Λ where
  toFun χ := ⟨(InnerProductSpace.toDual ℝ V).symm
      (Classical.choose (character_lift χ.1 χ.2.1)), by
    rw [← innerCharacter_vanishes_iff]
    intro x hx
    have hspec := (Classical.choose_spec (character_lift χ.1 χ.2.1)).1 x
    rw [innerCharacter_apply, InnerProductSpace.toDual_symm_apply, ← hspec]
    exact χ.2.2 x hx⟩
  invFun y := ⟨innerCharacter (y : V), continuous_innerCharacter (y : V),
    (innerCharacter_vanishes_iff Λ (y : V)).2 y.2⟩
  left_inv χ := by
    apply Subtype.ext
    ext x
    have hspec := (Classical.choose_spec (character_lift χ.1 χ.2.1)).1 x
    simp only
    rw [innerCharacter_apply, InnerProductSpace.toDual_symm_apply, ← hspec]
  right_inv y := by
    apply Subtype.ext
    simp only
    have huniq := (Classical.choose_spec (character_lift (innerCharacter (y : V))
      (continuous_innerCharacter _))).2
    have : Classical.choose (character_lift (innerCharacter (y : V))
        (continuous_innerCharacter _)) = InnerProductSpace.toDual ℝ V y :=
      (huniq _ (fun x => by rw [innerCharacter_apply, InnerProductSpace.toDual_apply_apply])).symm
    rw [this, LinearIsometryEquiv.symm_apply_apply]

/-- **C.10 (degree zero).** `H⁰_cmp(X, L) = 0`, so its character group is trivial, matching
`H²(X, L^⋆) = 0`: the dual of the trivial group is trivial. -/
theorem characters_of_trivial (χ : Unit →+ AddCircle (1 : ℝ)) : χ = 0 := by
  ext u; cases u; exact χ.map_zero

end ArithCoh
