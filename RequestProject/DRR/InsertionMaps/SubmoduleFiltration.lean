module

public import RequestProject.DRR.InsertionMaps.FiltrationTwoTerm

/-!
# The exact-row producer for an actual integral submodule flag

For `A ≤ B ≤ M`, all four rows and the filtration squares are constructed
from inclusions and quotient maps. Exactness and compatibility are proved;
they are not supplied as determinant-level conclusions. No projectivity is
needed for this producer. Integral determinant frames and, when canonical
sections are requested, projectivity of the quotient terms remain explicit.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.DRR.InsertionMaps

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The actual submodule inclusion and quotient form an exact row. -/
def submoduleExactRow (N : Submodule R M) : ExactRow R N M (M ⧸ N) where
  i := N.subtype
  q := N.mkQ
  injective := N.injective_subtype
  surjective := N.mkQ_surjective
  exact := LinearMap.exact_iff.mpr (by simp)

namespace SubmoduleFiltration

variable (A B : Submodule R M) (h : A ≤ B)

/-- The small submodule, viewed inside the middle submodule. -/
abbrev inside : Submodule R B := A.comap B.subtype

/-- `0 → A → B → B/A → 0`, using the actual inclusion. -/
def smallRow : ExactRow R A B (B ⧸ inside A B) where
  i := Submodule.inclusion h
  q := (inside A B).mkQ
  injective := Submodule.inclusion_injective h
  surjective := (inside A B).mkQ_surjective
  exact := LinearMap.exact_iff.mpr (by
    rw [Submodule.ker_mkQ, Submodule.range_inclusion])

/-- The injection `B/A → M/A` induced by the actual inclusion of `B`. -/
def quotientInjection : (B ⧸ inside A B) →ₗ[R] (M ⧸ A) :=
  (inside A B).mapQ A B.subtype le_rfl

/-- The quotient `M/A → M/B` induced by the actual identity on `M`. -/
def quotientProjection : (M ⧸ A) →ₗ[R] (M ⧸ B) :=
  A.mapQ B LinearMap.id (by simpa using h)

@[simp] theorem quotientInjection_mk (b : B) :
    quotientInjection A B ((inside A B).mkQ b) = A.mkQ (b : M) := rfl

@[simp] theorem quotientProjection_mk (m : M) :
    quotientProjection A B h (A.mkQ m) = B.mkQ m := rfl

theorem quotientInjection_injective : Function.Injective (quotientInjection A B) := by
  apply LinearMap.ker_eq_bot.mp
  simp only [quotientInjection, Submodule.mapQ, Submodule.ker_liftQ,
    LinearMap.ker_comp, Submodule.ker_mkQ, inside, Submodule.mkQ_map_self]

theorem quotientProjection_surjective :
    Function.Surjective (quotientProjection A B h) := by
  intro z
  obtain ⟨m, rfl⟩ := B.mkQ_surjective z
  exact ⟨A.mkQ m, rfl⟩

theorem quotient_exact :
    Function.Exact (quotientInjection A B) (quotientProjection A B h) := by
  apply LinearMap.exact_iff.mpr
  simp only [quotientInjection, quotientProjection, Submodule.mapQ,
    Submodule.ker_liftQ, Submodule.range_liftQ,
    Submodule.ker_mkQ, LinearMap.range_comp,
    Submodule.range_subtype, LinearMap.comp_id]

/-- `0 → B/A → M/A → M/B → 0`, with all exactness proved. -/
def quotientRow : ExactRow R (B ⧸ inside A B) (M ⧸ A) (M ⧸ B) where
  i := quotientInjection A B
  q := quotientProjection A B h
  injective := quotientInjection_injective A B
  surjective := quotientProjection_surjective A B h
  exact := quotient_exact A B h

/-- The three actual module-map squares needed by the determinant
filtration theorem follow from inclusions and quotient maps. -/
theorem square : FiltrationSquare (smallRow A B h) (submoduleExactRow B)
    (quotientRow A B h) (submoduleExactRow A) where
  injection := by ext a; rfl
  middle := by ext b; rfl
  quotient := by ext m; rfl

end SubmoduleFiltration
end ArithCoh.DRR.InsertionMaps
