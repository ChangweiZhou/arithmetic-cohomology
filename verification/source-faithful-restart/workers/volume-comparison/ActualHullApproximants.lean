import Iut.Concrete.LocalConstruct.Hull

/-!
# The actual nonarchimedean hull-approximant families of III Remark 3.9.5(iii)-(iv)

The underlying space is the actual tensor packet of completions of a number
field. The integral structure is its maximal order and `componentVol` is the
actual normalized Haar log-volume. No prime-strip or pilot is replaced by a
scalar object. We construct the least hull from its existing arithmetic
existence proof, then define the source's families `Φ(P)` and `Ξ(P)` of regions.

Scope: one nonarchimedean packet and an admissible region. This proves actual
boundedness and nonemptiness of the `Φ(P)` family, and its union equals the hull.
It does not assert that `Ξ(P)` is nonempty, identify these region families with
the source's formal local-global quotient, supply a marked q-pilot in them,
or prove Corollary 3.12.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualHullApproximants

open LocalConstruct NumberField MeasureTheory
open scoped Pointwise

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] (p : Nat.Primes) (c : ι → Place K)

/-- The actual region forms `a·(R_I)^~` used in III3.9.5(i)-(iii). -/
def IsHull (H : Set (Tensor K (.finite p) c)) : Prop :=
  ∃ a : Tensor K (.finite p) c, IsUnit a ∧ H = a • integral p c

variable {p c}

/-- A coefficient of the least actual holomorphic hull, constructed from the
existing finite-local-field existence theorem, not given as an interface field. -/
def hullCoefficient (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : Tensor K (.finite p) c :=
  Classical.choose (exists_leastHull_finite p c hP)

theorem hullCoefficient_spec (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) :
    IsUnit (hullCoefficient P hP) ∧ P ⊆ hullCoefficient P hP • integral p c ∧
      ∀ b : Tensor K (.finite p) c, IsUnit b → P ⊆ b • integral p c →
        hullCoefficient P hP • integral p c ⊆ b • integral p c :=
  Classical.choose_spec (exists_leastHull_finite p c hP)

/-- The least actual holomorphic hull `φ(P)`. -/
def hull (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : Set (Tensor K (.finite p) c) :=
  hullCoefficient P hP • integral p c

theorem hull_isHull (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : IsHull p c (hull P hP) :=
  ⟨hullCoefficient P hP, (hullCoefficient_spec P hP).1, rfl⟩

theorem subset_hull (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : P ⊆ hull P hP :=
  (hullCoefficient_spec P hP).2.1

theorem hull_subset {P H : Set (Tensor K (.finite p) c)}
    (hP : P ∈ admissible (.finite p) c) (hH : IsHull p c H) (hPH : P ⊆ H) :
    hull P hP ⊆ H := by
  obtain ⟨b, hb, rfl⟩ := hH
  exact (hullCoefficient_spec P hP).2.2 b hb hPH

theorem hull_admissible (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : hull P hP ∈ admissible (.finite p) c :=
  smul_integral_admissible _ (hullCoefficient_spec P hP).1

/-- Monotonicity for actual admissible regions, rather than only hull coefficients. -/
theorem componentVol_mono_admissible {P Q : Set (Tensor K (.finite p) c)}
    (hP : P ∈ admissible (.finite p) c) (hQ : Q ∈ admissible (.finite p) c)
    (hPQ : P ⊆ Q) : componentVol (.finite p) c P ≤ componentVol (.finite p) c Q := by
  unfold componentVol
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Real.log_le_log (div_pos (ENNReal.toReal_pos
    (admissible_haar_pos hP).ne' (admissible_haar_lt_top hP).ne)
    (toReal_haar_integralAt_pos)) ?_
  refine div_le_div_of_nonneg_right ?_ (toReal_haar_integralAt_pos).le
  exact ENNReal.toReal_mono (admissible_haar_lt_top hQ).ne (measure_mono hPQ)

theorem componentVol_le_hull (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) :
    componentVol (.finite p) c P ≤ componentVol (.finite p) c (hull P hP) :=
  componentVol_mono_admissible hP (hull_admissible P hP) (subset_hull P hP)

/-- The source's `Φ(P)`: hulls contained in `φ(P)` whose volumes are at least that of P. -/
def Phi (P : Set (Tensor K (.finite p) c)) (hP : P ∈ admissible (.finite p) c) :
    Set (Set (Tensor K (.finite p) c)) :=
  {H | IsHull p c H ∧ H ⊆ hull P hP ∧
    componentVol (.finite p) c P ≤ componentVol (.finite p) c H}

/-- The source's `Ξ(P)`: exact-volume hull approximants. Nonemptiness is not assumed. -/
def Xi (P : Set (Tensor K (.finite p) c)) (hP : P ∈ admissible (.finite p) c) :
    Set (Set (Tensor K (.finite p) c)) :=
  {H | IsHull p c H ∧ H ⊆ hull P hP ∧
    componentVol (.finite p) c H = componentVol (.finite p) c P}

theorem hull_mem_Phi (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : hull P hP ∈ Phi P hP :=
  ⟨hull_isHull P hP, Set.Subset.rfl, componentVol_le_hull P hP⟩

theorem Phi_nonempty (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : (Phi P hP).Nonempty :=
  ⟨hull P hP, hull_mem_Phi P hP⟩

theorem Xi_subset_Phi (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : Xi P hP ⊆ Phi P hP := by
  intro H hH
  exact ⟨hH.1, hH.2.1, hH.2.2.ge⟩

/-- The upper volume bound in the source definition follows from the actual hull inclusion. -/
theorem Phi_volume_bounds {P H : Set (Tensor K (.finite p) c)}
    (hP : P ∈ admissible (.finite p) c) (hH : H ∈ Phi P hP) :
    componentVol (.finite p) c P ≤ componentVol (.finite p) c H ∧
      componentVol (.finite p) c H ≤ componentVol (.finite p) c (hull P hP) := by
  refine ⟨hH.2.2, ?_⟩
  obtain ⟨a, ha, rfl⟩ := hH.1
  exact componentVol_mono_admissible (smul_integral_admissible a ha)
    (hull_admissible P hP) hH.2.1

/-- III3.9.5(iv): the union of all `Φ(P)` is exactly `φ(P)`, on actual tensor regions. -/
theorem sUnion_Phi_eq_hull (P : Set (Tensor K (.finite p) c))
    (hP : P ∈ admissible (.finite p) c) : ⋃₀ Phi P hP = hull P hP := by
  apply Set.Subset.antisymm
  · rintro x ⟨H, hH, hx⟩
    exact hH.2.1 hx
  · intro x hx
    exact ⟨hull P hP, hull_mem_Phi P hP, hx⟩

end Iut.SourceFaithful.ActualHullApproximants
