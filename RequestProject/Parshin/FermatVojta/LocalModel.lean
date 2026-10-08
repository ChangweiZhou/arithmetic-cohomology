import RequestProject.Parshin.FermatVojta.CoverGeometry
import RequestProject.Parshin.FermatVojta.OrderLattice

set_option autoImplicit false

noncomputable section

namespace ArithCoh.Parshin.FermatVojta

/-!
An actual affine Fermat point in the tame Kummer chart. The equation for the
second coordinate is supplied explicitly; existence of that root by Hensel's
lemma, and existence of an unramified Kummer extension with an integral power
basis, are separate geometric inputs. The coordinate order and its quotient
index are conclusions from those equations and the chosen power basis.
-/

section Point

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {p : ℕ} (α : S) (a y₀ π : R) (N : ℕ)

/-- The scaled Kummer coordinate. -/
def scaledKummerElement : S := algebraMap R S (π ^ N) * α

theorem scaledKummerElement_pow (hα : α ^ p = algebraMap R S a) :
    scaledKummerElement α π N ^ p = algebraMap R S (π ^ (N * p) * a) := by
  simp [scaledKummerElement, mul_pow, hα, ← pow_mul]

/-- A Fermat point constructed from the Kummer equation and the supplied
Hensel-root equation over the base ring. -/
def tameKummerPoint (hα : α ^ p = algebraMap R S a)
    (hy₀ : y₀ ^ p = 1 - π ^ (N * p) * a) : AffineFermat S p :=
  ⟨(scaledKummerElement α π N, algebraMap R S y₀), by
    rw [scaledKummerElement_pow α a π N hα, ← map_pow, hy₀, ← map_add]
    simp⟩

@[simp] theorem tameKummerPoint_first (hα : α ^ p = algebraMap R S a)
    (hy₀ : y₀ ^ p = 1 - π ^ (N * p) * a) :
    (tameKummerPoint α a y₀ π N hα hy₀).val.1 = scaledKummerElement α π N := rfl

@[simp] theorem tameKummerPoint_second (hα : α ^ p = algebraMap R S a)
    (hy₀ : y₀ ^ p = 1 - π ^ (N * p) * a) :
    (tameKummerPoint α a y₀ π N hα hy₀).val.2 = algebraMap R S y₀ := rfl

/-- The cover parameter is the prescribed base-ring element. -/
theorem tameKummerPoint_parameter (hα : α ^ p = algebraMap R S a)
    (hy₀ : y₀ ^ p = 1 - π ^ (N * p) * a) :
    coverParameter (tameKummerPoint α a y₀ π N hα hy₀) =
      algebraMap R S (π ^ (N * p) * a) :=
  scaledKummerElement_pow α a π N hα

/-- The coordinate order of an actual affine point. -/
def affineCoordinateOrder (P : AffineFermat S p) : Subalgebra R S :=
  Algebra.adjoin R {P.val.1, P.val.2}

/-- Adjoining a base-ring coordinate creates no additional order generator. -/
theorem adjoin_pair_algebraMap (β : S) (y : R) :
    Algebra.adjoin R {β, algebraMap R S y} = Algebra.adjoin R {β} := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Algebra.subset_adjoin rfl
    · exact (Algebra.adjoin R {β}).algebraMap_mem y
  · apply Algebra.adjoin_mono
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rw [hx]
    exact Set.mem_insert β _

/-- The actual two-coordinate point order is the computed scaled monogenic order. -/
theorem tameKummerPoint_coordinateOrder (hα : α ^ p = algebraMap R S a)
    (hy₀ : y₀ ^ p = 1 - π ^ (N * p) * a) :
    affineCoordinateOrder (R := R) (tameKummerPoint α a y₀ π N hα hy₀) =
      Algebra.adjoin R {scaledKummerElement α π N} :=
  adjoin_pair_algebraMap (scaledKummerElement α π N) y₀

end Point

section Index

variable {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [Algebra R S] {p : ℕ}
  (b : Module.Basis (Fin p) R S) (α : S) (a y₀ π : R) (N : ℕ)

/-- Length of the actual Fermat point-coordinate order quotient. -/
theorem length_tameKummerPoint_coordinateOrder (hπ : Irreducible π) (hp : 0 < p)
    (hb : ∀ i : Fin p, b i = α ^ i.val)
    (hα : α ^ p = algebraMap R S a)
    (hy₀ : y₀ ^ p = 1 - π ^ (N * p) * a) :
    Module.length R
      (S ⧸ (affineCoordinateOrder (R := R)
        (tameKummerPoint α a y₀ π N hα hy₀)).toSubmodule) =
      ((N * p * (p - 1) / 2 : ℕ) : ℕ∞) := by
  rw [tameKummerPoint_coordinateOrder]
  exact length_scaledAdjoin b α a π N hπ hp hb hα

/-- Cardinality of the same actual point-coordinate order quotient. -/
theorem natCard_tameKummerPoint_coordinateOrder
    [Finite (IsLocalRing.ResidueField R)] (hπ : Irreducible π) (hp : 0 < p)
    (hb : ∀ i : Fin p, b i = α ^ i.val)
    (hα : α ^ p = algebraMap R S a)
    (hy₀ : y₀ ^ p = 1 - π ^ (N * p) * a) :
    Nat.card
      (S ⧸ (affineCoordinateOrder (R := R)
        (tameKummerPoint α a y₀ π N hα hy₀)).toSubmodule) =
      Nat.card (IsLocalRing.ResidueField R) ^ (N * p * (p - 1) / 2) := by
  rw [tameKummerPoint_coordinateOrder]
  exact natCard_scaledAdjoin b α a π N hπ hp hb hα

end Index

end ArithCoh.Parshin.FermatVojta
