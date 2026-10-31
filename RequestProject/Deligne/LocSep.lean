import RequestProject.Deligne.LocKaehlerDual
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-!
# A06 M10a: generic étaleness of a monogenic algebra with the Jacobian condition

For `T` a domain with fraction field `K` (char 0), compatible derivations `d_T`, `d_K`, and
`B = T[X]/(f)` with `α f'(θ) + β f^d(θ) = 1`:
* `squarefree_of_jacobian`: over `K` the Jacobian condition forces `f` squarefree (a square factor
  `g²` divides both `f'` and `f^d`, hence `g` is a unit mod `f`, hence a unit);
* **`exists_mul_derivative_eq`**: `v f'(θ) = s` in `B` for some `0 ≠ s ∈ T` (separability over `K`,
  `PerfectField.separable_iff_squarefree`, and clearing denominators);
* `locDer_compat`: `d/dX` commutes with maps between localizations of `k[X]`.
-/

noncomputable section
open Polynomial
universe u
namespace ArithCoh.Deligne.A06.MK

section sep
variable {k : Type u} [Field k]
  {T : Type u} [CommRing T] [IsDomain T] [Algebra k T]
  {K : Type u} [Field K] [Algebra T K] [IsFractionRing T K] [Algebra k K] [IsScalarTower k T K]
  (dT : Derivation k T T) (dK : Derivation k K K)
  (hc : ∀ t, algebraMap T K (dT t) = dK (algebraMap T K t))

omit [IsDomain T] [IsFractionRing T K] [IsScalarTower k T K] in
include hc in
lemma map_mc (g : T[X]) : (mc dT g).map (algebraMap T K) = mc dK (g.map (algebraMap T K)) := by
  ext i; simp [coeff_map, hc]

/-- The Jacobian condition forces `F` squarefree (the derivation kills a square factor twice). -/
theorem squarefree_of_jacobian {F : K[X]} {α β : AdjoinRoot F}
    (h : α * AdjoinRoot.mk F (derivative F) + β * AdjoinRoot.mk F (mc dK F) = 1) : Squarefree F := by
  rintro g ⟨q, rfl⟩
  have h1 : derivative (g * g * q) = g * (2 * derivative g * q + g * derivative q) := by
    simp only [derivative_mul]; ring
  have h2 : mc dK (g * g * q) = g * (g * mc dK q + 2 * q * mc dK g) := by
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [h1, h2, map_mul, map_mul] at h
  have hu : AdjoinRoot.mk (g * g * q) g *
      (α * AdjoinRoot.mk _ (2 * derivative g * q + g * derivative q) +
        β * AdjoinRoot.mk _ (g * mc dK q + 2 * q * mc dK g)) = 1 := by
    rw [← h]; ring
  obtain ⟨w, hw⟩ := AdjoinRoot.mk_surjective (α * AdjoinRoot.mk (g * g * q) (2 * derivative g * q + g * derivative q) +
        β * AdjoinRoot.mk _ (g * mc dK q + 2 * q * mc dK g))
  rw [← hw, ← map_mul, ← map_one (AdjoinRoot.mk (g * g * q)), AdjoinRoot.mk_eq_mk] at hu
  have : g ∣ g * w - 1 := dvd_trans ⟨g * q, by ring⟩ hu
  exact isUnit_of_dvd_one ((dvd_sub_right (dvd_mul_right g w)).mp this)

variable [CharZero K]

include hc in
/-- **Generic étaleness from the Jacobian condition**: `f'(θ)` divides a nonzero constant. -/
theorem exists_mul_derivative_eq {f : T[X]} {α β : AdjoinRoot f}
    (h : α * AdjoinRoot.mk f (derivative f) + β * AdjoinRoot.mk f (mc dT f) = 1) :
    ∃ s ∈ nonZeroDivisors T, ∃ v : AdjoinRoot f,
      v * AdjoinRoot.mk f (derivative f) = algebraMap T (AdjoinRoot f) s := by
  set F := f.map (algebraMap T K)
  let φ : AdjoinRoot f →+* AdjoinRoot F := AdjoinRoot.lift ((AdjoinRoot.of F).comp (algebraMap T K))
    (AdjoinRoot.root F) (by rw [← eval₂_map, AdjoinRoot.eval₂_root])
  have hφ : ∀ g : T[X], φ (AdjoinRoot.mk f g) = AdjoinRoot.mk F (g.map (algebraMap T K)) := fun g => by
    rw [AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.aeval_eq, aeval_def]; rfl
  have hJ := congrArg φ h
  rw [map_add, map_mul, map_mul, map_one, hφ, hφ, map_mc dT dK hc, ← derivative_map] at hJ
  obtain ⟨u, v, huv⟩ := (PerfectField.separable_iff_squarefree.mpr (squarefree_of_jacobian dK hJ))
  obtain ⟨⟨b, hb⟩, hbu⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors T) u
  obtain ⟨⟨c, hc'⟩, hcv⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors T) v
  set u0 := IsLocalization.integerNormalization (nonZeroDivisors T) u
  set v0 := IsLocalization.integerNormalization (nonZeroDivisors T) v
  have key : C c * u0 * f + C b * v0 * derivative f = C (b * c) := by
    apply Polynomial.map_injective _ (IsFractionRing.injective T K)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map]
    rw [hbu, hcv, Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_apply, map_mul, C_mul, show map (algebraMap T K) f = F from rfl]
    linear_combination (C (algebraMap T K b) * C (algebraMap T K c)) * huv
  refine ⟨b * c, mul_mem hb hc', AdjoinRoot.mk f (C b * v0), ?_⟩
  have : AdjoinRoot.mk f (C b * v0 * derivative f) = AdjoinRoot.mk f (C (b * c)) :=
    AdjoinRoot.mk_eq_mk.mpr ⟨-(C c * u0), by linear_combination key⟩
  rw [← map_mul, this, AdjoinRoot.mk_C]; rfl

end sep

section compat
variable (k : Type u) [CommRing k] {T : Type u} [CommRing T] [Algebra k T]
  [Algebra k[X] T] [IsScalarTower k k[X] T] (S : Submonoid k[X]) [IsLocalization S T]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra k[X] K] [IsScalarTower k k[X] K]
  (S' : Submonoid k[X]) [IsLocalization S' K]
  [Algebra T K] [IsScalarTower k[X] T K] [IsScalarTower k T K]

/-- `d/dX` commutes with a map of localizations of `k[X]`. -/
theorem locDer_compat (t : T) :
    algebraMap T K (locDer k S t) = locDer k S' (algebraMap T K t) := by
  have h := congrArg (KaehlerDifferential.map k k T K) (locD_eq k S t)
  rw [KaehlerDifferential.map_D, map_smul, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply, ← algebraMap_smul K] at h
  have h2 := congrArg (locKaehlerEquiv k S') h
  rw [map_smul, locKaehlerEquiv_D_X, smul_eq_mul, mul_one] at h2
  exact h2.symm

end compat

end ArithCoh.Deligne.A06.MK
