import Iut.Concrete.LocalConstruct.Hull

/-!
# Native local trivializations are absorbed by actual holomorphic hulls

Source: IUT III, Remark 3.9.5(vii), (Ob7)--(Ob9), pp.135--139,
and Remark 3.12.2(v), pp.194--195. The latter identifies two distinct
operations: holomorphic hulls absorb local `O^×` trivializations, and
log-volume compatibility absorbs the choice of a logarithmic conjugate.

This file proves the FIRST operation on actual finite nonarchimedean tensor
packets, using the actual integral closure `(R_I)^~` already constructed in
`Iut.Concrete.LocalConstruct`. The ambiguity is all units of that maximal
order, not a scalar surrogate for a prime-strip. Every containing hull is
unchanged by saturation under these units; in particular its actual
normalized Haar log-volume is unchanged.

Scope: the native nonarchimedean arithmetic substep. This does not identify
maximal-order units with every Galois/Ism indeterminacy, build the source's
formal local-global quotient, transport a hull across a log-link, or prove
SHE/the fixed q-pilot membership. No comparison conclusion is assumed.
-/

noncomputable section

namespace Iut.SourceFaithful.ActualHolomorphicUnitAbsorption

open LocalConstruct NumberField
open scoped Pointwise

universe u

variable {K : Type u} [Field K] [NumberField K]
variable {ι : Type} [Fintype ι] (p : Nat.Primes) (c : ι → Place K)

/-- The actual maximal order in the native tensor packet. -/
abbrev MaximalOrder := integralClosure ℤ_[p] (Tensor K (.finite p) c)

/-- Multiplication coefficient of an actual maximal-order unit. -/
def coefficient (u : (MaximalOrder p c)ˣ) : Tensor K (.finite p) c :=
  ((u : MaximalOrder p c) : Tensor K (.finite p) c)

@[simp] theorem coefficient_one : coefficient p c 1 = 1 := rfl

@[simp] theorem coefficient_mul (u v : (MaximalOrder p c)ˣ) :
    coefficient p c (u * v) = coefficient p c u * coefficient p c v := rfl

theorem coefficient_mem_integral (u : (MaximalOrder p c)ˣ) :
    coefficient p c u ∈ integral p c := (u : MaximalOrder p c).2

@[simp] theorem coefficient_inv_mul (u : (MaximalOrder p c)ˣ) :
    coefficient p c u⁻¹ * coefficient p c u = 1 := by
  rw [← coefficient_mul, inv_mul_cancel, coefficient_one]

@[simp] theorem coefficient_mul_inv (u : (MaximalOrder p c)ˣ) :
    coefficient p c u * coefficient p c u⁻¹ = 1 := by
  rw [← coefficient_mul, mul_inv_cancel, coefficient_one]

/-- Native maximal-order units preserve the entire integral structure. -/
theorem unit_smul_integral (u : (MaximalOrder p c)ˣ) :
    coefficient p c u • integral p c = integral p c := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mul_mem_integral p c (coefficient_mem_integral p c u) hy
  · intro hx
    refine ⟨coefficient p c u⁻¹ * x,
      mul_mem_integral p c (coefficient_mem_integral p c u⁻¹) hx, ?_⟩
    change coefficient p c u * (coefficient p c u⁻¹ * x) = x
    rw [← mul_assoc, coefficient_mul_inv, one_mul]

/-- The same unit ambiguity preserves every actual holomorphic hull. -/
theorem unit_smul_hull (u : (MaximalOrder p c)ˣ)
    (a : Tensor K (.finite p) c) :
    coefficient p c u • (a • integral p c) = a • integral p c := by
  rw [smul_comm, unit_smul_integral]

/-- Changing a local trivialization changes its coefficient, not its hull. -/
theorem unit_mul_coefficient_hull (u : (MaximalOrder p c)ˣ)
    (a : Tensor K (.finite p) c) :
    (coefficient p c u * a) • integral p c = a • integral p c := by
  rw [mul_smul, unit_smul_hull]

/-- All local trivializations of an actual tensor region, before taking a hull. -/
def unitSaturation (U : Set (Tensor K (.finite p) c)) :
    Set (Tensor K (.finite p) c) :=
  ⋃ u : (MaximalOrder p c)ˣ, coefficient p c u • U

theorem subset_unitSaturation (U : Set (Tensor K (.finite p) c)) :
    U ⊆ unitSaturation p c U := by
  intro x hx
  apply Set.mem_iUnion.mpr
  refine ⟨1, ?_⟩
  simpa only [coefficient_one, one_smul] using hx

/-- Exact absorption: unit saturation leaves the collection of containing
holomorphic hulls unchanged. This is stronger than only equality of volumes. -/
theorem unitSaturation_subset_hull_iff (U : Set (Tensor K (.finite p) c))
    (a : Tensor K (.finite p) c) :
    unitSaturation p c U ⊆ a • integral p c ↔ U ⊆ a • integral p c := by
  constructor
  · intro h
    exact (subset_unitSaturation p c U).trans h
  · intro h x hx
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hx
    rw [← unit_smul_hull p c u a]
    exact Set.smul_set_mono h hu

/-- The hull itself is already saturated under all native local unit choices. -/
theorem unitSaturation_hull (a : Tensor K (.finite p) c) :
    unitSaturation p c (a • integral p c) = a • integral p c := by
  apply Set.Subset.antisymm
  · exact (unitSaturation_subset_hull_iff p c _ a).2 subset_rfl
  · exact subset_unitSaturation p c _

/-- The source's actual least-hull existence theorem therefore applies to
unit-saturated data with the SAME least hull, without any new numerical premise. -/
theorem exists_common_leastHull {U : Set (Tensor K (.finite p) c)}
    (hU : U ∈ admissible (.finite p) c) :
    ∃ a : Tensor K (.finite p) c, IsUnit a ∧
      U ⊆ a • integral p c ∧ unitSaturation p c U ⊆ a • integral p c ∧
      ∀ b : Tensor K (.finite p) c, IsUnit b →
        (U ⊆ b • integral p c ∨ unitSaturation p c U ⊆ b • integral p c) →
        a • integral p c ⊆ b • integral p c := by
  obtain ⟨a, ha, hUa, hmin⟩ := exists_leastHull_finite p c hU
  refine ⟨a, ha, hUa, (unitSaturation_subset_hull_iff p c U a).2 hUa,
    fun b hb hUb => hmin b hb ?_⟩
  exact hUb.elim id ((unitSaturation_subset_hull_iff p c U b).1)

/-- The actual Haar log-volume agrees exactly, for every native unit choice. -/
theorem componentVol_unit_hull (u : (MaximalOrder p c)ˣ)
    (a : Tensor K (.finite p) c) :
    componentVol (.finite p) c (coefficient p c u • (a • integral p c)) =
      componentVol (.finite p) c (a • integral p c) := by
  rw [unit_smul_hull]

/-- Nor does retaining every native local trivialization change the hull volume. -/
theorem componentVol_unitSaturation_hull (a : Tensor K (.finite p) c) :
    componentVol (.finite p) c (unitSaturation p c (a • integral p c)) =
      componentVol (.finite p) c (a • integral p c) := by
  rw [unitSaturation_hull]

/-- A genuine norm-one unit in a local-field factor gives an actual unit
of the tensor maximal order. No Galois invariants or torsion quotients are
substituted for the prequotient local unit. -/
def factorIntegralUnit (j : ι) (w : FinitePlace K) (h : c j = Place.finite w)
    (u : (completionAt K w)ˣ) (hu : ‖(u : completionAt K w)‖ = 1) :
    (MaximalOrder p c)ˣ where
  val := ⟨incl p c j w h (u : completionAt K w),
    incl_mem_integral p c j w h _ hu.le⟩
  inv := ⟨incl p c j w h ((u⁻¹ : (completionAt K w)ˣ) : completionAt K w),
    incl_mem_integral p c j w h _ (by
      simp only [Units.val_inv_eq_inv_val, norm_inv, hu, inv_one, le_refl])⟩
  val_inv := by
    apply Subtype.ext
    change incl p c j w h (u : completionAt K w) *
      incl p c j w h ((u⁻¹ : (completionAt K w)ˣ) : completionAt K w) = 1
    rw [← map_mul]
    simp
  inv_val := by
    apply Subtype.ext
    change incl p c j w h ((u⁻¹ : (completionAt K w)ˣ) : completionAt K w) *
      incl p c j w h (u : completionAt K w) = 1
    rw [← map_mul]
    simp

@[simp] theorem coefficient_factorIntegralUnit
    (j : ι) (w : FinitePlace K) (h : c j = Place.finite w)
    (u : (completionAt K w)ˣ) (hu : ‖(u : completionAt K w)‖ = 1) :
    coefficient p c (factorIntegralUnit p c j w h u hu) =
      incl p c j w h (u : completionAt K w) := rfl

/-- Thus the source's actual factorwise `O_v^×` trivializations are absorbed,
not only an abstractly specified scalar action. -/
theorem factorUnit_smul_hull
    (j : ι) (w : FinitePlace K) (h : c j = Place.finite w)
    (u : (completionAt K w)ˣ) (hu : ‖(u : completionAt K w)‖ = 1)
    (a : Tensor K (.finite p) c) :
    incl p c j w h (u : completionAt K w) • (a • integral p c) =
      a • integral p c :=
  unit_smul_hull p c (factorIntegralUnit p c j w h u hu) a

/-- Consequently the normalized packet volume is independent of each
genuine local factor-unit trivialization. -/
theorem componentVol_factorUnit_hull
    (j : ι) (w : FinitePlace K) (h : c j = Place.finite w)
    (u : (completionAt K w)ˣ) (hu : ‖(u : completionAt K w)‖ = 1)
    (a : Tensor K (.finite p) c) :
    componentVol (.finite p) c
        (incl p c j w h (u : completionAt K w) • (a • integral p c)) =
      componentVol (.finite p) c (a • integral p c) := by
  rw [factorUnit_smul_hull p c j w h u hu a]

/-- An actual tensor algebra automorphism restricts to its actual maximal
order. Integrality is transported directly; no implicit scalar-tower
identification is used. -/
def maximalOrderMap
    (σ : Tensor K (.finite p) c ≃ₐ[ℚ_[p]] Tensor K (.finite p) c) :
    MaximalOrder p c →+* MaximalOrder p c where
  toFun x := ⟨σ (x : Tensor K (.finite p) c),
    IsIntegral.map_of_comp_eq (RingHom.id ℤ_[p]) σ.toRingHom
      (RingHom.ext fun r => (σ.commutes (r : ℚ_[p])).symm) x.2⟩
  map_zero' := by apply Subtype.ext; exact map_zero σ
  map_one' := by apply Subtype.ext; exact map_one σ
  map_add' x y := by
    apply Subtype.ext
    exact map_add σ (x : Tensor K (.finite p) c) (y : Tensor K (.finite p) c)
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul σ (x : Tensor K (.finite p) c) (y : Tensor K (.finite p) c)

/-- Actual `Q_p`-algebra automorphisms transport integral-closure units
functorially, including Galois-induced algebraic automorphisms. -/
def unitTransport (σ : Tensor K (.finite p) c ≃ₐ[ℚ_[p]] Tensor K (.finite p) c) :
    (MaximalOrder p c)ˣ →* (MaximalOrder p c)ˣ :=
  Units.map (maximalOrderMap p c σ).toMonoidHom

@[simp] theorem coefficient_unitTransport
    (σ : Tensor K (.finite p) c ≃ₐ[ℚ_[p]] Tensor K (.finite p) c)
    (u : (MaximalOrder p c)ˣ) :
    coefficient p c (unitTransport p c σ u) = σ (coefficient p c u) := rfl

@[simp] theorem unitTransport_symm
    (σ : Tensor K (.finite p) c ≃ₐ[ℚ_[p]] Tensor K (.finite p) c)
    (u : (MaximalOrder p c)ˣ) :
    unitTransport p c σ (unitTransport p c σ.symm u) = u := by
  apply Units.ext
  apply Subtype.ext
  change σ (σ.symm (coefficient p c u)) = coefficient p c u
  exact σ.apply_symm_apply _

/-- The whole native-unit saturation, not merely its volume, is covariant
under actual tensor algebra automorphisms. -/
theorem image_unitSaturation
    (σ : Tensor K (.finite p) c ≃ₐ[ℚ_[p]] Tensor K (.finite p) c)
    (U : Set (Tensor K (.finite p) c)) :
    σ '' unitSaturation p c U = unitSaturation p c (σ '' U) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
    apply Set.mem_iUnion.mpr
    refine ⟨unitTransport p c σ u, σ z, ⟨z, hz, rfl⟩, ?_⟩
    change coefficient p c (unitTransport p c σ u) * σ z =
      σ (coefficient p c u * z)
    rw [coefficient_unitTransport, map_mul]
  · intro hx
    obtain ⟨u, y, ⟨z, hz, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hx
    refine ⟨coefficient p c (unitTransport p c σ.symm u) * z, ?_, ?_⟩
    · apply Set.mem_iUnion.mpr
      exact ⟨unitTransport p c σ.symm u, z, hz, rfl⟩
    · change σ (coefficient p c (unitTransport p c σ.symm u) * z) =
        coefficient p c u * σ z
      rw [map_mul, ← coefficient_unitTransport, unitTransport_symm]

end Iut.SourceFaithful.ActualHolomorphicUnitAbsorption
