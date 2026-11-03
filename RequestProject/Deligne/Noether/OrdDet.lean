import Mathlib.RingTheory.OrderOfVanishing
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.Norm.Defs

/-! # Order of a determinant = colength (N12, items 1 and 3: algebraic core)

Over a PID `R` (in particular a DVR, the base of a degeneration), with Mathlib's order of
vanishing `Ring.ord R x = ℓ_R(R/x)` (`Mathlib.RingTheory.OrderOfVanishing`):

* `length_quotient_range_eq_ord_det`: for an injective endomorphism `f` of a finite free
  `R`-module `M`, `ℓ_R(M / f M) = ord_R (det f)` (Smith normal form).
* `ord_norm_eq_length`: for a finite free `R`-algebra `A` and a non-zero-divisor `a ∈ A`,
  `ord_R (N_{A/R} a) = ℓ_R(A/aA)`. For `A = 𝒪_D`, `D` a horizontal divisor finite flat over the
  DVR and `a` the restriction to `D` of a local equation of a vertical component `Y`, the right
  side is the local intersection number `(Y·D)`; this is the algebraic content of
  "the order of the norm of a section along the special fibre is its colength".
* `length_coker_comp`: colengths add under composition (`g` injective).
-/

set_option autoImplicit false
open Module

namespace ArithCoh.Deligne.Noether

variable {R : Type*} [CommRing R]

/-- A unit has order `0`. -/
theorem ord_isUnit_noether {u : R} (hu : IsUnit u) : Ring.ord R u = 0 := by
  rw [Ring.ord, Module.length_eq_zero_iff, Ideal.span_singleton_eq_top.mpr hu]
  rw [Submodule.Quotient.subsingleton_iff]

variable [IsDomain R]

/-- `ord` of a finite product of nonzero elements is the sum of the orders. -/
theorem ord_prod_noether {ι : Type*} (s : Finset ι) (a : ι → R) (ha : ∀ i, a i ≠ 0) :
    Ring.ord R (∏ i ∈ s, a i) = ∑ i ∈ s, Ring.ord R (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ring.ord_one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, mul_comm,
      Ring.ord_mul R (mem_nonZeroDivisors_of_ne_zero (ha j)), ih, add_comm]

variable [IsPrincipalIdealRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

/-- **Colength = order of the determinant.** For an injective endomorphism `f` of a finite free
module over a PID, `ℓ_R(M / f M) = ord_R (det f)`. -/
theorem length_quotient_range_eq_ord_det (f : M →ₗ[R] M) (hf : Function.Injective f) :
    Module.length R (M ⧸ LinearMap.range f) = Ring.ord R (LinearMap.det f) := by
  classical
  let ι := Module.Free.ChooseBasisIndex R M
  let b : Basis ι R M := Module.Free.chooseBasis R M
  let N : Submodule R M := LinearMap.range f
  let eN : M ≃ₗ[R] N := LinearEquiv.ofInjective f hf
  have h : Module.finrank R N = Module.finrank R M := (LinearEquiv.finrank_eq eN).symm
  let a : ι → R := Submodule.smithNormalFormCoeffs b h
  let b' : Basis ι R M := Submodule.smithNormalFormTopBasis b h
  let ab : Basis ι R N := Submodule.smithNormalFormBotBasis b h
  have ab_eq : ∀ i, (ab i : M) = a i • b' i := Submodule.smithNormalFormBotBasis_def b h
  have ha : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h
  -- the diagonal map `D : b' i ↦ a i • b' i`
  let E : N ≃ₗ[R] M := ab.equiv b' (Equiv.refl ι)
  let D : M →ₗ[R] M := N.subtype ∘ₗ (E.symm : M →ₗ[R] N)
  let φ : M ≃ₗ[R] M := eN.trans E
  have hfD : f = D ∘ₗ (φ : M →ₗ[R] M) := by
    ext x
    change f x = ((E.symm (E (eN x)) : N) : M)
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hD : LinearMap.det D = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b']
    have : LinearMap.toMatrix b' b' D = Matrix.diagonal a := by
      ext i j
      rw [LinearMap.toMatrix_apply]
      have : D (b' j) = a j • b' j := by
        simp only [D, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.coe_subtype, E]
        rw [Basis.equiv_symm, Basis.equiv_apply, Equiv.refl_symm, Equiv.refl_apply, ab_eq]
      rw [this, map_smul, b'.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
        Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, eq_comm]
    rw [this, Matrix.det_diagonal]
  have hdet : LinearMap.det f = (∏ i, a i) * LinearMap.det (φ : M →ₗ[R] M) := by
    rw [hfD, LinearMap.det_comp, hD]
  have hunit : IsUnit (LinearMap.det (φ : M →ₗ[R] M)) := LinearEquiv.isUnit_det' φ
  have hprod : (∏ i, a i) ∈ nonZeroDivisors R :=
    mem_nonZeroDivisors_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ha i)
  rw [hdet, mul_comm, Ring.ord_mul R hprod, ord_isUnit_noether hunit, zero_add, ord_prod_noether _ _ ha,
    (N.quotientEquivPiSpan b h).length_eq, Module.length_pi_of_fintype]
  rfl


section Norm

variable {A : Type*} [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A]

omit [IsDomain R] [IsPrincipalIdealRing R] [Module.Free R A] [Module.Finite R A] in
/-- The image of multiplication by `a` is the ideal `(a)`. -/
theorem range_lmul_eq (a : A) :
    LinearMap.range (Algebra.lmul R A a) = (Ideal.span {a}).restrictScalars R := by
  ext x
  simp [Ideal.mem_span_singleton', mul_comm, eq_comm]

/-- **Order of a norm = colength.** For a finite free `R`-algebra `A` over a PID and a
non-zero-divisor `a ∈ A`, `ord_R (N_{A/R} a) = ℓ_R(A/aA)`. -/
theorem ord_norm_eq_length (a : A) (ha : a ∈ nonZeroDivisors A) :
    Ring.ord R (Algebra.norm R a) =
      Module.length R ((A ⧸ (Ideal.span {a}).restrictScalars R)) := by
  have hinj : Function.Injective (Algebra.lmul R A a) := fun x y hxy => by
    have : a * x = a * y := hxy
    have h := mem_nonZeroDivisors_iff_right.mp ha (x - y) (by rw [sub_mul, mul_comm x,
      mul_comm y, this, sub_self])
    exact sub_eq_zero.mp h
  rw [Algebra.norm_apply, ← length_quotient_range_eq_ord_det _ hinj, range_lmul_eq]

end Norm

section Comp

variable {L L' L'' : Type*} [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L']
  [AddCommGroup L''] [Module R L'']

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- **Colengths add under composition** (any ring): for `f : L → L'`, `g : L' → L''`
with `g` injective, `ℓ(L''/gf L) = ℓ(L'/f L) + ℓ(L''/g L')`. -/
theorem length_coker_comp (f : L →ₗ[R] L') (g : L' →ₗ[R] L'') (hg : Function.Injective g) :
    Module.length R (L'' ⧸ LinearMap.range (g ∘ₗ f)) =
      Module.length R (L' ⧸ LinearMap.range f) + Module.length R (L'' ⧸ LinearMap.range g) := by
  have hle : LinearMap.range (g ∘ₗ f) ≤ LinearMap.range g := by
    rw [LinearMap.range_comp]; exact LinearMap.map_le_range
  let i : (L' ⧸ LinearMap.range f) →ₗ[R] (L'' ⧸ LinearMap.range (g ∘ₗ f)) :=
    Submodule.mapQ _ _ g (by rw [LinearMap.range_comp]; exact Submodule.le_comap_map _ _)
  let p : (L'' ⧸ LinearMap.range (g ∘ₗ f)) →ₗ[R] (L'' ⧸ LinearMap.range g) :=
    Submodule.factor hle
  have hi : Function.Injective i := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker] at hx
    change Submodule.Quotient.mk (g y) = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨z, hz⟩ := hx
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact ⟨z, hg hz⟩
  have hp : Function.Surjective p := Submodule.factor_surjective hle
  have hex : Function.Exact i p := by
    intro x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (p := LinearMap.range g) y = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨Submodule.Quotient.mk z, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      change Submodule.Quotient.mk (g z) = Submodule.Quotient.mk y at hw
      rw [Submodule.Quotient.eq] at hw
      obtain ⟨u, hu⟩ := hw
      refine ⟨z - f u, ?_⟩
      rw [map_sub]
      change g z - (g ∘ₗ f) u = y
      rw [hu]
      abel
  exact (Module.length_eq_add_of_exact i p hi hp hex)

end Comp

end ArithCoh.Deligne.Noether
