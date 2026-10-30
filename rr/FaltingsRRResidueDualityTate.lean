import FaltingsRRResidueDualityLattice
import FaltingsRRResidueDualityIdempotent
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Finite residue duality, part 7: Tate's duality over a DVR, modulo the fibre input

Let `A` be a DVR with uniformizer `ϖ`, `L/K` finite separable, `B ⊆ L` a finite `A`-order spanning
`L`, presented as `φ : A[X_σ] ↠ B` with `φ (f_i) = 0` (`ι ≃ σ`) and Jacobian `J ≠ 0`.

`traceDual_eq_jacobian_inv`: if the diagonal element `δ ∈ B ⊗_A B` is *ϖ-primitive*
(`(b ⊗ 1) δ ∈ ϖ (B ⊗ B) → b ∈ ϖ B`, hypothesis `hF`), then
`c ∈ Bᵛ ↔ J c ∈ B`, i.e. `Bᵛ = J⁻¹ B`.

The hypothesis `hF` is the special-fibre statement proved (in polynomial form) by
`eq_zero_of_smul_psi_det` in `FaltingsRRResidueDualityFibre`; the remaining link is the
identification `(B ⊗_A B) / ϖ ≅ B̄[X]/(f̄)` (see FRR_RESIDUE_DUALITY_PLAN.md).
-/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Module

namespace ArithCoh.Faltings.ResidueDuality

section Inj

variable {A K L C : Type*} [CommRing A] [Field K] [Field L] [CommRing C] [Algebra A K]
  [Algebra K L] [Algebra A L] [IsScalarTower A K L] [Algebra A C] [FiniteDimensional K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `C ⊗_A C → L ⊗_K L` is injective when an `A`-basis of `C` maps to a `K`-basis of `L`. -/
theorem tensorToField_injective (hA : Function.Injective (algebraMap A K)) (ψ : C →ₐ[A] L)
    (b : Basis κ A C) (bL : Basis κ K L) (hb : ∀ i, bL i = ψ (b i)) :
    Function.Injective (tensorToField (K := K) ψ) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hrepr := (b.tensorProduct b).sum_repr w
  set c := (b.tensorProduct b).repr w
  have himg : tensorToField (K := K) ψ w =
      ∑ p, algebraMap A K (c p) • (bL.tensorProduct bL) p := by
    conv_lhs => rw [← hrepr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, Basis.tensorProduct_apply', Basis.tensorProduct_apply', tensorToField_tmul,
      hb, hb, algebraMap_smul]
  have hc : ∀ p, c p = 0 := by
    intro p
    have h := congrArg (fun x => (bL.tensorProduct bL).repr x p) himg
    simp only [hw, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    rw [(bL.tensorProduct bL).repr_sum_self] at h
    exact hA (by rw [← h, map_zero])
  rw [← hrepr]
  exact Finset.sum_eq_zero fun p _ => by rw [hc p, zero_smul]

end Inj

section Tate

variable {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [Algebra.IsSeparable K L] [Algebra A L] [IsScalarTower A K L]
  (B : Subalgebra A L) [Module.Finite A B]
  {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

local notation:max I:max "ᵛ" => Submodule.traceDual A K I

omit [IsDiscreteValuationRing A] [Module.Finite A B] in
theorem val_mem_one (β : B) : (β : L) ∈ (1 : Submodule B L) :=
  (Submodule.mem_one).mpr ⟨β, rfl⟩

omit [IsDiscreteValuationRing A] [Module.Finite A B] in
theorem exists_of_mem_one {x : L} (hx : x ∈ (1 : Submodule B L)) : ∃ β : B, (β : L) = x := by
  obtain ⟨β, hβ⟩ := (Submodule.mem_one).mp hx
  exact ⟨β, hβ⟩

/-- Every element of `L = K · B` has an `A`-multiple in `B`. -/
theorem exists_smul_mem (hspan : Submodule.span K (B : Set L) = ⊤) (x : L) :
    ∃ a : A, a ≠ 0 ∧ ∃ β : B, (β : L) = a • x := by
  have hx : x ∈ Submodule.span K (B : Set L) := by rw [hspan]; trivial
  induction hx using Submodule.span_induction with
  | mem z hz => exact ⟨1, one_ne_zero, ⟨z, hz⟩, by simp⟩
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨a, ha, β, hβ⟩ := hz
    obtain ⟨a', ha', β', hβ'⟩ := hw
    refine ⟨a * a', mul_ne_zero ha ha', a' • β + a • β', ?_⟩
    simp only [Subalgebra.coe_add, Subalgebra.coe_smul, hβ, hβ', smul_add, smul_smul, mul_comm a']
  | smul k z _ hz =>
    obtain ⟨a, ha, β, hβ⟩ := hz
    obtain ⟨r, s, hs, hk⟩ := IsFractionRing.div_surjective (A := A) k
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    refine ⟨s * a, mul_ne_zero hs0 ha, r • β, ?_⟩
    have hsK : algebraMap A K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
    rw [Subalgebra.coe_smul, hβ, ← hk, smul_smul]
    rw [← algebraMap_smul (A := K) (s * a), ← algebraMap_smul (A := K) (r * a)]
    rw [smul_smul]
    congr 1
    rw [map_mul, map_mul]
    field_simp

theorem one_mem_traceDual_one : (1 : L) ∈ (1 : Submodule B L)ᵛ := by
  rw [Submodule.mem_traceDual]
  intro a ha
  obtain ⟨β, rfl⟩ := exists_of_mem_one B ha
  rw [Algebra.traceForm_apply, one_mul]
  have hint : IsIntegral A (β : L) := (Algebra.IsIntegral.isIntegral β).map B.val
  have := Algebra.isIntegral_trace (R := A) (L := K) (F := L) hint
  exact IsIntegrallyClosed.isIntegral_iff.mp this

omit [IsDiscreteValuationRing A] in
theorem isLattice_one (hspan : Submodule.span K (B : Set L) = ⊤) :
    Submodule.IsLattice K ((1 : Submodule B L).restrictScalars A) := by
  have hset : (((1 : Submodule B L).restrictScalars A : Submodule A L) : Set L) = (B : Set L) := by
    ext x
    simp only [Submodule.coe_restrictScalars, SetLike.mem_coe, Submodule.mem_one]
    constructor
    · rintro ⟨β, rfl⟩; exact β.2
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨?_, by rw [hset]; exact hspan⟩
  have : (1 : Submodule B L).restrictScalars A = LinearMap.range B.val.toLinearMap := by
    apply SetLike.coe_injective
    rw [hset, LinearMap.range_coe]
    ext x; simp
  rw [this, LinearMap.range_eq_map]
  exact (Module.Finite.fg_top).map _

variable (φ : MvPolynomial σ A →ₐ[A] B) (e : ι ≃ σ) (f : ι → MvPolynomial σ A)
  (Δ : Matrix ι ι (MvPolynomial σ A ⊗[A] MvPolynomial σ A))

/-- The image of the diagonal element in `L ⊗_K L` commutes with the diagonal. -/
theorem tensorToField_diagonalElement_commutes (hφs : Function.Surjective φ)
    (hf : ∀ i, φ (f i) = 0)
    (hΔ : ∀ i, (1 : MvPolynomial σ A) ⊗ₜ f i - f i ⊗ₜ (1 : MvPolynomial σ A) = ∑ j, Δ i j *
      ((1 : MvPolynomial σ A) ⊗ₜ MvPolynomial.X (e j) -
        MvPolynomial.X (e j) ⊗ₜ (1 : MvPolynomial σ A)))
    (hspan : Submodule.span K (B : Set L) = ⊤) (y : L) :
    tensorToField (K := K) B.val (diagonalElement Δ φ) * (y ⊗ₜ (1 : L)) =
      tensorToField (K := K) B.val (diagonalElement Δ φ) * ((1 : L) ⊗ₜ y) := by
  refine commutes_of_adjoin_eq_top (S := (B : Set L)) ?_ ?_ y
  · intro z hz
    obtain ⟨p, hp⟩ := hφs ⟨z, hz⟩
    have h := diagonalElement_commutes f e Δ hΔ φ hf p
    rw [mem_commutingSubalgebra] at h
    have h' := congrArg (tensorToField (K := K) B.val) h
    simp only [map_mul, tensorToField_tmul, map_one, hp] at h'
    exact h'
  · rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span K (B : Set L) := by rw [hspan]; trivial
    have hle : Submodule.span K (B : Set L) ≤
        (IntermediateField.adjoin K (B : Set L)).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr fun z hz => IntermediateField.subset_adjoin K _ hz
    exact hle hx

/-- **Tate's duality over a DVR**, given `ϖ`-primitivity `hF` of the diagonal element. -/
theorem traceDual_eq_jacobian_inv (hφs : Function.Surjective φ) (hf : ∀ i, φ (f i) = 0)
    (hΔ : ∀ i, (1 : MvPolynomial σ A) ⊗ₜ f i - f i ⊗ₜ (1 : MvPolynomial σ A) = ∑ j, Δ i j *
      ((1 : MvPolynomial σ A) ⊗ₜ MvPolynomial.X (e j) -
        MvPolynomial.X (e j) ⊗ₜ (1 : MvPolynomial σ A)))
    (hΔJ : Δ.map (Algebra.TensorProduct.lmul' A) = jacobianMatrix f e)
    (hspan : Submodule.span K (B : Set L) = ⊤)
    (hJ : ((φ (jacobianMatrix f e).det : B) : L) ≠ 0)
    (ϖ : A) (hϖ : Irreducible ϖ)
    (hF : ∀ (b : B) (Z : B ⊗[A] B), (b ⊗ₜ[A] (1 : B)) * diagonalElement Δ φ = ϖ • Z →
      ∃ b' : B, b = ϖ • b')
    (c : L) :
    c ∈ (1 : Submodule B L)ᵛ ↔ ((φ (jacobianMatrix f e).det : B) : L) * c ∈ (1 : Submodule B L) := by
  classical
  set J : L := ((φ (jacobianMatrix f e).det : B) : L) with hJdef
  set z := diagonalElement Δ φ with hzdef
  set w := tensorToField (K := K) B.val z with hwdef
  have hcomm := tensorToField_diagonalElement_commutes B φ e f Δ hφs hf hΔ hspan
  have hμ : Algebra.TensorProduct.lmul' K w = J := by
    rw [hwdef, lmul'_tensorToField, hzdef, lmul'_diagonalElement f e Δ hΔJ φ]
    rfl
  haveI := isLattice_one B hspan
  have hinjA : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  -- easy half
  have hE : ∀ c ∈ (1 : Submodule B L)ᵛ, J * c ∈ (1 : Submodule B L) := by
    intro c hc
    obtain ⟨S, hS⟩ := TensorProduct.exists_finset z
    have hmem := mul_jacobian_mem_span (K := K) B.val S Prod.fst Prod.snd z hS
      (fun y => hcomm y) c 1 (fun k _ => by
        rw [mul_one]
        exact (Submodule.mem_traceDual.mp hc) _ (val_mem_one B k.1))
    rw [lmul'_diagonalElement f e Δ hΔJ φ, mul_one] at hmem
    have hle : Submodule.span A (B.val '' (Prod.snd '' (S : Set (B × B)))) ≤
        (1 : Submodule B L).restrictScalars A := by
      rw [Submodule.span_le]
      rintro _ ⟨x, -, rfl⟩
      exact val_mem_one B x
    have := hle hmem
    rw [mul_comm]
    exact this
  -- bases
  obtain ⟨κ, _, _, bL, hbL⟩ := exists_basis_of_isLattice (A := A) (K := K)
    (1 : Submodule B L)
  have hbLmem : ∀ k, bL k ∈ (1 : Submodule B L) := fun k => by
    have : bL k ∈ (1 : Submodule B L).restrictScalars A := by
      rw [hbL]; exact Submodule.subset_span ⟨k, rfl⟩
    exact this
  choose bB hbB using fun k => exists_of_mem_one B (hbLmem k)
  have hbBli : LinearIndependent A bB := by
    have hli : LinearIndependent A (fun k => bL k) :=
      (LinearIndependent.iff_fractionRing (R := A) (K := K)).mpr bL.linearIndependent
    refine LinearIndependent.of_comp B.val.toLinearMap ?_
    have : (B.val.toLinearMap ∘ bB) = fun k => bL k := funext fun k => hbB k
    rw [this]; exact hli
  have hbBsp : ⊤ ≤ Submodule.span A (Set.range bB) := by
    rintro ⟨x, hx⟩ -
    have hx1 : x ∈ (1 : Submodule B L).restrictScalars A := (Submodule.mem_one).mpr ⟨⟨x, hx⟩, rfl⟩
    rw [hbL] at hx1
    have hmap : Submodule.span A (Set.range fun k => bL k) =
        (Submodule.span A (Set.range bB)).map B.val.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 1; ext k; simp [hbB]
    rw [hmap] at hx1
    obtain ⟨y, hy, hyx⟩ := hx1
    have : y = ⟨x, hx⟩ := Subtype.ext hyx
    rw [← this]; exact hy
  let bA : Basis κ A B := Basis.mk hbBli hbBsp
  have hbA : ∀ k, bL k = B.val (bA k) := fun k => by simp [bA, hbB]
  have hinj := tensorToField_injective (K := K) hinjA B.val bA bL hbA
  have hdual : ∀ k, bL.traceDual k ∈ (1 : Submodule B L)ᵛ := by
    intro k
    have h := Submodule.traceDual_span_of_basis A (1 : Submodule B L) bL hbL
    have : bL.traceDual k ∈ ((1 : Submodule B L)ᵛ).restrictScalars A := by
      rw [h]; exact Submodule.subset_span ⟨k, rfl⟩
    exact this
  have hwe : w = (J ⊗ₜ (1 : L)) * diagIdem bL := by
    have := eq_mul_diagIdem bL w hcomm
    rwa [hμ] at this
  -- Noether bound
  have hH : ∀ y : L, (∀ c ∈ (1 : Submodule B L)ᵛ, y * c ∈ (1 : Submodule B L)) →
      J⁻¹ * y ∈ (1 : Submodule B L) := by
    intro y hy
    choose β hβ using fun k => exists_of_mem_one B (hy _ (hdual k))
    let Z : B ⊗[A] B := ∑ k, β k ⊗ₜ bA k
    have hZ : tensorToField (K := K) B.val Z = (y ⊗ₜ (1 : L)) * diagIdem bL := by
      simp only [Z, map_sum, tensorToField_tmul, diagIdem, Finset.mul_sum,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hbA k]
      congr 1
      exact hβ k
    have step : ∀ m : ℕ, (∃ γ : B, (γ : L) = ϖ ^ m • (J⁻¹ * y)) → J⁻¹ * y ∈ (1 : Submodule B L) := by
      intro m
      induction m with
      | zero =>
        rintro ⟨γ, hγ⟩
        rw [pow_zero, one_smul] at hγ
        rw [← hγ]; exact val_mem_one B γ
      | succ m ih =>
        rintro ⟨γ, hγ⟩
        have hγval : B.val γ = ϖ ^ (m + 1) • (J⁻¹ * y) := hγ
        have hEq : (γ ⊗ₜ[A] (1 : B)) * z = ϖ • (ϖ ^ m • Z) := by
          apply hinj
          rw [map_mul, ← hwdef, hwe, map_smul, map_smul, hZ, tensorToField_tmul, map_one,
            ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hγval, smul_smul, ← pow_succ',
            smul_mul_assoc]
          have hcancel : J⁻¹ * y * J = y := by
            rw [mul_comm J⁻¹ y, mul_assoc, inv_mul_cancel₀ hJ, mul_one]
          rw [hcancel, ← TensorProduct.smul_tmul', smul_mul_assoc]
        obtain ⟨γ', hγ'⟩ := hF γ _ hEq
        refine ih ⟨γ', ?_⟩
        have h1 : ((ϖ • γ' : B) : L) = ϖ • (γ' : L) := rfl
        have hϖ0 : algebraMap A L ϖ ≠ 0 := by
          rw [IsScalarTower.algebraMap_apply A K L]
          exact (map_ne_zero _).mpr ((map_ne_zero_iff _ hinjA).mpr hϖ.ne_zero)
        have h2 : ϖ • (γ' : L) = ϖ • (ϖ ^ m • (J⁻¹ * y)) := by
          rw [← h1, ← hγ', hγ, pow_succ', mul_smul]
        rw [Algebra.smul_def, Algebra.smul_def ϖ] at h2
        exact mul_left_cancel₀ hϖ0 h2
    obtain ⟨a, ha, γ, hγ⟩ := exists_smul_mem B hspan (J⁻¹ * y)
    obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
    refine step m ⟨(↑u⁻¹ : A) • γ, ?_⟩
    rw [Subalgebra.coe_smul, hγ, smul_smul, hu, ← mul_assoc, Units.inv_mul, one_mul]
  exact mem_traceDual_one_iff (A := A) (K := K) (B := B) Subtype.val_injective J hJ
    (one_mem_traceDual_one B) hE hH c

end Tate

end ArithCoh.Faltings.ResidueDuality
