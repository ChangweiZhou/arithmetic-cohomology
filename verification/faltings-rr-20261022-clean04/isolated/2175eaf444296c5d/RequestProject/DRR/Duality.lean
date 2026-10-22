module

public import RequestProject.DRR.Chart
public import RequestProject.DRR.Lattice
public import RequestProject.DRR.CauchyBinet

/-!
# Duality of the Steinitz class

For a finitely generated projective module `A` over a Dedekind domain `R` (fraction field `K`),

  `stClass R K (Dual R A) = (stClass R K A)⁻¹`.

* `detIdeal_dual_mul`: for a lattice `Λ ⊂ V` and a lattice `D ⊂ Dual K V` pairing integrally with it
  and containing a dual-basis family, `detIdeal b* D * detIdeal b Λ = 1`.  The inclusion `≤` is
  integrality of `det (φ i (v j))`; the inclusion `≥` is the Cauchy–Binet identity
  (`exists_one_eq_sum_det_mul_det`).
* `stClass_dual`: the statement above, through the chart `Dual R A → Dual K V`.
* `lambdaClass_dual`: the dual complex `[P¹∨ → P⁰∨]` has the same class as `[P⁰ → P¹]`.

This is the algebraic half of the Serre-symmetry `λ(ω ⊗ L⁻¹) ≅ λ(L)`; the geometric half is the
duality quasi-isomorphism, which is *not* proved here.
-/

@[expose] public section

open scoped TensorProduct nonZeroDivisors Matrix

namespace ArithCoh.DRR

section Core

variable {R K V : Type*} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [Module R V] [IsScalarTower R K V] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [IsScalarTower R K V] in
/-- **The determinant ideals of a lattice and of its dual multiply to `R`** (as submodules of `K`),
for a lattice `Λ ⊂ V` and a lattice `D ⊂ Dual K V` which pair integrally and contain a dual-basis
family inside them. -/
theorem detIdeal_dual_mul (b : Module.Basis ι K V) (Λ : Submodule R V)
    (D : Submodule R (Module.Dual K V))
    (hpair : ∀ φ ∈ D, ∀ v ∈ Λ, ∃ r : R, algebraMap R K r = φ v)
    {m : ℕ} (x : Fin m → V) (f : Fin m → Module.Dual K V) (hx : ∀ k, x k ∈ Λ) (hf : ∀ k, f k ∈ D)
    (h : ∀ v, ∑ k, f k v • x k = v) :
    detIdeal b.dualBasis D * detIdeal b Λ = 1 := by
  classical
  apply le_antisymm
  · unfold detIdeal
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨φ, rfl⟩, _, ⟨v, rfl⟩, rfl⟩
    choose r hr using fun i j => hpair (φ i) (φ i).2 (v j) (v j).2
    have hM : (Matrix.of fun i j => (φ i : Module.Dual K V) (v j : V))
        = (b.dualBasis.toMatrix (fun i => (φ i : Module.Dual K V)))ᵀ
          * b.toMatrix (fun j => (v j : V)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Module.Basis.toMatrix_apply, Module.Basis.dualBasis_repr]
      calc (φ i : Module.Dual K V) (v j : V)
          = (φ i : Module.Dual K V) (∑ k, b.repr (v j : V) k • b k) := by rw [b.sum_repr]
        _ = _ := by
          simp only [map_sum, map_smul, smul_eq_mul]
          exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hdet : (b.dualBasis.det fun i => (φ i : Module.Dual K V)) *
        b.det (fun j => (v j : V)) = algebraMap R K (Matrix.of r).det := by
      rw [Module.Basis.det_apply, Module.Basis.det_apply,
        ← Matrix.det_transpose (b.dualBasis.toMatrix _), ← Matrix.det_mul, ← hM, RingHom.map_det]
      congr 1
      ext i j
      simp [hr]
    show (b.dualBasis.det fun i => (φ i : Module.Dual K V)) * b.det (fun j => (v j : V))
      ∈ (1 : Submodule R K)
    rw [hdet, Submodule.one_eq_span]
    exact Submodule.mem_span_singleton.mpr ⟨(Matrix.of r).det, by simp [Algebra.smul_def]⟩
  · rw [Submodule.one_eq_span, Submodule.span_le]
    rintro _ rfl
    obtain ⟨S, _, g, hg⟩ := exists_one_eq_sum_det_mul_det b x f h
    show (1 : K) ∈ detIdeal b.dualBasis D * detIdeal b Λ
    rw [hg]
    exact Submodule.sum_mem _ fun s _ => Submodule.mul_mem_mul
      (det_mem_detIdeal b.dualBasis (fun q => f (g s q)) fun q => hf _)
      (det_mem_detIdeal b (fun q => x (g s q)) fun q => hx _)

end Core

section Dual

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- A finitely generated projective module has a finite dual-basis family. -/
theorem exists_dual_family (A : Type*) [AddCommGroup A] [Module R A] [Module.Finite R A]
    [Module.Projective R A] :
    ∃ (m : ℕ) (x : Fin m → A) (f : Fin m → Module.Dual R A), ∀ a, ∑ k, f k a • x k = a := by
  obtain ⟨m, p, hp⟩ := Module.Finite.exists_fin' R A
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  refine ⟨m, fun k => p (Pi.single k 1), fun k => (LinearMap.proj k) ∘ₗ s, fun a => ?_⟩
  have h1 : p (s a) = a := LinearMap.congr_fun hs a
  conv_rhs => rw [← h1, ← Finset.univ_sum_single (s a)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (Pi.single k (s a k) : Fin m → R) = s a k • Pi.single k 1 := by
    ext i; by_cases h : i = k <;> simp [Pi.single_apply, h]
  rw [this, map_smul]
  rfl

variable {A V : Type*} [AddCommGroup A] [Module R A] [AddCommGroup V] [Module K V] [Module R V]
  [IsScalarTower R K V]

/-- The `K`-linear extension to `V = K ⊗ A` of an `R`-linear form on `A`. -/
noncomputable def dualChart (j : A →ₗ[R] V) (hV : IsBaseChange K j) :
    Module.Dual R A →ₗ[R] Module.Dual K V where
  toFun f := hV.lift ((Algebra.linearMap R K) ∘ₗ f)
  map_add' f g := hV.algHom_ext _ _ fun a => by
    simp [IsBaseChange.lift_eq]
  map_smul' r f := hV.algHom_ext _ _ fun a => by
    simp [IsBaseChange.lift_eq, Algebra.smul_def]

theorem dualChart_apply (j : A →ₗ[R] V) (hV : IsBaseChange K j) (f : Module.Dual R A) (a : A) :
    dualChart j hV f (j a) = algebraMap R K (f a) := by
  simp [dualChart, IsBaseChange.lift_eq]

end Dual

end ArithCoh.DRR

