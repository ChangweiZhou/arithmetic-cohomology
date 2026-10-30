module

public import RequestProject.DRR.DetSum
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# The Steinitz class of a finitely generated module over a Dedekind domain

Let `R` be a Dedekind domain with fraction field `K`.

* `detIdeal_map_equiv`: transporting a lattice along a `K`-linear equivalence, and changing
  the reference bases, multiplies its determinant ideal by a principal fractional ideal.
* `detClass b Λ h`: the class in `Pic R` of the invertible determinant ideal `detIdeal b Λ`
  (`h : IsUnit (detIdeal b Λ)`), via `Submodule.unitsToPic`.  It is invariant under
  `detIdeal_map_equiv` (`detClass_map_equiv`) and multiplicative on products (`detClass_prod`).
* `stClass R K M : Pic R`: the Steinitz class of a finitely generated `R`-module `M`, namely the
  `detClass` of the image of `M` in `K ⊗[R] M` for a chosen `K`-basis.  It only sees `M` modulo
  torsion (torsion modules have class `1`).  It is invariant under `R`-linear equivalences
  (`stClass_congr`) and multiplicative on products (`stClass_prod`).

Nothing here uses the rest of the repository.
-/

@[expose] public section

open scoped TensorProduct

namespace ArithCoh.DRR

section Transport

variable {R K V V' : Type*} [CommRing R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']
  {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

omit [IsScalarTower R K V] [IsScalarTower R K V'] in
/-- Comparison of determinant ideals through a correspondence of tuples with equal determinants. -/
theorem detIdeal_le_of_forall (b : Module.Basis ι K V) (b' : Module.Basis ι' K V')
    (Λ : Submodule R V) (Λ' : Submodule R V')
    (h : ∀ v : ι → V, (∀ i, v i ∈ Λ) → ∃ v' : ι' → V', (∀ i, v' i ∈ Λ') ∧ b'.det v' = b.det v) :
    detIdeal b Λ ≤ detIdeal b' Λ' := by
  unfold detIdeal
  rw [Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  obtain ⟨v', hv', hdet⟩ := h (fun i => (v i : V)) (fun i => (v i).2)
  show (b.det fun i => (v i : V)) ∈ detIdeal b' Λ'
  rw [← hdet]
  exact det_mem_detIdeal b' v' hv'

/-- Moving a lattice along a `K`-linear equivalence, and changing the reference basis, multiplies
its determinant ideal by a nonzero principal submodule. -/
theorem detIdeal_map_equiv (b : Module.Basis ι K V) (b' : Module.Basis ι' K V')
    (φ : V ≃ₗ[K] V') (Λ : Submodule R V) :
    ∃ x : K, x ≠ 0 ∧
      detIdeal b' (Λ.map (φ.toLinearMap.restrictScalars R)) = Submodule.span R {x} * detIdeal b Λ := by
  classical
  let c : Module.Basis ι' K V := b'.map φ.symm
  let e : ι' ≃ ι := c.indexEquiv b
  let b'' : Module.Basis ι K V := c.reindex e
  refine ⟨b''.det b, (b''.isUnit_det b).ne_zero, ?_⟩
  rw [← detIdeal_basis_change b b'' Λ]
  have hc : ∀ u : ι' → V, c.det u = b'.det (fun j => φ (u j)) := by
    intro u
    show (b'.map φ.symm).det u = _
    rw [Module.Basis.det_map]
    rfl
  have hr : ∀ v : ι → V, b''.det v = b'.det (fun j => φ (v (e j))) := by
    intro v
    show (c.reindex e).det v = _
    rw [Module.Basis.det_reindex, hc]
    rfl
  apply le_antisymm
  · apply detIdeal_le_of_forall
    intro v' hv'
    refine ⟨fun i => φ.symm (v' (e.symm i)), fun i => ?_, ?_⟩
    · obtain ⟨y, hy, hyv⟩ := hv' (e.symm i)
      have : φ.symm (v' (e.symm i)) = y := by rw [← hyv]; simp
      show φ.symm (v' (e.symm i)) ∈ Λ
      rw [this]; exact hy
    · rw [hr]
      congr 1
      ext j
      simp
  · apply detIdeal_le_of_forall
    intro v hv
    refine ⟨fun j => φ (v (e j)), fun j => ⟨v (e j), hv (e j), rfl⟩, ?_⟩
    rw [hr]

end Transport

section Class

variable {R K V V' : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  [AddCommGroup V'] [Module K V'] [Module R V'] [IsScalarTower R K V']
  {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

omit [IsFractionRing R K] in
/-- A nonzero principal `R`-submodule of `K` is a unit of the monoid of submodules. -/
theorem isUnit_span_singleton (x : K) (hx : x ≠ 0) : IsUnit (Submodule.span R {x}) := by
  have := (Units.map (Submodule.spanSingleton R (A := K)).toMonoidHom (Units.mk0 x hx)).isUnit
  simpa using this

/-- The class in `Pic R` of an invertible determinant ideal. -/
noncomputable def detClass (b : Module.Basis ι K V) (Λ : Submodule R V)
    (h : IsUnit (detIdeal b Λ)) : CommRing.Pic R :=
  Submodule.unitsToPic R K h.unit

/-- Two invertible submodules of `K` differing by a nonzero principal factor have the same class in
`Pic R`. -/
theorem unitsToPic_eq_of_eq_span_mul {I J : Submodule R K} (hI : IsUnit I) (hJ : IsUnit J)
    (x : K) (hx : x ≠ 0) (h : I = Submodule.span R {x} * J) :
    Submodule.unitsToPic R K hI.unit = Submodule.unitsToPic R K hJ.unit := by
  let ux : (Submodule R K)ˣ :=
    Units.map (Submodule.spanSingleton R).toMonoidHom (Units.mk0 x hx)
  have hu : hI.unit = ux * hJ.unit := Units.ext (by simpa [ux] using h)
  have hker : ux ∈ (Submodule.unitsToPic R K).ker := by
    rw [Submodule.ker_unitsToPic]
    exact ⟨_, rfl⟩
  rw [hu, map_mul, MonoidHom.mem_ker.mp hker, one_mul]

omit [IsFractionRing R K] in
theorem isUnit_of_eq_span_mul {I J : Submodule R K} (hJ : IsUnit J) (x : K) (hx : x ≠ 0)
    (h : I = Submodule.span R {x} * J) : IsUnit I :=
  h ▸ (isUnit_span_singleton x hx).mul hJ

omit [IsFractionRing R K] in
/-- Transporting a lattice along a `K`-linear equivalence preserves the invertibility of its
determinant ideal. -/
theorem isUnit_detIdeal_map_equiv (b : Module.Basis ι K V) (b' : Module.Basis ι' K V')
    (φ : V ≃ₗ[K] V') (Λ : Submodule R V) (h : IsUnit (detIdeal b Λ)) :
    IsUnit (detIdeal b' (Λ.map (φ.toLinearMap.restrictScalars R))) := by
  obtain ⟨x, hx, hxe⟩ := detIdeal_map_equiv b b' φ Λ
  exact isUnit_of_eq_span_mul h x hx hxe

/-- **Invariance of the class.**  The class of the determinant ideal is independent of the
reference basis and of the `K`-linear identification of the ambient space. -/
theorem detClass_map_equiv (b : Module.Basis ι K V) (b' : Module.Basis ι' K V')
    (φ : V ≃ₗ[K] V') (Λ : Submodule R V) (h : IsUnit (detIdeal b Λ)) :
    detClass b' (Λ.map (φ.toLinearMap.restrictScalars R)) (isUnit_detIdeal_map_equiv b b' φ Λ h)
      = detClass b Λ h := by
  obtain ⟨x, hx, hxe⟩ := detIdeal_map_equiv b b' φ Λ
  exact unitsToPic_eq_of_eq_span_mul _ _ x hx hxe

omit [IsFractionRing R K] [DecidableEq ι] [DecidableEq ι'] [IsScalarTower R K V]
  [IsScalarTower R K V'] in
theorem isUnit_detIdeal_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module R V₁]
    [IsScalarTower R K V₁] [AddCommGroup V₂] [Module K V₂] [Module R V₂] [IsScalarTower R K V₂]
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂) (Λ₁ : Submodule R V₁)
    (Λ₂ : Submodule R V₂) (h₁ : IsUnit (detIdeal b₁ Λ₁)) (h₂ : IsUnit (detIdeal b₂ Λ₂)) :
    IsUnit (detIdeal (b₁.prod b₂) (Λ₁.prod Λ₂)) := by
  rw [detIdeal_prod]; exact h₁.mul h₂

/-- **Multiplicativity of the class on products.** -/
theorem detClass_prod {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module R V₁]
    [IsScalarTower R K V₁] [AddCommGroup V₂] [Module K V₂] [Module R V₂] [IsScalarTower R K V₂]
    (b₁ : Module.Basis ι₁ K V₁) (b₂ : Module.Basis ι₂ K V₂) (Λ₁ : Submodule R V₁)
    (Λ₂ : Submodule R V₂) (h₁ : IsUnit (detIdeal b₁ Λ₁)) (h₂ : IsUnit (detIdeal b₂ Λ₂)) :
    detClass (b₁.prod b₂) (Λ₁.prod Λ₂) (isUnit_detIdeal_prod b₁ b₂ Λ₁ Λ₂ h₁ h₂)
      = detClass b₁ Λ₁ h₁ * detClass b₂ Λ₂ h₂ := by
  unfold detClass
  rw [← map_mul]
  congr 1
  exact Units.ext (by simp [detIdeal_prod])

omit [IsScalarTower R K V] in
/-- `detClass` only depends on the lattice, not on the proof of invertibility. -/
theorem detClass_congr_lattice (b : Module.Basis ι K V) {Λ Λ' : Submodule R V} (hΛ : Λ = Λ')
    (h : IsUnit (detIdeal b Λ)) (h' : IsUnit (detIdeal b Λ')) :
    detClass b Λ h = detClass b Λ' h' := by
  subst hΛ; rfl

end Class

section Module

variable (R K : Type*) [CommRing R] [Field K] [Algebra R K]
  (M : Type*) [AddCommGroup M] [Module R M]

/-- The image of `M` in the `K`-vector space `K ⊗[R] M` (a lattice when `M` is finitely generated). -/
def canLattice : Submodule R (K ⊗[R] M) :=
  LinearMap.range (TensorProduct.mk R K M 1)

theorem canLattice_span_eq_top :
    Submodule.span K (canLattice R K M : Set (K ⊗[R] M)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | tmul c m =>
    have : c ⊗ₜ[R] m = c • ((1 : K) ⊗ₜ[R] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨m, rfl⟩)
  | add x y hx hy => exact Submodule.add_mem _ hx hy

theorem canLattice_fg [Module.Finite R M] : (canLattice R K M).FG := by
  have : canLattice R K M = (⊤ : Submodule R M).map (TensorProduct.mk R K M 1) := by
    rw [Submodule.map_top]; rfl
  rw [this]
  exact (Module.Finite.fg_top).map _

end Module

section Steinitz

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- A `K`-basis of `K ⊗[R] M`, chosen once and for all. -/
noncomputable def canBasis :
    Module.Basis (Module.Free.ChooseBasisIndex K (K ⊗[R] M)) K (K ⊗[R] M) :=
  Module.Free.chooseBasis K (K ⊗[R] M)

theorem isUnit_canLattice : IsUnit (detIdeal (canBasis R K M) (canLattice R K M)) := by
  classical
  exact isUnit_detIdeal _ _ (canLattice_fg R K M) (canLattice_span_eq_top R K M)

/-- **The Steinitz class** of a finitely generated module over a Dedekind domain: the class in
`Pic R` of the determinant ideal of the image of `M` in `K ⊗[R] M`.  It only sees `M` modulo
torsion. -/
noncomputable def stClass : CommRing.Pic R := by
  classical
  exact detClass (canBasis R K M) (canLattice R K M) (isUnit_canLattice R K M)

end Steinitz

section Invariance

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]

/-- The `K`-linear equivalence `K ⊗ M ≃ K ⊗ M'` induced by an `R`-linear equivalence. -/
noncomputable def baseChangeEquiv {M' : Type*} [AddCommGroup M'] [Module R M'] (e : M ≃ₗ[R] M') :
    K ⊗[R] M ≃ₗ[K] K ⊗[R] M' :=
  TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl K K) e

omit [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M] in
theorem canLattice_map_baseChangeEquiv {M' : Type*} [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') :
    (canLattice R K M).map ((baseChangeEquiv (K := K) e).toLinearMap.restrictScalars R)
      = canLattice R K M' := by
  ext x
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨e m, by simp [baseChangeEquiv]⟩
  · rintro ⟨m', rfl⟩
    exact ⟨_, ⟨e.symm m', rfl⟩, by simp [baseChangeEquiv]⟩

/-- **Isomorphism invariance** of the Steinitz class. -/
theorem stClass_congr {M' : Type*} [AddCommGroup M'] [Module R M'] [Module.Finite R M']
    (e : M ≃ₗ[R] M') : stClass R K M = stClass R K M' := by
  classical
  have h1 := detClass_map_equiv (canBasis R K M) (canBasis R K M') (baseChangeEquiv e)
    (canLattice R K M) (isUnit_canLattice R K M)
  have h2 := detClass_congr_lattice (canBasis R K M') (canLattice_map_baseChangeEquiv (K := K) e)
    (isUnit_detIdeal_map_equiv (canBasis R K M) (canBasis R K M') (baseChangeEquiv e)
      (canLattice R K M) (isUnit_canLattice R K M))
    (isUnit_canLattice R K M')
  unfold stClass
  rw [← h1, h2]

omit [IsDomain R] [IsDedekindDomain R] [IsFractionRing R K] [Module.Finite R M] in
theorem canLattice_map_prod {N : Type*} [AddCommGroup N] [Module R N] :
    (canLattice R K (M × N)).map
        ((TensorProduct.prodRight R K K M N).toLinearMap.restrictScalars R)
      = (canLattice R K M).prod (canLattice R K N) := by
  ext z
  constructor
  · rintro ⟨_, ⟨⟨m, n⟩, rfl⟩, rfl⟩
    exact Submodule.mem_prod.mpr ⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩
  · intro hz
    obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := Submodule.mem_prod.mp hz
    refine ⟨_, ⟨(m, n), rfl⟩, ?_⟩
    exact Prod.ext (by simpa using hm) (by simpa using hn)

/-- **Multiplicativity** of the Steinitz class on products. -/
theorem stClass_prod {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R N] :
    stClass R K (M × N) = stClass R K M * stClass R K N := by
  classical
  have h1 := detClass_map_equiv (canBasis R K (M × N)) ((canBasis R K M).prod (canBasis R K N))
    (TensorProduct.prodRight R K K M N) (canLattice R K (M × N)) (isUnit_canLattice R K (M × N))
  have h2 := detClass_congr_lattice ((canBasis R K M).prod (canBasis R K N))
    (canLattice_map_prod (R := R) (K := K) (M := M) (N := N))
    (isUnit_detIdeal_map_equiv (canBasis R K (M × N)) ((canBasis R K M).prod (canBasis R K N))
      (TensorProduct.prodRight R K K M N) (canLattice R K (M × N))
      (isUnit_canLattice R K (M × N)))
    (isUnit_detIdeal_prod (canBasis R K M) (canBasis R K N) (canLattice R K M)
      (canLattice R K N) (isUnit_canLattice R K M) (isUnit_canLattice R K N))
  have h3 := detClass_prod (canBasis R K M) (canBasis R K N) (canLattice R K M) (canLattice R K N)
    (isUnit_canLattice R K M) (isUnit_canLattice R K N)
  unfold stClass
  rw [← h1, h2, h3]

end Invariance

end ArithCoh.DRR
