module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.RingTheory.Localization.Integer

/-!
# Determinant ideals of lattices (Stage 1, DRR determinant layer)

Let `R` be a domain with fraction field `K`, `V` a finite-dimensional `K`-vector space with a
reference basis `b`, and `Λ ⊂ V` an `R`-submodule.  The **determinant ideal**
`detIdeal b Λ ⊂ K` is the `R`-span of the values `b.det (v)` on `ι`-tuples `v` of elements of `Λ`.
It is the module-theoretic replacement of the top exterior power `⋀^n Λ`, and avoids exterior
powers of projective modules altogether.

Over a Dedekind domain, for a lattice (finitely generated, spanning `V`) it is a nonzero finitely
generated `R`-submodule of `K`, hence a unit of the monoid of submodules (hence invertible).
Changing the reference basis multiplies it by a nonzero principal fractional ideal.

Nothing here depends on the rest of the repository.
-/

@[expose] public section

open scoped nonZeroDivisors

namespace ArithCoh.DRR

section Units

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

omit [IsDomain R] in
/-- A nonzero finitely generated `R`-submodule of `K` is a unit of the monoid of submodules. -/
theorem isUnit_of_fg_ne_bot (N : Submodule R K) (hfg : N.FG) (hne : N ≠ ⊥) : IsUnit N := by
  have hfrac : IsFractional R⁰ N := FractionalIdeal.isFractional_of_fg hfg
  let I : FractionalIdeal R⁰ K := ⟨N, hfrac⟩
  have hI : I ≠ 0 := by
    intro h
    apply hne
    have : (I : Submodule R K) = (0 : FractionalIdeal R⁰ K) := by rw [h]
    simpa [I] using this
  exact (hI.isUnit).map (FractionalIdeal.coeSubmoduleHom R⁰ K)

end Units

section DetIdeal

variable {R K V : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant ideal of `Λ` with respect to the reference basis `b`: the `R`-span of the
determinants `b.det v` of `ι`-tuples `v` of elements of `Λ`. -/
def detIdeal (b : Module.Basis ι K V) (Λ : Submodule R V) : Submodule R K :=
  Submodule.span R (Set.range fun v : ι → Λ => b.det (fun i => (v i : V)))

omit [IsDomain R] [IsScalarTower R K V] in
theorem det_mem_detIdeal (b : Module.Basis ι K V) {Λ : Submodule R V} (v : ι → V)
    (hv : ∀ i, v i ∈ Λ) : b.det v ∈ detIdeal b Λ :=
  Submodule.subset_span ⟨fun i => ⟨v i, hv i⟩, rfl⟩

omit [IsDomain R] [IsScalarTower R K V] in
theorem detIdeal_mono (b : Module.Basis ι K V) {Λ Λ' : Submodule R V} (h : Λ ≤ Λ') :
    detIdeal b Λ ≤ detIdeal b Λ' := by
  apply Submodule.span_mono
  rintro _ ⟨v, rfl⟩
  exact ⟨fun i => ⟨v i, h (v i).2⟩, rfl⟩

omit [IsDomain R] [IsScalarTower R K V] in
/-- Changing the reference basis multiplies the determinant ideal by a principal submodule. -/
theorem detIdeal_basis_change (b b' : Module.Basis ι K V) (Λ : Submodule R V) :
    detIdeal b' Λ = Submodule.span R {b'.det b} * detIdeal b Λ := by
  have key : ∀ v : ι → V, b'.det v = b'.det b * b.det v := by
    intro v
    have := congrArg (fun f : V [⋀^ι]→ₗ[K] K => f v) (AlternatingMap.eq_smul_basis_det b b'.det)
    simpa using this
  unfold detIdeal
  rw [Submodule.span_mul_span, Set.singleton_mul]
  congr 1
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, (key _).symm⟩
  · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, key _⟩

/-- Over a Noetherian domain with fraction field `K`, the determinant ideal of a finitely generated
`R`-submodule `Λ` of `V` is a finitely generated `R`-submodule of `K`: all coordinates of elements
of `Λ` lie in `d⁻¹ R` for a common denominator `d`, so all determinants lie in `d⁻ⁿ R`. -/
theorem detIdeal_fg [IsNoetherianRing R] [IsFractionRing R K] (b : Module.Basis ι K V)
    (Λ : Submodule R V) (hfg : Λ.FG) : (detIdeal b Λ).FG := by
  classical
  obtain ⟨S, hS⟩ := hfg
  -- a common denominator for the coordinates of the generators
  let T : Finset K := (S ×ˢ (Finset.univ : Finset ι)).image fun p => b.repr p.1 p.2
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finset R⁰ T
  -- every element of `Λ` has coordinates in `d⁻¹ R`
  have hcoord : ∀ v ∈ Λ, ∀ i, ∃ r : R, algebraMap R K r = (d : R) • b.repr v i := by
    intro v hv i
    rw [← hS] at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      have : b.repr x i ∈ T :=
        Finset.mem_image.mpr ⟨(x, i), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩
      exact hd _ this
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨r, hr⟩ := hx
      obtain ⟨r', hr'⟩ := hy
      exact ⟨r + r', by simp [map_add, hr, hr', smul_add]⟩
    | smul c x _ hx =>
      obtain ⟨r, hr⟩ := hx
      refine ⟨c * r, ?_⟩
      have : b.repr (c • x) i = algebraMap R K c * b.repr x i := by
        rw [← algebraMap_smul K c x, map_smul]; simp [Algebra.smul_def]
      rw [this, map_mul, hr]
      simp [Algebra.smul_def, mul_left_comm]
  -- hence `d ^ card ι` times a determinant is the image of an element of `R`
  have hdet : ∀ v : ι → Λ, ∃ r : R,
      algebraMap R K ((d : R) ^ Fintype.card ι) * b.det (fun i => (v i : V))
        = algebraMap R K r := by
    intro v
    choose M hM using fun i j => hcoord (v j : V) (v j).2 i
    refine ⟨(Matrix.of M).det, ?_⟩
    have hmat : (algebraMap R K).mapMatrix (Matrix.of M)
        = (algebraMap R K (d : R)) • b.toMatrix (fun i => (v i : V)) := by
      ext i j
      simp [Matrix.map_apply, hM, Algebra.smul_def, Module.Basis.toMatrix_apply]
    rw [RingHom.map_det, hmat, Matrix.det_smul, Module.Basis.det_apply, map_pow]
  have hne : algebraMap R K ((d : R) ^ Fintype.card ι) ≠ 0 := by
    rw [map_pow]
    refine pow_ne_zero _ ?_
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  set c : K := (algebraMap R K ((d : R) ^ Fintype.card ι))⁻¹ with hc
  have hle : detIdeal b Λ ≤ Submodule.span R {c} := by
    unfold detIdeal
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    obtain ⟨r, hr⟩ := hdet v
    refine Submodule.mem_span_singleton.mpr ⟨r, ?_⟩
    rw [Algebra.smul_def, ← hr, hc]
    field_simp
  haveI : IsNoetherian R (Submodule.span R {c}) := inferInstance
  haveI := isNoetherian_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

omit [IsDomain R] [IsScalarTower R K V] in
/-- A submodule that spans `V` over `K` has a nonzero determinant ideal: it contains a `K`-basis of
`V`, whose reference determinant is a unit of `K`. -/
theorem detIdeal_ne_bot (b : Module.Basis ι K V) (Λ : Submodule R V)
    (hspan : Submodule.span K (Λ : Set V) = ⊤) : detIdeal b Λ ≠ ⊥ := by
  classical
  obtain ⟨s, hsΛ, hsspan, hsli⟩ := exists_linearIndependent K (Λ : Set V)
  let bs : Module.Basis s K V :=
    Module.Basis.mk hsli (by rw [Subtype.range_coe, hsspan, hspan])
  let e : s ≃ ι := bs.indexEquiv b
  let bs' : Module.Basis ι K V := bs.reindex e
  have hunit : IsUnit (b.det bs') := by
    rw [← Module.Basis.is_basis_iff_det]
    exact ⟨bs'.linearIndependent, bs'.span_eq⟩
  have hmem : b.det bs' ∈ detIdeal b Λ := by
    refine det_mem_detIdeal b bs' fun i => ?_
    have : bs' i = (e.symm i : V) := by simp [bs', bs]
    rw [this]
    exact hsΛ (e.symm i).2
  intro h
  rw [h, Submodule.mem_bot] at hmem
  exact hunit.ne_zero hmem

end DetIdeal

section Dedekind

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The determinant ideal of a lattice is invertible.**  Over a Dedekind domain, for a finitely
generated `R`-submodule `Λ ⊂ V` spanning `V` over `K`, `detIdeal b Λ` is a unit of the monoid of
`R`-submodules of `K`. -/
theorem isUnit_detIdeal (b : Module.Basis ι K V) (Λ : Submodule R V) (hfg : Λ.FG)
    (hspan : Submodule.span K (Λ : Set V) = ⊤) : IsUnit (detIdeal b Λ) :=
  isUnit_of_fg_ne_bot _ (detIdeal_fg b Λ hfg) (detIdeal_ne_bot b Λ hspan)

end Dedekind


end ArithCoh.DRR
